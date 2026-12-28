//! Parser for the contract language. Turns source text into the model syntax tree.
//!
//! Layout: a declaration starts at column one. Clauses are indented under a function and
//! match rows are indented under their match. A line indented deeper than the item it
//! follows continues that item. Behind the `=>` of a row, a deeper line that starts with
//! `when` or `match` opens a body under that row instead: rows of one body share one
//! indentation, which is deeper than every line of the row's head. Blank lines and `//`
//! comments are skipped. Duplicate names are kept in source order and reported by the
//! checker.

use crate::model::{
    BinaryOp, Body, Category, Clause, ClauseKind, Domain, Example, Expr, ExprKind, Failure,
    Function, Int, KEYWORDS, MatchRow, Name, Param, Pattern, PatternKind, Phase, Program,
    Quantifier, RecordDecl, RefineDecl, RowResult, Span, SumDecl, Type, TypeDecl, UnaryOp,
    VariantDecl, WhenRow,
};
use crate::text;

const COMPARE: [&str; 9] = ["==", "!=", "<", "<=", ">", ">=", "in", "not", "is"];
/// Two character symbols come first, so the longest one wins. A `/` is never the first of
/// two, since `//` starts a comment and is cut off before the line is split into tokens.
const SYMBOLS: [&str; 25] = [
    "=>", "->", "==", "!=", "<=", ">=", "..", "-", "+", "*", "/", "%", "<", ">", "=", "(", ")",
    "{", "}", "[", "]", ",", ".", ":", "|",
];
/// Layout base that ends an expression at the first new line.
const LINE: i64 = 1_000_000_000;

/// The nesting limit of the parser, counted in frames. Input nested deeper is refused with a
/// resource limit instead of exhausting the native stack. The limit and the frame costs in
/// this module reproduce the depth limit of the first implementation, 5000 nested calls, so
/// the same inputs are refused and recorded behavior stays the same.
const FRAME_LIMIT: u32 = 5000;
/// Frames in use when the parse of a program starts.
const PROGRAM_FRAMES: u32 = 9;
/// Frames in use when the parse of a host argument starts.
const ARGUMENT_FRAMES: u32 = 7;
/// Frames a grammar rule needs below itself to take the next token.
const TAKE_FRAMES: u32 = 2;
/// Frames a grammar rule needs below itself to test what the next token is.
const TEST_FRAMES: u32 = 3;
/// Frames from an expression down to its first primary: one per precedence level. The level
/// of `*`, `/` and `%` is counted with that of `+` and `-`, so the limit stays where it was.
const EXPR_FRAMES: u32 = 9;
/// Frames a body under a row costs: the result of the row, the body and its rows. Bodies nest
/// as deep as this limit and the indentation allow.
const BODY_FRAMES: u32 = 3;

#[derive(Clone, Copy, PartialEq, Eq)]
enum TokKind {
    Int,
    Lower,
    Upper,
    Kw,
    Sym,
    Eof,
}

#[derive(Clone, Copy)]
struct Tok<'s> {
    kind: TokKind,
    text: &'s str,
    span: Span,
    /// First token on its physical line.
    bol: bool,
    /// Indentation of its physical line.
    indent: i64,
}

fn error(span: Span, message: impl Into<String>) -> Failure {
    Failure::fault(Phase::Parse, Category::Syntax, span, message)
}

/// What a body that holds both kinds of rows is told.
const MIXED_BODY: &str = "a body is either when rows or one match";
const SHALLOW_BODY: &str =
    "a body under a row is indented deeper than every line of the row's head";

/// A line that belongs to the body at `line`, which stands under a row, and is not aligned
/// with its rows.
fn misaligned(span: Span, line: u32) -> Failure {
    let message = format!("rows of the body at line {line} align with its first row");
    error(span, message)
}

fn binary(op: BinaryOp, left: Expr, right: Expr) -> Expr {
    let span = left.span.to(right.span);
    Expr::new(
        ExprKind::Binary {
            op,
            left: Box::new(left),
            right: Box::new(right),
        },
        span,
    )
}

/// How a token is named in a message.
fn found(t: &Tok) -> String {
    if t.kind == TokKind::Eof {
        "end of input".to_string()
    } else {
        text::quoted(t.text)
    }
}

/// Length in bytes of the token at the start of `rest`, with its kind before keywords are told
/// apart.
fn token_at(rest: &str) -> Option<(TokKind, usize)> {
    let first = rest.chars().next()?;
    if text::decimal_digit(first).is_some() {
        let len = rest
            .find(|c| text::decimal_digit(c).is_none())
            .unwrap_or(rest.len());
        let glued = rest[len..].starts_with(|c: char| c.is_ascii_alphabetic() || c == '_');
        return (!glued).then_some((TokKind::Int, len));
    }
    if first.is_ascii_alphabetic() || first == '_' {
        let len = rest
            .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
            .unwrap_or(rest.len());
        return Some((TokKind::Lower, len));
    }
    SYMBOLS
        .iter()
        .find(|symbol| rest.starts_with(**symbol))
        .map(|symbol| (TokKind::Sym, symbol.len()))
}

fn word_kind(word: &str, span: Span) -> Result<TokKind, Failure> {
    if word == "_" {
        return Ok(TokKind::Sym);
    }
    if word.starts_with('_') {
        return Err(error(span, "an identifier starts with a letter"));
    }
    if KEYWORDS.contains(&word) {
        return Ok(TokKind::Kw);
    }
    Ok(if word.starts_with(|c: char| c.is_ascii_uppercase()) {
        TokKind::Upper
    } else {
        TokKind::Lower
    })
}

fn count(n: usize) -> u32 {
    u32::try_from(n).unwrap_or(u32::MAX)
}

/// Splits the source into tokens. `first_line` is the number of lines that precede the text,
/// which places a host argument behind the program it belongs to.
fn tokenize(source: &str, first_line: u32) -> Result<Vec<Tok<'_>>, Failure> {
    let mut toks = Vec::new();
    let lines = text::split_lines(source);
    for (index, line) in lines.iter().enumerate() {
        let ln = first_line + count(index) + 1;
        let code = line
            .split_once("//")
            .map_or(*line, |(code, _)| code)
            .trim_end_matches(text::is_space);
        let indent = code.len() - code.trim_start_matches(' ').len();
        // Up to the indentation every character is one byte, so both positions start equal.
        let (mut at, mut col) = (indent, count(indent));
        while let Some(c) = code[at..].chars().next() {
            if c == ' ' {
                at += 1;
                col += 1;
                continue;
            }
            let Some((kind, len)) = token_at(&code[at..]) else {
                let span = Span {
                    line: ln,
                    col: col + 1,
                    end_line: ln,
                    end_col: col + 2,
                };
                return Err(error(
                    span,
                    format!(
                        "unexpected character {}",
                        text::quoted(c.encode_utf8(&mut [0; 4]))
                    ),
                ));
            };
            let word = &code[at..at + len];
            let width = count(word.chars().count());
            let span = Span {
                line: ln,
                col: col + 1,
                end_line: ln,
                end_col: col + width + 1,
            };
            let kind = if kind == TokKind::Lower {
                word_kind(word, span)?
            } else {
                kind
            };
            toks.push(Tok {
                kind,
                text: word,
                span,
                bol: at == indent,
                indent: indent as i64,
            });
            at += len;
            col += width;
        }
    }
    let last_line = (first_line + count(lines.len())).max(1);
    let last_col = lines.last().map_or(0, |line| count(line.chars().count())) + 1;
    let end = Span {
        line: last_line,
        col: last_col,
        end_line: last_line,
        end_col: last_col,
    };
    toks.push(Tok {
        kind: TokKind::Eof,
        text: "",
        span: end,
        bol: true,
        indent: 0,
    });
    Ok(toks)
}

struct Parser<'s> {
    toks: Vec<Tok<'s>>,
    i: usize,
    /// A line starting at or left of this indent ends the current item.
    base: i64,
    /// Index of the token that opens the current item, always visible.
    item: Option<usize>,
    prev: Span,
    /// Frames in use, see `FRAME_LIMIT`.
    frames: u32,
}

impl<'s> Parser<'s> {
    fn new(source: &'s str, first_line: u32, frames: u32) -> Result<Parser<'s>, Failure> {
        let toks = tokenize(source, first_line)?;
        let prev = toks.first().map_or(Span::START, |t| t.span);
        Ok(Parser {
            toks,
            i: 0,
            base: -1,
            item: None,
            prev,
            frames,
        })
    }

    // ---- token helpers ----

    /// The token at the cursor without layout applied. The token list always ends with the end
    /// marker.
    fn raw(&self) -> Tok<'s> {
        self.toks[self.i.min(self.toks.len() - 1)]
    }

    fn peek(&self) -> Tok<'s> {
        let t = self.raw();
        if t.kind != TokKind::Eof && t.bol && t.indent <= self.base && Some(self.i) != self.item {
            return Tok {
                kind: TokKind::Eof,
                text: "",
                span: t.span,
                bol: true,
                indent: 0,
            };
        }
        t
    }

    fn next(&mut self) -> Tok<'s> {
        let t = self.peek();
        if t.kind != TokKind::Eof {
            self.i += 1;
            self.prev = t.span;
        }
        t
    }

    fn unexpected(&self, wanted: &str) -> Failure {
        let t = self.peek();
        error(t.span, format!("expected {wanted}, found {}", found(&t)))
    }

    fn at(&self, text: &str) -> bool {
        let t = self.peek();
        t.text == text && matches!(t.kind, TokKind::Kw | TokKind::Sym)
    }

    fn accept(&mut self, text: &str) -> Option<Tok<'s>> {
        self.at(text).then(|| self.next())
    }

    fn expect(&mut self, text: &str) -> Result<Tok<'s>, Failure> {
        if !self.at(text) {
            return Err(self.unexpected(&text::quoted(text)));
        }
        Ok(self.next())
    }

    fn word(&mut self, kind: TokKind, what: &str) -> Result<Tok<'s>, Failure> {
        if self.peek().kind != kind {
            return Err(self.unexpected(what));
        }
        Ok(self.next())
    }

    fn since(&self, start: Span) -> Span {
        start.to(self.prev)
    }

    /// Consumes a declaration keyword, then lets deeper lines continue the item.
    fn head(&mut self, keyword: &str) -> Result<Tok<'s>, Failure> {
        let t = self.expect(keyword)?;
        self.base = 0;
        Ok(t)
    }

    /// Runs a rule that costs `frames` frames.
    fn nested<T>(
        &mut self,
        frames: u32,
        rule: impl FnOnce(&mut Self) -> Result<T, Failure>,
    ) -> Result<T, Failure> {
        self.frames += frames;
        self.reach(0)?;
        let out = rule(self)?;
        self.frames -= frames;
        Ok(out)
    }

    /// Refuses input that needs `below` more frames than the limit leaves.
    fn reach(&self, below: u32) -> Result<(), Failure> {
        if self.frames + below > FRAME_LIMIT {
            Err(Failure::Resource)
        } else {
            Ok(())
        }
    }

    // ---- expressions, weakest to strongest ----

    fn expr(&mut self) -> Result<Expr, Failure> {
        self.nested(EXPR_FRAMES, |p| {
            let mut e = p.implies()?;
            while p.accept("with").is_some() {
                let field = p.word(TokKind::Lower, "a field name")?;
                p.expect("=")?;
                let value = p.implies()?;
                let span = p.since(e.span);
                e = Expr::new(
                    ExprKind::With {
                        base: Box::new(e),
                        field: field.text.into(),
                        value: Box::new(value),
                    },
                    span,
                );
            }
            Ok(e)
        })
    }

    fn implies(&mut self) -> Result<Expr, Failure> {
        let mut left = self.conjunction()?;
        while self.accept("or").is_some() {
            left = binary(BinaryOp::Or, left, self.conjunction()?);
        }
        if self.accept("implies").is_some() {
            let right = self.nested(1, Self::implies)?;
            return Ok(binary(BinaryOp::Implies, left, right));
        }
        Ok(left)
    }

    fn conjunction(&mut self) -> Result<Expr, Failure> {
        let mut e = self.comparison()?;
        while self.accept("and").is_some() {
            e = binary(BinaryOp::And, e, self.comparison()?);
        }
        Ok(e)
    }

    fn at_compare(&self) -> bool {
        let t = self.peek();
        matches!(t.kind, TokKind::Kw | TokKind::Sym) && COMPARE.contains(&t.text)
    }

    /// Refuses a range where a value is expected. A range is no value: `..` is taken only
    /// by the right side of `in`, as a membership test or in a binder.
    fn no_range(&self) -> Result<(), Failure> {
        if self.at("..") {
            let message = "a range stands only to the right of 'in'";
            return Err(error(self.peek().span, message));
        }
        Ok(())
    }

    /// The upper end of a range, after its `..`. A second `..` behind it is refused.
    fn range_end(&mut self) -> Result<Expr, Failure> {
        let high = self.additive()?;
        if self.at("..") {
            return Err(error(self.peek().span, "ranges do not chain"));
        }
        Ok(high)
    }

    fn comparison(&mut self) -> Result<Expr, Failure> {
        let left = self.additive()?;
        self.no_range()?;
        if !self.at_compare() {
            return Ok(left);
        }
        let e = if self.accept("is").is_some() {
            self.shape_test(left)?
        } else {
            self.relation(left)?
        };
        if self.at_compare() {
            return Err(error(
                self.peek().span,
                "comparisons do not chain, use 'and' or parentheses",
            ));
        }
        Ok(e)
    }

    /// `left is Pattern` or `left is not Pattern`, from behind the `is`. The pattern is read
    /// with the grammar of a match row. The checker refuses a name in it.
    fn shape_test(&mut self, left: Expr) -> Result<Expr, Failure> {
        let negated = self.accept("not").is_some();
        let pattern = self.pattern()?;
        self.no_range()?;
        let span = left.span.to(pattern.span);
        Ok(Expr::new(
            ExprKind::Is {
                value: Box::new(left),
                pattern,
                negated,
            },
            span,
        ))
    }

    /// An equality, an order comparison or a membership test, from its operator on.
    fn relation(&mut self, left: Expr) -> Result<Expr, Failure> {
        let op = match self.next().text {
            "==" => BinaryOp::Eq,
            "!=" => BinaryOp::Ne,
            "<" => BinaryOp::Lt,
            "<=" => BinaryOp::Le,
            ">" => BinaryOp::Gt,
            ">=" => BinaryOp::Ge,
            "in" => BinaryOp::In,
            _ => {
                self.expect("in")?;
                BinaryOp::NotIn
            }
        };
        let right = self.additive()?;
        let membership = matches!(op, BinaryOp::In | BinaryOp::NotIn);
        if membership && self.accept("..").is_some() {
            let high = self.range_end()?;
            let span = left.span.to(high.span);
            return Ok(Expr::new(
                ExprKind::InRange {
                    item: Box::new(left),
                    low: Box::new(right),
                    high: Box::new(high),
                    negated: op == BinaryOp::NotIn,
                },
                span,
            ));
        }
        self.no_range()?;
        Ok(binary(op, left, right))
    }

    fn additive(&mut self) -> Result<Expr, Failure> {
        let mut e = self.multiplicative()?;
        loop {
            let op = if self.accept("+").is_some() {
                BinaryOp::Add
            } else if self.accept("-").is_some() {
                BinaryOp::Sub
            } else {
                return Ok(e);
            };
            e = binary(op, e, self.multiplicative()?);
        }
    }

    /// `*`, `/` and `%` bind stronger than `+` and `-`, weaker than a unary minus and `not`,
    /// and associate to the left. So `-7 / 2` divides `-7`, and `a / 60 * h` multiplies the
    /// quotient.
    fn multiplicative(&mut self) -> Result<Expr, Failure> {
        let mut e = self.unary()?;
        loop {
            let op = if self.accept("*").is_some() {
                BinaryOp::Mul
            } else if self.accept("/").is_some() {
                BinaryOp::Div
            } else if self.accept("%").is_some() {
                BinaryOp::Mod
            } else {
                return Ok(e);
            };
            e = binary(op, e, self.unary()?);
        }
    }

    fn unary(&mut self) -> Result<Expr, Failure> {
        let (t, op) = if let Some(t) = self.accept("-") {
            (t, UnaryOp::Neg)
        } else if let Some(t) = self.accept("not") {
            (t, UnaryOp::Not)
        } else {
            return self.postfix();
        };
        let operand = self.nested(1, Self::unary)?;
        let span = t.span.to(operand.span);
        Ok(Expr::new(
            ExprKind::Unary {
                op,
                operand: Box::new(operand),
            },
            span,
        ))
    }

    fn postfix(&mut self) -> Result<Expr, Failure> {
        let mut e = self.nested(1, Self::primary)?;
        loop {
            if self.accept(".").is_some() {
                let field = self.word(TokKind::Lower, "a field name")?;
                let span = e.span.to(field.span);
                e = Expr::new(
                    ExprKind::Field {
                        base: Box::new(e),
                        field: field.text.into(),
                    },
                    span,
                );
            } else if self.accept("[").is_some() {
                let (from, list) = (e.span, Box::new(e));
                let kind = if self.accept(":").is_some() {
                    let end = Box::new(self.expr()?);
                    ExprKind::Segment {
                        list,
                        start: None,
                        end,
                    }
                } else {
                    let index = Box::new(self.expr()?);
                    if self.accept(":").is_none() {
                        ExprKind::Index { list, index }
                    } else if self.at("]") {
                        ExprKind::Slice { list, start: index }
                    } else {
                        let end = Box::new(self.expr()?);
                        ExprKind::Segment {
                            list,
                            start: Some(index),
                            end,
                        }
                    }
                };
                e = Expr::new(kind, from.to(self.expect("]")?.span));
            } else {
                return Ok(e);
            }
        }
    }

    fn primary(&mut self) -> Result<Expr, Failure> {
        self.reach(TAKE_FRAMES)?;
        let t = self.next();
        match (t.kind, t.text) {
            (TokKind::Int, digits) => {
                let values: Vec<u8> = digits.chars().filter_map(text::decimal_digit).collect();
                Ok(Expr::new(ExprKind::Int(Int::from_digits(&values)), t.span))
            }
            (TokKind::Kw, "true" | "false") => {
                Ok(Expr::new(ExprKind::Bool(t.text == "true"), t.span))
            }
            (TokKind::Sym, "(") => {
                let mut e = self.expr()?;
                let close = self.expect(")")?;
                e.paren = true;
                e.span = t.span.to(close.span);
                Ok(e)
            }
            (TokKind::Sym, "[") => {
                let items = self.items("]")?;
                Ok(Expr::new(ExprKind::List(items), self.since(t.span)))
            }
            (TokKind::Lower, name) => {
                self.reach(TEST_FRAMES)?;
                if self.accept("(").is_none() {
                    return Ok(Expr::new(ExprKind::Name(name.into()), t.span));
                }
                if let Some(quantifier) = Quantifier::named(name) {
                    return self.nested(1, |p| p.quantified(quantifier, t));
                }
                let args = self.items(")")?;
                Ok(Expr::new(
                    ExprKind::Call {
                        name: name.into(),
                        args,
                    },
                    self.since(t.span),
                ))
            }
            (TokKind::Upper, _) => self.nested(1, |p| p.constructor(t)),
            _ => Err(error(
                t.span,
                format!("expected an expression, found {}", found(&t)),
            )),
        }
    }

    /// `all(name in domain, test)` or `any(name in domain, test)`, from behind the opening
    /// parenthesis. The domain is a list or a range `low..high`.
    fn quantified(&mut self, quantifier: Quantifier, head: Tok<'s>) -> Result<Expr, Failure> {
        let name = self.word(TokKind::Lower, "a name")?;
        self.expect("in")?;
        let low = Box::new(self.additive()?);
        let domain = if self.accept("..").is_some() {
            let high = Box::new(self.range_end()?);
            Domain::Range { low, high }
        } else {
            Domain::List(low)
        };
        self.expect(",")?;
        let test = Box::new(self.expr()?);
        self.expect(")")?;
        Ok(Expr::new(
            ExprKind::Quantified {
                quantifier,
                name: name.text.into(),
                name_span: name.span,
                domain,
                test,
            },
            self.since(head.span),
        ))
    }

    /// A record literal `Name { f = e, ... }` or a variant `Name` or `Name(e, ...)`.
    fn constructor(&mut self, t: Tok<'s>) -> Result<Expr, Failure> {
        self.reach(TEST_FRAMES)?;
        let name: Name = t.text.into();
        if self.accept("{").is_some() {
            let mut fields = Vec::new();
            loop {
                let field = self.word(TokKind::Lower, "a field name")?;
                self.expect("=")?;
                fields.push((field.text.into(), self.expr()?));
                if self.accept(",").is_none() {
                    break;
                }
            }
            self.expect("}")?;
            return Ok(Expr::new(
                ExprKind::Record { name, fields },
                self.since(t.span),
            ));
        }
        let args = if self.accept("(").is_some() {
            self.items(")")?
        } else {
            Vec::new()
        };
        Ok(Expr::new(
            ExprKind::Variant { name, args },
            self.since(t.span),
        ))
    }

    fn exprs(&mut self) -> Result<Vec<Expr>, Failure> {
        self.nested(1, |p| {
            let mut out = vec![p.expr()?];
            while p.accept(",").is_some() {
                out.push(p.expr()?);
            }
            Ok(out)
        })
    }

    fn items(&mut self, close: &str) -> Result<Vec<Expr>, Failure> {
        self.nested(1, |p| {
            p.reach(TEST_FRAMES)?;
            let out = if p.at(close) { Vec::new() } else { p.exprs()? };
            p.expect(close)?;
            Ok(out)
        })
    }

    // ---- types and patterns ----

    fn type_(&mut self) -> Result<Type, Failure> {
        self.nested(1, |p| {
            p.reach(TEST_FRAMES)?;
            let name = p.word(TokKind::Upper, "a type name")?.text;
            if p.accept("<").is_none() {
                return Ok(match name {
                    "Int" => Type::Int,
                    "Bool" => Type::Bool,
                    _ => Type::Named(name.into()),
                });
            }
            let inner = p.type_()?;
            p.expect(">")?;
            Ok(if name == "List" {
                Type::list_of(inner)
            } else {
                Type::Applied(name.into(), inner.into())
            })
        })
    }

    fn param(&mut self) -> Result<Param, Failure> {
        self.nested(1, |p| {
            let name = p.word(TokKind::Lower, "a name")?;
            p.expect(":")?;
            let ty = p.type_()?;
            Ok(Param {
                name: name.text.into(),
                ty,
                span: p.since(name.span),
            })
        })
    }

    fn params(&mut self, close: &str) -> Result<Vec<Param>, Failure> {
        self.nested(1, |p| {
            let mut out = Vec::new();
            if !p.at(close) {
                out.push(p.param()?);
                while p.accept(",").is_some() {
                    out.push(p.param()?);
                }
            }
            p.expect(close)?;
            Ok(out)
        })
    }

    fn pattern(&mut self) -> Result<Pattern, Failure> {
        self.nested(1, |p| {
            p.reach(TAKE_FRAMES)?;
            let t = p.next();
            match t.kind {
                TokKind::Sym if t.text == "_" => {
                    return Ok(Pattern {
                        kind: PatternKind::Wild,
                        span: t.span,
                    });
                }
                TokKind::Lower => {
                    return Ok(Pattern {
                        kind: PatternKind::Bind(t.text.into()),
                        span: t.span,
                    });
                }
                TokKind::Upper => p.reach(TEST_FRAMES)?,
                TokKind::Int | TokKind::Kw | TokKind::Sym | TokKind::Eof => {
                    return Err(error(
                        t.span,
                        format!("expected a pattern, found {}", found(&t)),
                    ));
                }
            }
            let mut subs = Vec::new();
            if p.accept("(").is_some() {
                subs.push(p.pattern()?);
                while p.accept(",").is_some() {
                    subs.push(p.pattern()?);
                }
                p.expect(")")?;
            }
            Ok(Pattern {
                kind: PatternKind::Tag {
                    name: t.text.into(),
                    subs,
                },
                span: p.since(t.span),
            })
        })
    }

    // ---- declarations ----

    fn type_decl(&mut self) -> Result<TypeDecl, Failure> {
        let start = self.head("type")?;
        let name: Name = self.word(TokKind::Upper, "a type name")?.text.into();
        self.expect("=")?;
        if self.accept("{").is_some() {
            let fields = self.params("}")?;
            if fields.is_empty() {
                return Err(error(
                    self.since(start.span),
                    "a record needs at least one field",
                ));
            }
            return Ok(TypeDecl::Record(RecordDecl {
                name,
                fields,
                span: self.since(start.span),
            }));
        }
        let first = self.peek();
        let base = self.type_()?;
        if self.accept("where").is_some() {
            let pred = self.expr()?;
            return Ok(TypeDecl::Refine(RefineDecl {
                name,
                base,
                pred,
                span: self.since(start.span),
            }));
        }
        // Anything but a bare name can only be the base of a refinement.
        match base {
            Type::Int | Type::Bool | Type::Named(_) => {}
            Type::List(_) | Type::Multiset(_) | Type::Applied(..) => {
                return Err(error(first.span, "expected a variant name or a refinement"));
            }
        }
        let mut variants = vec![self.variant(first)?];
        while self.accept("|").is_some() {
            let name = self.word(TokKind::Upper, "a variant name")?;
            variants.push(self.variant(name)?);
        }
        if variants.len() < 2 {
            return Err(error(
                self.since(start.span),
                "expected 'where' or a second variant",
            ));
        }
        Ok(TypeDecl::Sum(SumDecl {
            name,
            variants,
            span: self.since(start.span),
        }))
    }

    fn variant(&mut self, name: Tok<'s>) -> Result<VariantDecl, Failure> {
        self.nested(1, |p| {
            let mut payload = Vec::new();
            if p.accept("(").is_some() {
                payload.push(p.type_()?);
                while p.accept(",").is_some() {
                    payload.push(p.type_()?);
                }
                p.expect(")")?;
            }
            Ok(VariantDecl {
                name: name.text.into(),
                payload,
                span: p.since(name.span),
            })
        })
    }

    fn function(&mut self) -> Result<Function, Failure> {
        let start = self.head("fn")?;
        let name = self.word(TokKind::Lower, "a function name")?;
        self.expect("(")?;
        let params = self.params(")")?;
        self.expect("->")?;
        let ret = self.type_()?;
        let mut clauses = Vec::new();
        let mut whens = Vec::new();
        let mut matching: Option<(Vec<Expr>, Vec<MatchRow>)> = None;
        let mut indent = None;
        let mut seen_ensures = false;
        loop {
            self.base = 0;
            let t = self.peek();
            if t.kind == TokKind::Eof {
                break;
            }
            if !t.bol {
                return Err(error(t.span, "a clause starts on its own line"));
            }
            if *indent.get_or_insert(t.indent) != t.indent {
                return Err(error(t.span, "clauses align with the first clause"));
            }
            self.item = Some(self.i);
            self.base = t.indent;
            self.next();
            let has_body = !whens.is_empty() || matching.is_some();
            match (t.kind, t.text) {
                (TokKind::Kw, "requires" | "ensures") => {
                    let kind = if t.text == "requires" {
                        ClauseKind::Requires
                    } else {
                        ClauseKind::Ensures
                    };
                    if has_body {
                        return Err(error(t.span, "clauses come before the body"));
                    }
                    if kind == ClauseKind::Requires && seen_ensures {
                        return Err(error(t.span, "requires come before ensures"));
                    }
                    seen_ensures |= kind == ClauseKind::Ensures;
                    let expr = self.expr()?;
                    clauses.push(Clause {
                        kind,
                        expr,
                        span: self.since(t.span),
                    });
                }
                (TokKind::Kw, "when") => {
                    if matching.is_some() {
                        return Err(error(t.span, MIXED_BODY));
                    }
                    whens.push(self.when_row(t, self.i - 1)?);
                }
                (TokKind::Kw, "match") => {
                    if has_body {
                        return Err(error(t.span, MIXED_BODY));
                    }
                    self.base = LINE;
                    let subjects = self.exprs()?;
                    let rows = self.nested(1, |p| p.match_rows(t, subjects.len(), None))?;
                    matching = Some((subjects, rows));
                }
                _ => {
                    return Err(error(
                        t.span,
                        format!(
                            "expected requires, ensures, when or match, found {}",
                            found(&t)
                        ),
                    ));
                }
            }
        }
        let body = match matching {
            Some((subjects, rows)) => Body::Match { subjects, rows },
            None if whens.is_empty() => return Err(error(name.span, "a function needs a body")),
            None => Body::When(whens),
        };
        Ok(Function {
            name: name.text.into(),
            params,
            ret,
            clauses,
            body,
            span: self.since(start.span),
        })
    }

    /// The rows of a match, from behind its subjects. `under` is the line of the body when it
    /// stands under a row, which a message about its layout then names.
    fn match_rows(
        &mut self,
        head: Tok<'s>,
        arity: usize,
        under: Option<u32>,
    ) -> Result<Vec<MatchRow>, Failure> {
        let mut rows = Vec::new();
        let mut row_indent = None;
        loop {
            self.base = head.indent;
            let t = self.peek();
            if t.kind == TokKind::Eof {
                break;
            }
            if !t.bol {
                return Err(error(t.span, "a match row starts on its own line"));
            }
            if *row_indent.get_or_insert(t.indent) != t.indent {
                return Err(match under {
                    Some(line) => misaligned(t.span, line),
                    None => error(t.span, "match rows align with the first row"),
                });
            }
            let row = self.i;
            self.item = Some(row);
            self.base = t.indent;
            let mut patterns = vec![self.pattern()?];
            while self.accept(",").is_some() {
                patterns.push(self.pattern()?);
            }
            if patterns.len() != arity {
                return Err(error(
                    t.span,
                    format!("row has {} patterns for {arity} subjects", patterns.len()),
                ));
            }
            self.expect("=>")?;
            let result = self.row_result(row)?;
            rows.push(MatchRow {
                patterns,
                result,
                span: self.since(t.span),
            });
        }
        if rows.is_empty() {
            return Err(error(head.span, "a match needs at least one row"));
        }
        Ok(rows)
    }

    /// A `when` row from behind its `when`, which is `first` and stands at index `row`. The
    /// rows of a function and of a body under a row are both read here.
    fn when_row(&mut self, first: Tok<'s>, row: usize) -> Result<WhenRow, Failure> {
        let guard = self.expr()?;
        self.expect("=>")?;
        let result = self.row_result(row)?;
        Ok(WhenRow {
            guard,
            result,
            span: self.since(first.span),
        })
    }

    /// The result of a row, from behind its `=>`: an expression, or a body when the next line
    /// starts with `when` or `match`, which no expression does. `row` is the index of the
    /// first token of the row.
    fn row_result(&mut self, row: usize) -> Result<RowResult, Failure> {
        let t = self.peek();
        if t.kind == TokKind::Eof {
            // The row ends behind its `=>`. When the next line starts a body at the
            // indentation of the row, the layout is at fault and the message says so.
            let below = self.raw();
            let starts_body = below.kind == TokKind::Kw && matches!(below.text, "when" | "match");
            let beside = |head: &Tok<'s>| below.bol && head.indent == below.indent;
            if starts_body && self.toks.get(row).is_some_and(beside) {
                return Err(error(below.span, SHALLOW_BODY));
            }
        }
        if !(t.kind == TokKind::Kw && matches!(t.text, "when" | "match")) {
            self.no_bare_row(t)?;
            return Ok(RowResult::Expr(self.expr()?));
        }
        if !t.bol {
            let message = "a body under a row starts on the line after '=>'";
            return Err(error(t.span, message));
        }
        // The head of the row runs from its first token to the `=>` just taken.
        let head = self.toks.get(row..self.i).unwrap_or_default();
        if head.iter().any(|part| part.indent >= t.indent) {
            return Err(error(t.span, SHALLOW_BODY));
        }
        let outer = self.base;
        let body = self.nested(BODY_FRAMES, |p| p.body(t, outer))?;
        Ok(RowResult::Body {
            line: t.span.line,
            body,
        })
    }

    /// Refuses a result that starts on its own line and holds a `=>`. No expression does, so
    /// the line is a row of a body whose `when` or `match` line is missing. Without this, the
    /// first such row would be read as the result and the fault reported behind it.
    fn no_bare_row(&self, first: Tok<'s>) -> Result<(), Failure> {
        if first.kind == TokKind::Eof || !first.bol {
            return Ok(());
        }
        let line = self.toks.get(self.i..).unwrap_or_default();
        let arrow = line
            .iter()
            .take_while(|t| t.span.line == first.span.line)
            .any(|t| t.kind == TokKind::Sym && t.text == "=>");
        if arrow {
            let message = "a row under '=>' starts with 'when' or stands under a 'match' line";
            return Err(error(first.span, message));
        }
        Ok(())
    }

    /// A body under a row, from its first token `first`: `when` rows that share one
    /// indentation, or one `match`. A line at or left of `outer`, the indentation of the row
    /// above, ends it.
    fn body(&mut self, first: Tok<'s>, outer: i64) -> Result<Body, Failure> {
        let line = first.span.line;
        if first.text == "match" {
            self.item = Some(self.i);
            self.base = first.indent;
            self.next();
            self.base = LINE;
            let subjects = self.exprs()?;
            let rows = self.nested(1, |p| p.match_rows(first, subjects.len(), Some(line)))?;
            // Whatever follows deeper than the row above belongs to this body, which is one
            // match and nothing else.
            self.base = outer;
            let t = self.peek();
            if t.kind != TokKind::Eof {
                return Err(if t.indent == first.indent {
                    error(t.span, MIXED_BODY)
                } else {
                    misaligned(t.span, line)
                });
            }
            return Ok(Body::Match { subjects, rows });
        }
        let mut rows = Vec::new();
        loop {
            self.base = outer;
            let t = self.peek();
            if t.kind == TokKind::Eof {
                break;
            }
            if !t.bol {
                return Err(error(t.span, "a row starts on its own line"));
            }
            if t.indent != first.indent {
                return Err(misaligned(t.span, line));
            }
            if t.kind == TokKind::Kw && t.text == "match" {
                return Err(error(t.span, MIXED_BODY));
            }
            let row = self.i;
            self.item = Some(row);
            self.base = t.indent;
            self.expect("when")?;
            rows.push(self.when_row(t, row)?);
        }
        Ok(Body::When(rows))
    }

    fn example(&mut self) -> Result<Example, Failure> {
        let start = self.head("example")?;
        let expr = self.expr()?;
        Ok(Example {
            expr,
            span: self.since(start.span),
        })
    }

    fn program(&mut self, source: &str) -> Result<Program, Failure> {
        let mut program = Program {
            types: Vec::new(),
            functions: Vec::new(),
            examples: Vec::new(),
            source: source.to_string(),
        };
        loop {
            let t = self.raw();
            if t.kind == TokKind::Eof {
                if program.types.is_empty()
                    && program.functions.is_empty()
                    && program.examples.is_empty()
                {
                    return Err(error(t.span, "expected a declaration"));
                }
                return Ok(program);
            }
            if !(t.bol && t.indent == 0) {
                return Err(error(t.span, "a declaration starts at column one"));
            }
            self.base = -1;
            if self.at("type") {
                program.types.push(self.type_decl()?);
            } else if self.at("fn") {
                program.functions.push(self.function()?);
            } else if self.at("example") {
                program.examples.push(self.example()?);
            } else {
                return Err(error(
                    t.span,
                    format!("expected 'type', 'fn' or 'example', found {}", found(&t)),
                ));
            }
        }
    }
}

/// Parses a whole program. A malformed program is a located syntax fault.
pub fn parse(source: &str) -> Result<Program, Failure> {
    Parser::new(source, 0, PROGRAM_FRAMES)?.program(source)
}

/// Parses one closed expression, for example a host supplied argument. `first_line` is the
/// number of lines its spans are placed behind, so they cannot be mistaken for program spans.
pub fn expression(source: &str, first_line: u32) -> Result<Expr, Failure> {
    let mut p = Parser::new(source, first_line, ARGUMENT_FRAMES)?;
    let e = p.expr()?;
    if p.peek().kind != TokKind::Eof {
        return Err(p.unexpected("the end of the expression"));
    }
    Ok(e)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A function whose body holds `depth` bodies, each under the only row of the one above.
    fn nested(depth: usize) -> String {
        let mut source = String::from("fn main(n: Int) -> Int\n");
        for level in 0..depth {
            source += &format!("{}when true =>\n", "  ".repeat(level + 1));
        }
        source + &format!("{}when true => n\n", "  ".repeat(depth + 1))
    }

    /// How deep the bodies of a parsed function nest under one another.
    fn depth(function: &Function) -> usize {
        let (mut body, mut depth) = (&function.body, 0);
        while let Body::When(rows) = body
            && let Some(RowResult::Body { body: under, .. }) = rows.first().map(|row| &row.result)
        {
            (body, depth) = (under, depth + 1);
        }
        depth
    }

    /// Bodies nest as deep as the frames allow. One level more ends with a resource limit and
    /// not with an exhausted native stack. A recorded case would need megabytes of input.
    #[test]
    fn bodies_nest_until_the_frame_limit() {
        // Written out and not computed from the frame costs, so a changed cost shows here.
        let deepest = 1659;
        let parse = move || {
            let program = parse(&nested(deepest)).expect("the deepest body parses");
            assert_eq!(depth(&program.functions[0]), deepest);
            let beyond = parse(&nested(deepest + 1));
            assert!(matches!(beyond, Err(Failure::Resource)), "{beyond:?}");
        };
        // A command runs on a thread with this much native stack, see the entry point.
        let worker = std::thread::Builder::new()
            .stack_size(1 << 28)
            .spawn(parse)
            .expect("a thread");
        worker.join().expect("the parse finishes");
    }
}
