"""Writes the programs behind the cost table of design/readiness.md into a directory.
Usage: python3 decisions/sketches/readiness/cost.py DIR"""
import random, string, sys

out = sys.argv[1]

def write(name, text):
    with open(f"{out}/{name}", "w") as f:
        f.write(text)

write("guarantees.rule", "fn main(xs: List<Int>) -> Int\n  when true => len(xs)\n" + "".join(
    f"\nfn f{i}(xs: List<Int>, n: Int) -> Int\n  ensures result >= 0\n  when len(xs) == 0 => 0\n"
    f"  when len(xs) > 0 => 1 + f{i}(xs[1:], n)\n" for i in range(1500)))
write("chain.rule", "fn main(n: Int) -> Int\n  when true => f0(n)\n" + "".join(
    f"\nfn f{i}(n: Int) -> Int\n  when true => " + (f"f{i + 1}(n)" if i < 19999 else "n") + "\n" for i in range(20000)))
write("endless.rule", "fn main(n: Int) -> Int\n  when true => n\n" + "".join(
    f"fn f{i}(n: Int) -> Int\n  when n <= 0 => f{i}(n - 1)\n  when n > 0 => f{i}(n + 1)\n" for i in range(400)))
write("nested.rule", "fn main(n: Int) -> Int\n  when true => " + "(" * 200000 + "n" + ")" * 200000 + "\n")
random.seed(1)
write("noise.rule", "".join(random.choices(string.printable, k=3000000)))
