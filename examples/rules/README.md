# Two larger rules

Each proves without a companion. The files under `wrong/` claim something that sounds right about them and is not.

## Approvals

[quorum.rule](quorum.rule) counts whether a plan has enough approvals. A rule asks for a number of different people, may limit them to groups and may leave out the person who asks.

- If every key belongs to one person and enough different people approved, the count is never short, in whatever order the approvals arrive.
- [wrong/quorum_shared_key.rule](wrong/quorum_shared_key.rule) drops the condition on keys. `test` does not find the fault, also with a bound of 20000, since it needs a shared key and a repeated person at once. The file carries the failing input as an example.
- The way a fact is written decides whether it proves. The counting argument stayed open in six forms over whole approvals and proved at once over plain person numbers.

## Windows

[windows.rule](windows.rule) says when a change may start. Two schedules each have weekly windows, and both have to be open. A clock change can make the start of a window happen twice or never, and then the answer is no.

- A change starts exactly when both schedules allow it. Nobody who waits for the time a closed answer names misses an opening before it.
- [wrong/windows_opens_then.rule](wrong/windows_opens_then.rule) claims that a change may start at the time a closed answer names. The other schedule may be closed by then.
- [wrong/windows_order.rule](wrong/windows_order.rule) claims that the order of two windows does not matter.
- The first version proved at once and still let 11 wrong copies through. A proof says as much as its guarantees. Changing the code and seeing what still proves is what showed it.
