# The whole product while Temporal itself gives no answer

This branch is never merged. The bars below were written before the first run and are not changed afterwards. A bar that falls is a result and no fault of the trial.

## What is done

Built server, built recovery Worker, PostgreSQL 18.7 and a real Temporal, which the two reach through a line that can hold or delay what goes either way. The engine's Worker has a connection of its own, so the engine works on all the time. Every request goes over HTTP as the page or a program gives it. Nothing waits in front of the trial: every press of a part is given at once.

1. **Silent.** The line holds both ways, as if Temporal hung: what it is asked reaches it only once the line opens, also what was given up long ago. Eight requests are given and a deployment beside them. The line opens once all have their answer. After 20 seconds the planned starts are listed. Then whoever had no end presses the same again.
2. **A stop of 15 seconds.** The line holds both ways, six requests are given, and it opens after 15 seconds while they wait.
3. **Slow.** Each answer of Temporal comes 1 second late, and seven requests are given.
4. **Lost answers.** One start by hand, one Message start and one planned start, each by itself. Each answer comes 3 seconds late. As soon as Temporal itself shows the instance, or the Schedule, the answers are held. The same request is given once more while they are, then the line opens and it is given until it has its end.

## The bars

| | What is measured | Holds if |
|---|---|---|
| B0 | seven presses while Temporal answers as usual | each has its usual answer. Otherwise the other bars say nothing |
| S1 | what the eight requests are told while Temporal is silent | 503 `startUndecided` for the start by hand, the Message start and the cancellation of a planned start; 503 `engineUnanswered` for planning a start, the dates, the planned starts and the failing instances; 200 with `pending` for the timer; each within 26 s |
| S3 | the planned starts 20 s after Temporal answered again, before anybody pressed again | the one whose person read that nothing was planned is not there |
| S2 | the same presses again | each has its end within 120 s, and Temporal itself has two new instances, one for each start |
| R1 | the six requests over a stop of 15 s | each has its usual answer within 26 s and without a second press, and Temporal has two new instances |
| W1 | the seven requests while each answer is 1 s late | each has its usual answer: nobody is refused because Temporal is slow |
| L1 | a start by hand that Temporal took and whose answer got lost | both presses while the answers are lost are told 503 `startUndecided`, and after them Temporal has exactly one new instance, the one that the same press names then. It is NOT MEASURED if an answer came before the line was held |
| L2 | a Message start | the same as L1 |
| L3 | a planned start whose Schedule Temporal took and whose answer got lost | the same, with 503 `startUndecided`, and it is listed once, as `scheduled` |

A time begins when the request is sent and ends when its whole answer is read. In part 4 it holds the 3 seconds by which each answer is late.

The deployment beside part 1 is read and has no bar: its own limits are not changed.

## The jobs beside it

Every database test of the platform, every test of the platform without a database, and the types of every project run in jobs of their own, which wait for nothing. A suite counts as run only with its numbers in the log.

## What the trial does not show

- Local mode. The tests of the server with an engine in its own process hold what people are told there.
- The pages in a browser.
- The date of a planned start that comes while Temporal is silent.
- A correlated Message of a version, whose answer comes earlier now and is otherwise as before.

## The second run

In the first run (53281796533) the trial looked for instances under the beginning of a name that no instance has, since the rest is a checksum, so it saw none: S2 and R1 said nothing of them, and L1 and L2 were not measured. B0 now also demands that it sees the two that it started. The first run also asked for the failing instances while an answer from a moment before still served everybody, so eleven seconds pass before the silence. No bar was moved.
