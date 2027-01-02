# The whole product while the engine's Worker hangs

This branch is never merged. The bars below were written before the first run and are not changed afterwards. A bar that falls is a result and no fault of the trial. It repeats the part *product* of run 53266453380, with the two cures that came after it and with a program that asks better. The other parts of that run are not repeated, since nothing that they measure has changed. Its bar H3 allowed six Retries of one instance under way at once; it is read against three, because the two Workers share the count of the database, and two that look at the same moment are the only way past it.

## What fell in run 53266453380, and what was done

- Completions got 500 `internalFailure` after 30 seconds and were never stored: a completion asks the engine for its task first, and nothing ended that question. Now every question for a person ends after 24 seconds, and the answer is 503 with the words that nothing was sent. What is stored and sent by then is 202.
- A Cancel of an incident that a Retry had ended was told as `outcomeUnknown`, though the instance ran on. Now it is `rejected`, once the engine says that the instance runs without that incident.
- The bar P3 wanted such a Cancel to be committed, which was wrong: an instance is cancelled on its own page, by `cancelInstance`. P3 now does that, and P5 has the other Cancel.

## What is done

Built server, built recovery Worker, PostgreSQL 18.7 and a real Temporal. Four instances have three incidents and four tasks each. Everything is given over HTTP as the page gives it.

1. Two completions are given. Once the engine has told their tasks, the database holds them back for up to 4.2 seconds before it stores them (a trigger that only this trial has). Meanwhile the engine's Worker goes, and somebody takes its Tasks and hangs. Then they are stored and sent.
2. Two more completions of the same instance are given, which cannot be read any more, and eleven actions: three Retries of that instance; three Retries of a second one and its Cancel; and on two further ones a Retry and a Cancel of one and the same incident.
3. The Worker stays away until the recovery Worker's own log says for the actions and for the completions that Temporal refused with gRPC 9, for at most 150 seconds after the answers.
4. The Worker comes back. The two completions that got 503 are given again, as a person presses again, and nothing else is given any more.

## The bars

| | What is measured | Holds if |
|---|---|---|
| P0 | one direct sending to the instance once its Workflow Task failed for the third time | it is refused with the words "Workflow Task in failed state" |
| Q1 | what the 15 requests are told while the engine is silent | 202 for the eleven actions and for each completion that is stored, 503 `workSnapshotUnavailable` for the others, each within 26 s. Without at least one completion of each kind it is NOT MEASURED |
| T1 | the recovery Worker's lines with `"code":9` for `operate.incident-action` and `work.completion`, before the Worker is back | both are there, and nothing has an end yet. Without both it is NOT MEASURED, and the ends below then say nothing of a refusal by gRPC 9 |
| P1 | the three Retries and four completions of the instance that goes on | each has one end, committed, and the last of all 15 comes within 180 s after the Worker was back |
| P2 | the same instance | each retried step was called once more, four times in all, and no task and no incident is left |
| T2 | the same instance and Temporal's history of it | it is `completed`, and its history has exactly four completions, one committed for each task |
| P3 | the second instance | its Cancel is committed, it is cancelled, each of its Retries has one end, and no step was called more than once more |
| P5 | the two further ones | the Retry is committed, the Cancel of the incident `rejected` and the instance runs; or the Cancel came first, is committed, and the instance is cancelled. If both Cancels came first it is NOT MEASURED, since nothing promises an order |
| P4 | everything given | nothing is open, and nothing has two ends |

The time of P1 begins when the Worker is called back, before it runs, and ends when a look at the database, each half second, first finds an end of all 15. The two presses fall into it.

## What the trial does not show

- The pages in a browser. That the entries stay and that the same press works again is held by the tests of the page and of the server.
- Starts and planned starts while the Worker hangs.
- More than one Worker or server of a kind.
