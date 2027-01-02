# What the first trial of the actions and completions left open

This branch is never merged. The bars below were written before the first run and are not changed afterwards. A bar that falls is a result and no fault of the trial. It measures `feat/completions-beside` with its later changes. The first trial is run 53261416945.

## The questions

1. A fourth Retry of an instance waits until one of the first three has its answer. Is it sent within about a minute once the instance answers again, and not after up to five?
2. Is one action ever under way twice at the same moment, also with two recovery Workers?
3. The limit of three made 200 Retries of one healthy instance slower, 10.3 a second and not 25.2. The list now says that it holds something back, and the loop asks again as soon as it has an answer. Is that enough, also with 5,000?
4. In the first trial Temporal answered seven inputs with gRPC 9 (FAILED_PRECONDITION) after a Worker had hung. Does everything that people gave such an instance end right through the product itself?

## The parts

- **cured**: the change on PostgreSQL 18.7, with the product's own Worker, all its families, settings, lists and leases. Only the engine is a stand-in, which answers after 30 ms or not at all.
- **product**: the built server and the built recovery Worker of the platform over PostgreSQL, beside a real Temporal. Two instances have three incidents and four tasks each. The engine's Worker is taken away and somebody takes its Tasks and hangs. Then seven requests go to the one instance, three Retries and four completions, and four to the other, three Retries and a Cancel, all over HTTP as the page sends them. After that the Worker comes back, and nothing is sent by the trial any more.
- **without**: the lane *cured* without the pause of one minute and without the sign that the list holds something back. E1 AND G2 ARE WANTED RED HERE. G1, H1, H2, H3 and J2 hold there as well.
- **today**: E1 and E2 alone, over the sources from before the change, for the comparison on the same day.
- **suites**, **units**, **types**: as in the first trial, since the list of the actions, the loop and two pages changed.

## What begins and ends each time

| Time | Begins | Ends | What else goes on meanwhile |
|---|---|---|---|
| E1, J1 | with the first question of the Worker about an action | when a look at the database, each 50 ms, first finds the last one stored; J1 after 20 s whatever is left | the other families of the Worker |
| G2 | when the stand-in begins to answer | with the first question about the fourth Retry | the three others are asked again |
| J2, K1 | before the action or completion is stored | with the first question about it | the 5,000 Retries; the silent ones are asked for the first time |
| one look at 5,000 | when the list is asked for | when it is there | nothing |
| P1 | when the engine's Worker is called back, before it runs | when a look at the database, each half second, first finds an end of each of the eleven | the readings of the two instances |

## The bars

| | What is measured | Holds if |
|---|---|---|
| E1 | 200 Retries of one healthy instance | all are stored, at most 3 under way at once, at least 12.6 a second, which is half of the release before the change in the first trial |
| E2 | their order | none is sent more than two places away from the order in which they were given |
| G1 | three Retries of a silent instance, a fourth after 190 s, all silent until 200 s | the fourth is not sent before the instance answers |
| G2 | then it answers | the fourth is sent within 70 s, and all four are stored: the pause of 60 s, before it an attempt of 7.5 s that had just begun, and the rest for the looks |
| H1 | two Workers at once, 30 silent instances, 150 healthy ones, and 100 Retries of one | no action is ever under way twice at the same moment, counted for each identifier in the stand-in, over at least 250 of the 280 |
| H2 | the same | the 250 that get answers are all stored within 60 s, and none is sent again after its end was stored |
| H3 | the same | at most six Retries of the one instance are under way at once |
| J1 | 5,000 Retries of one healthy instance | at least 10 a second are stored in the first 20 s |
| J2 | then five actions of another instance | each is sent within 3.5 s |
| K1 | 16 new completions while a hundred silent ones are asked for the first time | each is sent within 4.5 s |
| P0 | product: one direct sending to the instance once its Workflow Task failed for the third time | it is refused with the words "Workflow Task in failed state", so that the case is the one of the first trial |
| P1 | the seven requests to the instance that goes on | each has one end, committed, and the last of all eleven comes within 180 s |
| P2 | the same instance | each retried step was called once more, four times in all, and no task and no incident is left |
| P3 | the other instance | its Cancel is committed, it is cancelled, each of its Retries has one end, and no step was called more than once more |
| P4 | everything given | nothing is open, and nothing has two ends |

K1 does not replace B3 of the first trial, which allowed 3.5 s and fell with 3.84 s. That one waited for the ordinary place: while nobody answers, that place asks one question a second, by turns about what is new and what has waited longest, and the list it takes from is the one that it asked for with the question before. So a new one can have three others before it. No silent instance holds the place, and nothing is lost. The bar was written from a wrong calculation, and the guide now says four seconds.

## Why Temporal answered with gRPC 9

Read in the source of Temporal Server 1.31.2, and P0 is to confirm it. A Worker that takes a Workflow Task and hangs makes that Task run out of time, which Temporal counts as a failed attempt. From the third attempt on `service/history/api/updateworkflow/api.go` refuses each new input at once with "Unable to perform workflow execution update due to Workflow Task in failed state." (`failUpdateWorkflowTaskAttemptCount`), before it keeps anything of it. When the attempt of the hanging Worker ran out, the inputs that waited were given back as "workflow update was aborted" with gRPC 14, which the log of the first trial shows ten times within 50 ms. The Temporal SDK repeats that one by itself, and the repeats met the refusal above until the Worker that had come back finished its first Task. So the refusal says nothing of the input. The platform takes it for no answer, keeps the action open and sends it again under the same identifier.

## What arithmetic and the stopped clock expect

- E1 about 40 a second without the time for the database (simulated: 60 in 0.9 s, before 5.4 s), perhaps 20 to 25 with it (guessed).
- G2 about 43 s, and in the lane *without* about 115 s (calculated from the pauses). On the stopped clock with other times 49 s and 288 s.
- K1 half of them within 2.2 s, the longest 4.0 s (simulated).
- One look at 5,000 open Retries 20 to 60 ms (guessed). J1 may fall if it is much longer, since the list is then asked for after every two or three answers.

## What the trial does not show

- More than one instance that hangs at once at a real Temporal.
- The pages in a browser. Their tests are in the ordinary checks of a branch.
