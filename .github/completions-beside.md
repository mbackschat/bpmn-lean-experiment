# Whether the actions and completions of healthy instances go on beside silent ones

This branch is never merged. The bars below were written before the first run and are not changed afterwards. A bar that falls is a result and no fault of the trial. It measures `feat/completions-beside`.

## The question

Every Retry, Release and Cancel of an operator, and every completion whose person has gone, is sent by the recovery Worker. Until now one family had one lane, so each instance without an answer held up all others for 7.5 seconds. Now two places are shared, an item without an answer leaves its place after half a second, and of one instance at most three Retries and Releases are under way without an answer. Cancels are never limited, and no kind of action waits for another. Does this hold with the real database, and does Temporal behave as the limit of three assumes?

## The parts

- **cured**: the change on PostgreSQL 18.7, with the product's own Worker, all its families, its settings, lists and leases. Only the engine is a stand-in, which answers after 30 ms or not at all. Each part has a database of its own, and the list of the program under test counts what was filled in, or the part stops.
- **today**: the same program over the sources from before the change. RED IS WANTED HERE for B1, B2, B3 and F1. This lane is also what E1 is compared with.
- **temporal**: one instance with twelve incidents and twelve tasks on a real Temporal server, sent to by the engine's own public interface. Its model is compiled first without a server. Every sending is made once, so that a refusal shows as one.
- **suites**, **units**, **types**: every database test of the platform, every other test of it, and every project with its tests.

## What begins and ends each time

| Time | Begins | Ends | What else goes on meanwhile |
|---|---|---|---|
| A, B1, B2, E1 | with the first question of the Worker about an action or completion | when a look at the database, each 50 ms, first finds the last one stored | the other families of the Worker, which find nothing due but the readings that follow each action |
| B3, F1 | before the action or completion is stored, which itself takes some milliseconds | with the first question about it | the silent ones are asked again |
| C2 | when the engine begins to answer | as A | the questions under way at that moment are answered at once |
| D1 | when the Worker is told to stop | when it has ended and its connections are closed | answers of slow instances that come within their time |
| how long Temporal keeps an input | when the last caller has gone, 8.5 s at most after its sending | when one more input is no longer refused for lack of a place, asked each 8 to 10 s | nothing else is sent to that instance |

## The bars

A to D hold for actions and for completions, each by itself.

| | What is measured | Holds if |
|---|---|---|
| A | 200 healthy instances with one each, none silent | all are stored within 60 s; the time is what B1 and B2 are compared with |
| B1 | the same beside one silent instance that comes first | the last of the 200 is at most 2 s later than in A |
| B2 | the same beside 100 silent ones that come first | the last of the 200 is at most 5 s later than in A |
| B3 | then, while only silent ones are left, one new healthy one each 5 s for a minute | each is sent within 3.5 s |
| C1 | 300 due and the engine silent for a minute | at most 40 questions at once |
| C2 | then it answers | all 300 are stored within 60 s |
| D1 | a Worker with at least 30 questions under way is told to stop | it ends within 35 s, as the operations guide says |
| D2 | a second Worker goes on | all 300 are stored, and none is sent again after its end was stored |
| E1 | 200 Retries of one healthy instance | all are stored, at most 3 of them under way at once |
| E2 | their order | none is sent more than two places away from the order in which they were given |
| F1 | 200 Retries of one silent instance, then its Cancel and an action of another instance | both are sent within 3.5 s |
| F2 | the same, 30 s later | at most 3 of the 200 Retries were ever sent |
| T1 | temporal: three Retries, the Cancel and nine completions to an instance whose Worker is gone | the Cancel and at least one completion find a place |
| T2 | the same where a Worker takes the Tasks and hangs | the same |
| T3 | temporal: three Retries and seven completions wait, the Worker comes back, all are sent again together with one new completion | every one has its answer after at most 3 rounds |
| T4 | the same | each step that was retried was called once more, no other one was, and each completed task is gone |
| T5, T6 | temporal: ten Retries, as without the limit, then the Cancel and a completion | they find a place. RED IS WANTED HERE: it shows what the limit is for |

Two figures have no bar and are wanted all the same: how long Temporal keeps an input whose caller has gone, which decides whether three is a good number, and how many completions are answered "busy" when a silent instance wakes.

## What arithmetic and the stopped clock expect

- A 3.0 s, B1 3.2 s, B2 3.3 s, B3 at most 2.8 s, C1 16 questions, C2 21 s, D1 7.4 s (all simulated, with no time for the database). The database makes A longer, and B1 and B2 with it.
- **E1 may be slower than today.** The list offers three of one instance and is read again each 250 to 500 ms, which is 6 to 12 a second (calculated). Today's one lane is bounded by the 30 ms of the answer and its statements alone, perhaps 15 to 25 a second (guessed).
- T1 and T2: Temporal allows ten unanswered inputs of one Workflow, so three Retries and the Cancel leave six for completions.
- D2 in the lane **today** and C1 there hold by themselves, as one lane asks one question at a time. D1 falls there, as 30 questions are never under way.

## What the trial does not show

- The real engine behind the Worker with many questions at once: the lanes cured and today have a stand-in, and the part temporal has no Worker of the platform. If many questions slow down an engine with one Worker, the 40 questions are the number to lower and not the two places.
- Several recovery Workers at once under load. D has a second one after the first.
- Old backlogs of settled actions. The tests of the lists compare the pages they read.
- Silent instances whose history is long, and an engine whose server restarts while inputs wait there.
