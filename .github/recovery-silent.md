# Whether the readings go on beside instances that get no answer, and beside an engine that is slow

This branch is never merged. The bars below were written before the first run and are not changed afterwards. A bar that falls is a result and no fault of the trial.

## The question

The first trial of this form (hosted run 53235069305, 2 January 2027) showed that the form is right and its edges were not: 300 instances that fell silent together halved the readings of the others for as long as they were the longest due, and single steps waited for up to 29 s behind them. Two statements read more with the number of open instances. A review found that after an outage one instance each 250 ms was read while four places were free, and that a slow list had instances asked about twice. All of that is corrected. The bars of the first trial stand as they were, also the one that it just missed (a1), and those of its parts that held are measured again.

The trial runs the loop, the lists, the leases and the settings of the product. Only the engine is a stand-in, which answers after 60 ms or as the part says.

## The parts

- **together**, 100,000 open, two Workers: 300 fall silent at the same moment. Once with 600 always due, which shows how many are read, and once with 33 steps a second, which shows how long each waits.
- **full**, 100,000 open: the same moment with 900 always due, two Workers. With the 300 silent ones that is more than the 1,000 that a page of the news has, and the silent ones come first in it. Then 5,000 due and an engine that answers nobody for 3 minutes, one Worker.
- **row**, 100,000 open, one Worker: 300 are silent and nothing else is due for 3 seconds, so that the Worker takes one of them after the other and has no answer to go by. Only then come 15 steps a second. After that the engine answers nobody for a minute, and then again.
- **slow**, 450,000 open, four Workers, 20 silent, 50 steps a second for 20 minutes: in the second 5 minutes the engine answers after 1 s.
- **ordinary**, 450,000 open, four Workers, 20 silent, 67 steps a second for 12 minutes.
- **outage**, 100,000 open, one Worker: 900 are due and the engine answers nobody for 10 minutes. Then it answers each question after 60 ms.
- **edges**, 100,000 open: an engine with one thread that answers 5 questions a second in an order by chance, for 2 minutes with 2,500 due, one Worker. Then 33 steps a second while the list of the news takes 300 ms longer than it does, once with one Worker and once with two.
- **tests**, which begin at once and beside all others: the tests of the change on a real PostgreSQL, the guard of the recurring statements among them. Read them first.

Where a part says RED IS WANTED HERE the cure is taken out by the product's own setting: no more questions than places (`PLATFORM_RECOVERY_QUESTIONS_AT_MOST=4`), as before. An operator who chooses that gets those readings, too.

## The bars

| | What is measured | Holds if |
|---|---|---|
| c2 | together, 600 always due, the 150 s from the moment on | the others are read at least 6/7 as often as with none silent |
| c4 | together, 33 steps a second | of the others, 95 % wait at most 1 s longer than 95 % did with none silent, and the longest at most 2 s longer than the longest did |
| r | row, 15 steps a second, from the first step on | the same as c4 |
| f1 | full, 900 always due, the 150 s from the moment on | the others are read at least 6/7 as often as with none silent |
| f2 | full, the engine answers nobody for 3 minutes, in each of them | one Worker asks for the list of the news at most 16 times |
| c2, c4, r without the cure | the same with no more questions than places | the bar is missed |
| n1 | row, the engine answers nobody for a minute | one Worker has at most 24 questions under way |
| n2 | row, the 4 minutes after that | of the steps told in the last third 95 % are read within 10 s |
| L | slow and ordinary: the load | at least 95 % of the steps were told, and in ordinary read as well |
| e1 | slow: questions of one Worker at once in the slow minutes, without those about silent instances | at most 12: 9 in the places and 3 beside them, as the guide of the Worker says |
| e2 | slow: questions in the slow minutes that got no answer though their instance answers | at most 1 of 100 readings |
| e3 | slow: the steps told in the last quarter | 95 % are read within 10 s |
| o1 | outage: the 900, from the moment on at which the engine answers again | all are read within 56 s, as the batches needed that the readings had before (simulated) |
| o2 | outage: the 10 minutes before | the Worker has at most 24 questions under way |
| k1 | edges: the engine with one thread | one Worker has at most 35 questions under way; the guide says 28 as simulated |
| t1 | edges, one Worker, the slow list of the news | at most 1 of 100 readings is about an instance that was read for the same step in the 5 s before |
| a1 | ordinary: the list of the news as the Workers themselves ask for it | in every slice at least 99 of 100 took under 20 ms |
| a3 | ordinary: its course | half of each slice took at most twice as long as half of the first one, plus 1 ms |
| w | ordinary: from the page that told a step until its reading is stored | 95 % within 1.6 s, twice what the sketch had, and the longest within 10 s |

Beside each list stands how long `SELECT 1` took in the same Workers in the same slice. That is what the computer alone adds.

## What reading and arithmetic expect

These are expectations and no bars.

- c2 and c4 hold: on the simulated clock two Workers read 66 a second beside 300 silent ones, as with none, and the longest step waits 1.4 s longer. With no more questions than places it is 39 a second.
- r is the one in danger. One Worker with 300 silent ones and nothing else to do first fills all its questions with them. Simulated, 95 % wait 1.1 s longer and the longest 4 s longer, so both of its limits may fall. The first trial had 0.6 s and 5.7 s.
- o1: 39 s on the simulated clock with answers after 100 ms.
- a1 may fall again. In the last slice of the first trial 99 of 100 took under 21.3 ms while `SELECT 1` took 3.0 ms, so the list itself and not the computer was the slower one, and half of its looks took 5.1 ms in place of 3.5 ms.
- t1 speaks of one Worker. Whatever another Worker reads while a look is under way, this one cannot know. The reading with two Workers has no bar and shows what that costs: about one question in three by arithmetic while a look takes 300 ms, and one in fifty at the 4 ms of an ordinary one.

## Added on 2 January 2027, after run 53242552960 and before the next one

- **Why c2 fell.** 38.2 a second were read against 95.2, by a fault of the product that a fault of the trial brought to light. Two Workers each had a full page in which only silent instances were left, and a full page was used up before the next one was asked for. Simulated, it was 7 a second against 66. A page whose rest gets no answer is now given up for the next one.
- **The fault of the trial.** With 600 always due it took away all 300 silent ones from the number of those due, also before they were told of and while they waited for their next turn. So 1,200 were due and not 900. It now counts the others alone. The bar of c2 stays as it was, and f1 has the full page on purpose. Run 53242552960 is what f1 reads without the cure: 38.2 against 95.2.
- **f1 is expected to hold:** simulated, 68 a second beside 300 silent ones, against 66 without.
- **f2 is expected to hold:** simulated, the list is asked for 14 times in the first minute and 11 or 12 times in each that follows.
- Everything else is measured again, since the cure changes the claims of all parts.

## What the trial does not show

- The real engine, and what many questions at once do to it. The stand-in answers as late as it is told to, however many it has.
- The other fifteen families of a recovery Worker, whose work shares its thread and its connections. The guard among the tests runs them all, but measures no time.
- A backup, a re-reading after an update and an old backlog. The last trial measured them with the sketch, whose lists and statements are the same but for the list of the silent ones.
- Workers that end in the middle of an attempt, and a network between the Workers and PostgreSQL.
