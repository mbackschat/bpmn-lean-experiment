# One cause, and who is slow and healthy: limits before the run

2 January 2027, written before any of this ran on a server. Run 53258948420 refuted R and left one pair of V1 turned; the cold reading of the cures found that slow and healthy targets never got through. This trial asks what is left. One GitHub machine of four processors for each job, Temporal 1.31.2 with PostgreSQL 18.7, 128 history shards, Node 26.15.1 (before: 18.4 and 26.14.0; Node's V8 is the same but for one correction). Answers stand in lines that begin with `RESULT`, all others begin with `READING`. A part without a whole result says NOT MEASURED. **The limits of C, O, V1 and of R's release are those of [INTAKE-7-CURES.md](INTAKE-7-CURES.md), and no limit is changed after the run.**

## Each measured time says beforehand what begins and ends in it

| Measured time | What happens in it | What may neither begin nor end in it |
|---|---|---|
| R 1 to 4, calm: 210 s, from 30 s after the healthy ones began | healthy instances only | anything silent |
| R 1 to 4, silence alone: from 150 to 390 s after the first silent Message | 150 Messages a minute come and go into the rooms; rooms ask | the end of any silent Message |
| R 1 to 4, control: 150 s | healthy instances, so many more that the Workers use as much as in the silence | a change of the rate, which ends 25 s before |
| R 5 and 6 | as R in the trial before | as there |
| S 1 and 2, before: 90 s | 300 Messages a minute; in the last 10 s the instances' Worker has its smaller share | a stop |
| S 1 and 2, the stop: 20 s | the same Messages; the instances' Worker stands still | nothing else |
| S 1 and 2, after: 120 s | the same Messages go on | a further stop |
| S 3: 120 s, and up to 120 s without new ones | 300 Messages a minute for 64 names, whose parts answer after 3 s | nothing else |
| O, each burst of 20 pairs | the pairs are sent; in two bursts the Worker with the lines stands still | the pairs of the burst before, but for those left to their own step |
| V1, from the return on | the waiting Messages are delivered | a further stop |

## R 1 to 4. Is it the bundle?

**Found before the run.** The SDK loads every module of a Workflow bundle anew for each open Workflow. With the kernel in it an open Message takes 630 KiB, without it 57 KiB. One clean-up of the whole memory with 1,000 open took 0.97 s of a processor against 0.13 s. This was measured in the SDK's own sandbox on a Mac, not on this machine and not in a Worker. In the trial a Worker may use a quarter of a processor, so such a clean-up can hold it about four times as long as it takes.

**Arranged.** In each job both bundles, one after the other on one machine, each with new Workers, its own calm and its own control at the same use; in two of the four jobs the whole bundle comes first, in two its own. Each Worker writes every clean-up of its memory into its log (`--trace-gc`).

| Number, while Messages only wait | The whole bundle | Its own |
|---|---|---|
| heap of the fullest thread behind a clean-up | 300 to 500 MiB | 60 to 200 MiB |
| longest clean-up, from the start of its marking | 2 to 5 s | 0.2 to 1.6 s |
| 95 % of the healthy Messages | 1.5 to 3.5 s, over twice the calm | under 1.5 times the calm |
| slow healthy Messages (over twice the calm's 95 %) that met a clean-up of 0.2 s or more | over 70 % | few slow ones |

The thread of the instances holds the kernel in both, so its clean-ups stay.

**IT IS THE BUNDLE** in one job only if all four hold: 95 % against its calm grows with its own bundle at most 0.6 times as much as with the whole one; the longest clean-up takes at most 0.7 times as long; the fullest thread holds at most 0.6 times as much; and at least half of the slow ones met a clean-up with the whole bundle. Otherwise **REFUTED**, and the reason stands beside it. **SAYS NOTHING** where the whole bundle does not slow them by half and 500 ms, since then the fault did not come. I expect IT IS THE BUNDLE in three of four jobs or more with 70 %.

Besides, silence alone is judged for each bundle by R's limits of before (95 % over 5 s, or more than 1.2 times and 500 ms longer than in the calm). I expect NOT REFUTED for its own bundle in three of four with 70 %, and REFUTED for the whole one in three of four with 80 %.

## R 5 and 6. The release

As before, with its own bundle alone. The two jobs are put together and judged by the same limits. In the run before both pairs together were REFUTED, and the release cost more than the same load: 501 to 3,775 ms with one silent instance (control 2,511) and 723 to 5,365 ms with ten (control 2,204). I expect it to be better now, and NOT REFUTED with 45 %: the calculation of [INTAKE-7-CURES.md](INTAKE-7-CURES.md) that the two small Workers are 80 to 100 % full in these minutes still stands.

## S. Slow and healthy

**S 1 and 2, the Worker stands still, two jobs.** Two whole Workers, one for the instances, one for the parts, lines and Messages. 300 Messages a minute, each to an instance of its own that waits for it. After 80 s the trial reads what the instances' Worker uses and gives it three times that. Then it stands still for 20 s and goes on, and the Messages go on as well.

**REFUTED if** one Message that was sent before the return is open two minutes after it, or if any ends otherwise than with its instance. SAYS NOTHING with fewer than 90 Messages in the 20 s, or if the share is not two to four times the need. Over the stand-in the slowest takes 85 s, at 12 a second with 30 answers a second. I expect NOT REFUTED in both with 80 %.

**Added on 2 January 2027 after run 53267587014 and before the next one; no limit is changed.** S 1 and 2 measured nothing there. 1,155 instances wait for one name, a part holds at most 700, and so it divided. The trial asked the first part alone, which holds none itself from then on. Now the halves are counted, and the first Message is sent once all stand and no part holds more than 700, so that no such division runs in the measured time. The small round has as many instances. At the end the trial tells how many parts there are; one may still divide because Messages come quickly. I expect what stands above.

**P, the first parts, one job, added on 2 January 2027.** The next version of the design begins all 1,024 first parts of a population before its first command. The job tells how long that takes, with 32 and with 128 starts at once, also after a beginning that broke off at part 600, and what it costs the processors. It judges nothing and holds nothing back. I expect 5 to 20 s for all with 32 at once, and that the second beginning is as fast as the first.

**S 3, slow parts.** The same Workers; every part takes three seconds to answer, as the places for the questions see it (the trial holds the question back before it is sent, so Temporal's own places do not feel it). **REFUTED if** one is open two minutes after the last was sent or finds anybody. The old code left 900 of 900 open over the stand-in. I expect NOT REFUTED with 90 %.

## V1 and O. The order of one key

**V1, four jobs, as before.** The turned pair of run 53258948420 is explained by a mistake of the trial: in the two jobs that end only the instances' Worker each second Message waited for the acceptance of another one's first. That is not proven, since the run kept no histories. Now each waits for its own; the numbers say for each pair which one stood in the line first (`cameTurned`), and a turned pair prints the histories of the line and of both Messages. A pair that came in order and ends turned is the engine's fault and refutes. I expect no pair turned in 20 with 95 %.

**O, two jobs.** With one sender who sends one after the other, the half in the line could hardly fail. So now two of three pairs there have a repeat: the first Message is sent by two senders at once, and the second goes as soon as one of them has heard; or the first is sent again behind the second. In two of the six bursts in the line the Worker that holds the lines stands still meanwhile. The limits are those of before: one turned pair refutes, and where none of the others is turned it SAYS NOTHING. I expect none of 240 turned with 95 %.

## C. Healthy Messages beside 150 that hang, one job

Once more, since the places changed: for the looks and for the questions of the commands 24 as before, and 24 more for those who had to give way once, where nobody has to. So at most 120 questions of a Worker are under way instead of 72. I expect NOT REFUTED with 85 %.

## What this cannot say

- Ten Workers whose places are all taken reach the 1,200 questions that Temporal takes of one Namespace at once. This is not tried. Besides, a question that was given up lives on at the server for up to 10 s if its instance is in a Worker's memory. Each new target that hangs can add one of them for 10 s, until it is known as slow.
- One Worker keeps up with about 424 rooms of silent instances (calculated). With more their Messages hear it later than after ten minutes: with 1,000 rooms the last one after 37 minutes, over the stand-in.
- A full Worker of a whole processor stays unmeasured.
