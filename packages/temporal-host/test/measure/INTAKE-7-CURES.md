# The cures of what the large trial refuted: limits before the run

2 January 2027, written before any of this ran on a server. Run 53251191758 refuted three things; this trial asks each of them again with its cure, and nothing else. One GitHub machine of four processors for each job, Temporal 1.31.2 with PostgreSQL 18.4, 128 history shards, Node 26.14.0. Answers stand in lines that begin with `RESULT`, all others begin with `READING`. A part without a whole result says NOT MEASURED. **No limit differs from those in [INTAKE-6-FULL.md](INTAKE-6-FULL.md), and none is changed after the run.**

## Each measured time says beforehand what begins and ends in it

In the trial before, the measured time of R began after 600 s. Exactly then the release of 1,500 waiting Messages began, so the number told of two events at once and could prove neither. So each measured time has a row here. **If the readings show that something else began or ended in it, its result says so and it proves nothing** (`foreign` in the result).

| Measured time | What happens in it | What may neither begin nor end in it |
|---|---|---|
| R, calm: 210 s, from 30 s after the healthy ones began | healthy instances only | anything silent |
| R, silence alone: from 150 to 390 s after the first silent Message | 150 Messages a minute come and go into the rooms; rooms ask | the end of any silent Message |
| R, the release: from the first refusal to the last one of a Message that waited at that moment; the histories tell both | the rooms tell those who waited; others still come and are refused at once | nothing is excluded |
| R, after it: from 780 to 980 s | each Message that comes is refused at once | the release |
| R, its control: 150, 110 and 110 s | healthy instances, so many more that the Workers use as much as in the time it stands for | a change of the rate, which ends 25 s before |
| C: 210 s each: nobody hangs; 150 hang; all places full | healthy instances, and from the second on what hangs. In the third four new ones come each second | the coming of the 150 (ends 15 s before the second) and of the 150 parts (ends 10 s before the third) |
| V1, from the return on | the waiting Messages are delivered | a further stop |
| O, each burst of 20 pairs | the pairs are sent | a stop, or the pairs of the burst before (5 s earlier; those that are left to their own step ask after 10 s and do reach into the next bursts) |

## What was changed

- **V1:** a Message with a key is accepted only once it stands in the line of its key. Before, the command asked for its turn by a step of its own, and no order holds between steps of two Workflows.
- **C:** a question that hangs leaves its place where others wait, after half a second, or after twice the time of the last answer up to two seconds. 24 places for each kind instead of 16. The five seconds of a question begin as it is sent. Rooms ask on a queue of their own, so they hold none of the hundred places for the steps of the healthy Messages.
- **R:** all rooms of one Worker process share one pace: 8 Messages a second, or so many that all have heard it within 105 s. Two minutes are allowed by decision; whoever comes later hears it before those who wait.

## V1. Stops, four jobs, and O, the order without any stop, two jobs

V1 is arranged as before, with the same limits: REFUTED if a Message is refused, lost or open 240 s after the return, if one finds nobody although its instance waits, **if a second Message with the same key does anything,** or if an instance does not go on. I expect five of five second Messages to find nobody in each job, with 95 %.

**O:** 240 instances, each with two Messages of one key, the second sent as soon as the first was accepted, in twelve bursts of twenty pairs. Every other burst is accepted in the line, the others are left to the step of the command itself, as before the cure. **REFUTED if** one pair of those in the line is turned round or ends in another way than committed and nobody. SAYS NOTHING if fewer than 100 pairs ended or if none of the others was turned round, since then this arrangement does not bring about the fault at all. I expect no turned pair of 120 in the line with 97 %, and a handful among the others with 75 %.

## R. Silent instances beside healthy ones, read apart, four jobs

Two Workers of a quarter of a processor, 60 healthy instances a minute. Then 150 Messages a minute to one silent instance (two jobs) or ten (two jobs) for 980 s. Then in the same job, on the same machine, the control: two new Workers, nobody silent, and so many healthy instances more that the Workers use as much as in each of the three times.

**REFUTED**, for each of the three times against the calm one, by the limits of before: 95 % of the healthy Messages over 5 s, or more than 1.2 times and 500 ms longer; under 90 % as many finished a minute; one lost; one that finds nobody. Besides, for the whole time: more than 10 questions without an answer to one silent instance in 200 s, a refusal that names none, or a command that is open for more than 12 minutes.

**The control says why, and changes no word.** If the healthy ones are more than 1.2 times and 500 ms slower than in the control at the same use, it says SILENCE COSTS MORE THAN THE SAME LOAD, otherwise NO WORSE THAN THE SAME LOAD. It says nothing if its use is more than a tenth away.

**The release alone has too few Messages in one job** (about 105; 180 are needed), so it says SAYS NOTHING or REFUTED there. The two jobs with as many silent ones are put together, from the times that each of them prints, and judged by the same limits.

| Time | I expect | How sure |
|---|---|---|
| silence alone | NOT REFUTED, 95 % under 0.9 s, no worse than the same load | 80 % |
| the release, 1,500 told in 90 to 115 s, at most 30 in one second | no worse than the same load | 75 % |
| the same by its limits | NOT REFUTED | 50 % |
| after it | NOT REFUTED | 80 % |

**Why only 50 %, calculated before the run:** 1,500 Messages that each take 12 to 20 ms of a processor as they end are 18 to 30 processor-seconds. Within 105 s that is 0.17 to 0.29 processors, beside 0.17 for the healthy ones and about 0.06 for those that come, and the two Workers have 0.5 together. So they are 80 to 100 % full in these two minutes. With two whole Workers the same is a tenth or so. If the release is refuted and the control is as slow, then it is the size of the Workers and no fault of the rooms.

## C. Healthy Messages beside 150 instances and 150 parts that hang, two jobs

Arranged as before: two whole Workers, 60 healthy instances a minute, 150 instances that hang, then 150 parts as well and four new hanging instances a second. Limits as before, for each of the two later times against the first. New in the result: turn, search and delivery for each time alone, and how many searches were put off, for whom and why.

I expect NOT REFUTED with 85 % for the 150 and with 75 % for all places full. Over the stand-in, with twenty new ones a second, the slowest healthy Message takes 0.4 s, and never are more than 72 questions of a Worker under way. What the stand-in cannot tell is the machine, which was 70 % full before. More than four new ones a second are not tried here, since this machine would be full and not the Worker.

## What this cannot say

How many instances may hang: one Worker asks 24 new ones in half a second at most, so 48 a second, and its rooms keep up with about 860 silent instances; with more the count of a room begins anew and its Messages wait longer than ten minutes. Both are calculated. A full Worker of a whole processor stays unmeasured. Messages that reach one instance by different ways, one with a key and one by a variable, have no order, and Signals have none.
