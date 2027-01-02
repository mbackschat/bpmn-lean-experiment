# What each step costs on a real Worker: what counts, before the run

2 January 2027, written before any of it ran. In INTAKE-10 every Workflow Task and every question was one turn, all of the same length, and the turns of a Worker were divided by a need read in the same stand-in. So the 50, 75 and 90 % there are not those of a real Worker. This trial measures what they are. Nothing here decides for or against a design; the limits below say when a number may be used.

## K, the cost of one step

Two Workers with one whole processor each: one serves the instances alone, the other the parts, keys, commands and rooms. Temporal and PostgreSQL stand on the same machine, which has nothing else to do. One thing is done, then nothing for 300 ms, then the next.

**What is measured.** The time begins right before the client sends its request and ends 300 ms after the client has its answer. Read at both ends is the processor time of the control group of each container: both Workers, Temporal, PostgreSQL. What the container uses while nothing is asked of it is read in a control row and taken off by the time. The time of this program itself is not in it. A second span of 300 ms behind each shows whether something came late.

**Warm** is a Workflow that the Worker holds in memory and that was touched before. **Rebuilt** is the first touch after the Worker ended and began again, 20 s after it is ready, each time another Workflow, so its history is read and replayed. An instance that only waits has a short history, and that of a part stands in the middle of its Run; both are printed.

| Row | What it is |
|---|---|
| a question | `intakeAskTogether` for one Message that the instance accepts |
| hears "stored" | the word of a part with an identifier that the instance does not wait for, so the step alone |
| a question as a stored word, takes a Message as a stored word | the instance's side of D, and its answer, heard by a Workflow that nobody serves |
| takes a Message | the delivery of version 9. The small instance ends with it, and its entry is removed, which the other Worker's column shows |
| a look, an entry comes, an entry goes | a part with 20 and with 700 entries with three variables each |
| a whole Message | from its acceptance to the command's result, for a receiver that ends with it, and for nobody; by version 9's places and by D's stored word |
| a command hears a word | the smallest step of a command, which waits in the line of its key |
| a room reads | the way of D: what Temporal shows of the instance. Spans that hold one reading alone, by the history |

The small model waits for one Message. The large one has 57 elements and sixteen open waits, ten of them Timers, the largest of our collection that waits for a Message and that one deployment holds. The prototype's index refuses an instance with a called Process, so a User Task stands in the place of its call, and its Timers are hours instead of seconds. Nothing is said about an instance with a called Process.

**When a number counts.** The control row has a median within 0.5 ms of nothing for the Workers. What comes late is at most a tenth of the row's median or 0.5 ms. Two jobs on two machines measure the same; their medians, divided by the time that each machine needs for the same sum, differ by at most a third. A row that misses one of these is named as uncertain, with both numbers. The median, the 95 % and the mean are all printed; what a Worker needs for a load is calculated with the mean.

## U, how busy one Worker is

One Worker with one whole processor serves everything. Real instances come at 75, 150, 225, 300, 450 and 600 a minute, each rate for 45 s and then measured for 120 s.

**The short model** is a Start, a User Task, a Message by business key, a Service Task and an End. The prototype cannot begin a Process by a Message. In its place a Message is sent before each start that finds nobody, by a variable, so its search is paid and then the start; the one thing missing is the command's own start of the instance. People look for their task at the rate of patient ones, as in the trials before. **The ordinary model** is that of all trials before, with one Message by key, so that the 0.145 s for an instance of version 9 can be compared.

**When a rate counts.** At least 95 % of what was begun is finished, by the rules of the earlier trials, and the machine is at most 85 % busy. The first rate that misses ends the course. Server and database need about 0.41 s of a processor for one instance, so a machine with four processors should be full near 400 a minute, and **600 a minute will very likely not be measured but calculated**. I expect 300 to be the last that counts, and the Worker then to be 60 to 80 % busy.

**What follows.** The price of an instance is the Worker's use divided by the finished ones. If the prices of the rates that count differ by at most 15 %, the use at 600 and the rates at which one, two and four Workers are 50, 75 and 90 % busy are calculated from their mean; if they differ more, from the one of the highest rate and the range is said. Two and four Workers are calculated as if each did its share and a second one cost nothing more. That is not measured here. Version 9's yardstick stands: above 0.28 s for an instance there is no reserve for 600 a minute, above 0.56 s the design stops.

## T, the same stop on the server

One Worker for everything; small real instances over 20 names begin 60 s before their Message; 5 Messages a second. The need is read with a whole processor for 60 s, then the Worker gets the share of a processor at which that need is the wanted use. It stands still for 20 s and the Messages go on for 240 s. Open Messages are counted in Temporal's list at the return and 60, 120, 180 and 240 s after it.

The long courses are not in the first run: at which use they have to be is said by the model of INTAKE-10 with the costs of K. **They come in a second run, at the lowest use at which the model says that the jam keeps itself going and one step below it.** The steps are 50, 60, 70, 75, 80, 85 and 90 %. Here the small round alone runs, for version 9's places, D, and D with D 7, so that every step of it is known to work.

**The model may be used for a decision** if at both uses it says the same as the server about whether the open Messages fall in each whole minute, or stand within five of their number before the stop, and if its number of open Messages is at no minute both more than twice or less than half of the server's and more than 20 away from it. Otherwise it may not, and the server's courses stand alone. A course says nothing if the Worker's use before the stop is more than ten points from the wanted one, or the machine is more than 85 % busy.

A missing RESULT line is NOT MEASURED. No limit is changed after the run.

## Read afterwards: the first run

2 January 2027, commit `7dd43eb782`. The limits above are as they were.

**K did not run.** Its small round measured all 35 rows, but one first fact was wrong: 4.75 questions for one that was asked. The row's own four questions were counted together with fifteen asked right before it, since Temporal 1.31.2 publishes its counts once a second (`common/metrics/config.go`, the interval of `tally.NewRootScope`) and a row read them at once. Only the counts of requests were wrong; the processor time is read from the control groups and does not pass through the server. The second run waits two seconds before each reading, and `costs-rows.test.ts` holds that against a server that publishes as late. The line "FEWER TESTS THAN EXPECTED" had nothing to do with it: 171 tests were there and the workflow named 230, which nobody had counted.

**U, one Worker with a whole processor.** The price is the Worker's processor time for one finished instance.

| Course | 75 | 150 | 225 | 300 | 450 | Price that counts | Use at 300 and 600, calculated |
|---|---|---|---|---|---|---|---|
| U 1, short | held | held | held | **not held**: 221 finished, Worker 43 %, machine 52 % | | 118 ms (116 to 120) | 59 %, 118 % |
| U 2, short | held | held | held | held, Worker 52 % | 446 finished, machine 91 %, does not count | 104 ms, the highest rate, since the prices differ by 23 % | 52 %, 104 % |
| U 3, ordinary | held | held | held | held, Worker 66 % | 380 finished, machine 94 %, does not count | 140 ms (132 to 151) | 70 %, 140 % |

**300 a minute was held in two of three courses.** In U 1 half of the machine and more than half of the Worker were free when the instances fell behind, so processor time was not what was missing. Its calls were slower from the first rate on (95 % of the starts 310 ms against 96 ms in U 2, the same model). What was slow was not recorded; the store's disk is a guess. A later course has to record how long the machine waits for its disk and for its host.

**T** ran its small round alone, at 120 Messages a minute and with a stop of 10 s. It shows that every step of the three ways works and says nothing about a jam.

## Read afterwards: the second run, K

2 January 2027, run 53301938227, commit `d327f0b764`, four jobs on four machines. All 35 rows ran in both halves, and each row counted its own requests alone.

**By the limits above no number counts, and why.** The control row had to lie within 0.5 ms of nothing for the Workers, and it lay 2.5 to 9.6 ms below. The Workers were still warming up while it was read, so its mean was too high and too much was taken off from every row. Each row has a second control of its own, the 300 ms behind each thing, in which nothing was asked. **Taken from that one instead, each container that was asked nothing shows 0.0 ms in every row on all four machines,** so the numbers below are used. The correction was made after the run, and whoever needs the letter of the limit has to run K again with a warm-up before the control row.

Medians in ms of a processor, the two machines side by side:

| Thing | Worker | Temporal | PostgreSQL |
|---|---|---|---|
| a question to an instance, small / large | 2.7, 3.2 / 2.8, 3.2 | 4.8, 6.4 / 3.9, 5.5 | below 1 |
| an instance hears "stored" (one step) | 3.1, 3.7 | 10, 16 | 5.6, 8.2 |
| a question as a stored word (two steps) | 6.4, 7.9 | 21, 32 | 13, 19 |
| takes a Message, as version 9 delivers it (three steps) | 11.1, 14.1 | 31, 46 | 21, 30 |
| takes a Message as a stored word (three steps) | 11.0, 13.9 | 31, 45 | 21, 29 |
| a question to an instance that has to be rebuilt, small / large | 22, 30 / 30, 41 | 7, 10 / 8, 12 | about 1 |
| a look into a part of 20 / of 700 | 3.1, 2.9 / 3.0, 3.0 | 5.5, 4.1 / 5.4, 4.3 | below 1 |
| an entry comes, 20 / 700 (two steps) | 6.4, 6.2 / 6.4, 7.1 | 29, 21 / 29, 23 | 16, 10 / 15, 11 |
| an entry goes, 20 / 700 | 3.4, 3.2 / 3.3, 3.3 | 12, 9 / 14, 10 | 6, 4 / 7, 4 |
| a look into a part that has to be rebuilt, 20 / 700 | 46, 32 / 52, 31 | 11, 9 / 14, 11 | about 1 |
| a command hears a word; rebuilt | 2.9, 3.0; 12.4, 11.4 | 13, 11; 14, 12 | 6, 5; 6, 5 |
| a room reads what Temporal shows | about 15 | 34, 26 | 15, 8 |
| **a whole Message, version 9** | 52, 54 (instance 20, intake 32 to 34) | **110, 91** | **66, 51** |
| **a whole Message, D's stored word** | 46, 46 (instance 16 to 17, intake 29 to 31) | **109, 85** | **68, 50** |
| a whole Message for nobody, both ways | 16 to 17 | 42, 34 | 23, 18 |
| one person's task, start; done and the end | 11, 13; 7, 8 | 13, 17; 10, 14 | 9, 10; 5, 6 |
| a small / large instance to its wait | 34, 40 / 46, 56 | 51, 66 / 53, 71 | 33, 43 / 34, 44 |

**Do the two machines agree?** Divided by each machine's time for the same sum, the medians may differ by a third. For the instances K 1 and K 2 agree in every row for the Worker that did the work (at most 1.33) and for PostgreSQL above 2 ms; for Temporal they do not in two kinds: the step that hears "stored" (1.38 and 1.37) and the small instance's stored question (1.35). K 3 and K 4 agree for Temporal and PostgreSQL in every row above 2 ms, and for the Worker in all but three: an entry that comes to a part of 700 (1.34), a Message for nobody by D's word (1.34) and the rebuilt look into a part of 700 (1.37). These are uncertain; both numbers stand above. The room's reading was corrected by the control row behind the new Worker and is rougher than the rest.

**What follows.**

- **All entries cost the same whether a part holds 20 or 700,** and a stored Message costs the instance what a delivered one does. What is dear for a Worker is rebuilding: about 20 to 50 ms, seven to fifteen ordinary steps.
- **A whole Message costs Temporal about three times what the intake's Workflows cost, and twice what both Workers cost together.** With the database it is three to four times the Workers' share. Temporal's price goes with each stored step and Signal (about 10 to 16 ms, and 5 to 8 ms of the database), not with what a Workflow does in it.
- These are prices of one thing alone on an idle machine. Under load Temporal needs less for each: for a whole instance 264 ms at 75 a minute and 216 to 231 at 300 (U 1 and U 2), 334 and 266 (U 3). Sums of this table are upper limits for the server.

## The second set: T in full, and U at 300 a minute again. Limits before the run

Written on 2 January 2027 before any of it ran. What stands above for T and U goes on to hold; this adds what was open there.

**Which uses.** The model with the prices of K (INTAKE-12) has version 9's places miss the first line at 85 % and hold it at 80 %, so by the rule above these two are run. D with D 7 gets the same two. **Both get 110 % as well,** since the model shows the large difference only there.

**What the model says, open Messages at the return and 60, 120 and 180 s after it:**

| Use | Version 9's places | D with D 7 |
|---|---|---|
| 80 % | 101 / 58 / 1 / 1 | 101 / 22 / 1 / 1 |
| 85 % | 101 / 104 / 10 / 1 | 101 / 47 / 1 / 1 |
| 110 % | 117 / 357 / 654 / 954, **2 a minute end well** | 123 / 181 / 209 / 230, 279 a minute |

**At 110 % open Messages cannot fall,** so the first line says nothing there. Read instead is how many Messages a minute end with "committed" from 60 to 240 s after the return, against the 273 that the Worker could do. It still finishes if these are at least two thirds, 182 a minute; else it collapses. The Worker has to be at least 90 % busy before the stop, or the course says nothing.

**What decides.**

- **D with D 7 is refuted as the cure above capacity** if it finishes less than two thirds there.
- **The reason to change falls** if version 9's places finish at least two thirds there.
- **D with D 7 is refuted below capacity** if at 80 or 85 % its jam keeps itself going where that of the places ends.
- A Message that an instance took twice, or one that is still open after the course although its Worker has a whole processor again for 150 s, is a fault of the prototype and named as one.
- One course for each case is one reading. If places and D with D 7 lie on different sides of a line by less than a fifth of its value, the pair says nothing and is run again.

**U at 300 a minute again.** The short model at 150 and then three times at 300, each measured for 120 s, on two machines. In the first set one of two machines missed 300 with half of its processors free. Each window now also tells the share of time in which the machine waited for its disk, the share that its host took away, a write of 4 KiB with a sync each second on the disk that holds the containers, and the mean time of one of the server's own writes of a Workflow.

- **300 is held** if all six windows hold. The first that does not ends its course, and then the rate is "not always held", whatever the others say.
- **The disk is the cause** if in the window that fails the median of the syncs or the mean of the server's writes is at least twice that of the windows that hold. **The host is the cause** if it took away at least 5 % there and less than half of that elsewhere. If neither is so, the cause stays open and is called that.
- If all six hold, the failure of the first set stays unexplained, and it is said that one of eight windows at 300 failed.
