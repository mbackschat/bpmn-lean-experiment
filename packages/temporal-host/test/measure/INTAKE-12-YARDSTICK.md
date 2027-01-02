# The owner's yardstick with one, two and four Workers: limits before the run

2 January 2027, written before any of these courses ran. The yardstick is 300 ordinary instances a minute, 600 as reserve, growth by more Workers, and one troubled thing that never lowers the throughput of the others. INTAKE-10 had one Worker and one length for every turn. Here there are several Workers, and the length of a turn follows from a measured number.

**The load.** 5 or 10 instances a second, each with a Message by business key. An instance does eight further steps, five before its wait and three behind its Message, for its start, its person's task and its service step. Waits begin 60 s before their Message. Parts, keys, commands and rooms are the real Workflows, instances are stubs. Every Message takes the turn of its key.

**The length of a turn** is 145 ms, the Worker time that version 9 counts for one instance with one Message by key [M], divided by the turns that one instance needs here in the way of version 9. So at 300 a minute one Worker is about 73 % busy. It is the same for every kind of step; the trial K will say how they differ, and these courses are then run again.

**Several Workers** as Temporal 1.31 and the SDK do it: a Workflow belongs to the Worker that did its last Task. Its next Task waits there; after ten seconds without being taken, or at once if that Worker has not asked for ten seconds, any Worker may take it, and a Worker that did not hold the Workflow rebuilds it, for which it pays four turns [G]. New Workflows go to any Worker. The Worker that held it already rebuilds nothing [G, from memory of the SDK's core]. A Worker that stands still has taken up to five Tasks and five Activities of each queue from the server just before; such a Task comes back after ten seconds and such an Activity after a minute [G for the five]. Activities cost no turn.

**The ways.** `places`: version 9 as built. `left`: D with D 7, the Message and the looks as stored words.

**What breaks at second 30:**

| Case | Meaning |
|---|---|
| all stand | every Worker stands still for 20 s, as if the machine or the server did |
| one stands | one Worker stands still for 20 s |
| one hangs | one Worker takes things and never does them, to the end |
| silent, fails | one instance whose every step fails at once; Temporal tries it again at once, then after 5, 10, 20 ... s [G, from memory of the server]. One Message comes to it every ten seconds |
| silent, blocks | the same, but each step holds its Worker's Workflow thread for five seconds, after which the SDK ends it [R, `isolateExecutionTimeout`] |

**The lines.**

1. Open Messages fall in each whole minute after the return (seconds 50, 110, 170, 230), or are at most five above their number before the stop.
2. None sent before the return is open at second 170.
3. From second 110 to 230 at least 95 % as many instances end a minute as begin.
4. Beside one silent instance, or from second 110 on beside a Worker that hangs, 95 % of the healthy Messages take at most 1.2 times and 500 ms longer than in the same course without it.

Each Message is taken at most once in every course.

**Said before the run:** 600 a minute on two Workers of which one hangs cannot hold, since the other one would be 145 % busy; that is arithmetic and no fault of the design. 600 on two Workers and 300 on one are both at 73 %, so what holds for one should hold for two when all stand. I expect version 9's places to miss line 1 at 73 % and to hold it at 36 %, and D with D 7 to hold it at both. I expect a silent instance that blocks to miss line 4 with one Worker.

**An added Worker (B 4).** One Worker at 73 % and at 90 % stands still for 20 s; a second one joins at second 110, where the jam stands. Read is the time from then until the open Messages are at most five above their number before the stop. It counts as a cure if that is within two minutes.

**Added after all courses above had run, and before any of these.** One Worker above its capacity (110 %, and 145 % where one of two hangs at 600) showed that version 9's places then finish almost nothing, while D with D 7 goes on. INTAKE-10 refuted D where several instances may match. So the same is asked here: two more instances wait with the key of each Message, or of each tenth one, and do not accept it. Their turns are in the use. One Worker at 73 % stands still for 20 s (lines 1 to 3), and one Worker has 145 % to do. At 145 % a way holds if it finishes from second 110 to 230 at least two thirds of what the Worker can do, which is 207 of 300 a minute, so at least 138.

**Added with the same commit as its course: the line of a silent key.** Three Messages with one key come a second apart to one silent instance, and the course goes on for 40 minutes. By the model's T4 the turn goes back 35 s after the time T of the first Message at the latest, which is ten minutes after it was stored. So each of the three has its end, and the third within 3 times 10 minutes and 35 seconds, and two minutes more for the steps between. T1, reading again while a step is under way, is built into the way `left`.

**Added before its courses ran: several that may match at 90 %.** INTAKE-10 refuted D with three that may match at 75 and 90 %, with a Worker that did nothing but Messages. Here the same is asked with the rest of an instance's work beside them, at 90 %, with two rivals for each Message and for each tenth, and a stop of 20 s, by both ways. The lines are 1 to 3. I expect both to miss line 1 where each Message has rivals.

**Added before its courses ran: three Workers for 600.** Two Workers have no reserve at 600 if one hangs. Three are about 48 % busy each, and two that are left 73 %. Asked by both ways: all three stand still for 20 s, and one hangs for good. Lines 1 to 3, and line 4 against the course on four Workers without trouble (95 % in 58 ms), so at most 570 ms. I expect both to hold.

## Read afterwards

2 January 2027. All of it in the stand-in, every step one turn of 5.8 ms. The limits above are as they were written before each group of courses. Open Messages at seconds 29 / 50 / 110 / 170 / 230.

**A stop of 20 s and a Worker that hangs**

| Case | Version 9's places | D with D 7 |
|---|---|---|
| 300 on 1, all stand | 1 / 101 / 1 / 1 / 1, slowest 34 s: held | the same: held |
| 300 on 2, all stand | 1 / 101 / 1 / 1 / 1, 26 s: held | 25 s: held |
| 300 on 2, one stands; one hangs | held; held, slowest 61 s | held; held |
| 600 on 2, all stand; one stands | held, 36 s; held | held, 35 s; held |
| 600 on 2, one hangs (145 % for the other) | **22 a minute finished, 1,706 open at the end** | 324 a minute, 170 open: lines 1 and 3 missed, as was said before |
| 600 on 3, all stand; one hangs | held, 28 s; held, 95 % in 75 ms from second 110 on | held, 27 s; held, 60 ms |
| 600 on 4, all stand; one stands; one hangs | held; held; held | held; held; held |

My expectation that version 9 would miss line 1 at 73 % was wrong. In INTAKE-9 and INTAKE-10 the Worker did nothing but Messages, so their surcharge in a jam weighed fully; here two thirds of its work are an instance's own steps.

**Above capacity, and a second Worker that joins at second 110**

| One Worker | Version 9's places | D with D 7 |
|---|---|---|
| 90 %, alone | 1 / 101 / 113 / 32 / 1: line 1 missed | 1 / 101 / 39 / 1 / 1: held |
| 90 %, a second one joins | as before 23 s after it joined | 8 s |
| 110 %, alone | 13 / 113 / 350 / 561 / 861, **47 a minute finished** | 11 / 111 / 152 / 144 / 136, 305 a minute |
| 110 %, a second one joins | as before only after 159 s, when nothing was sent any more: no cure | 39 s |

**Why version 9 collapses.** Once the line is longer than the ten seconds that a question lives, no question is answered in time and no Message is delivered, while the work of asking is done again and again. A stored Message waits in the line and is taken when its turn comes.

**Several that may match, two rivals**

| | Version 9's places | D with D 7 |
|---|---|---|
| each Message, 73 % | held | held |
| each Message, 90 % | 1 / 101 / 385 / 635 / 904, 39 a minute: all three lines missed | 1 / 101 / 157 / 89 / 1, 402 a minute: **line 1 missed**, lines 2 and 3 held |
| each tenth, 90 % | 1 / 101 / 206 / 355 / 565, 162 a minute: lines 1 and 3 missed | 1 / 101 / 40 / 1 / 1: held |
| each Message, 145 % | 0 a minute | 79 a minute, 138 wanted: missed |
| each tenth, 145 % | 0 a minute | 170 a minute: held |

**One silent instance**

- **Its step fails at once:** no effect on the others, one Worker, both ways.
- **Its step holds the Workflow thread for five seconds each time:** line 4 missed in every arrangement and by both ways. 95 % of the healthy Messages over the whole course: 300 on 1 48.9 and 21.6 s, 300 on 2 5.4 and 4.9 s, 600 on 2 13.1 s (places), 600 on 4 2.8 and 2.7 s. The harm is proportional to the block. Whether any admitted step can last that long is not measured.
- **Five earlier courses of this kind were void:** they made the key's Workflow silent in place of the instance. They ran again.

**The line of a silent key.** At first all three Messages were still open after 40 minutes. The stand-in found no Run under an empty Run ID, which the server takes for the current one, so the last look at the silent instance failed for ever. With that cured each had its refusal, 691 to 693 s into the course, 661 s after it was sent: held. Version 9's first Message was still open after 40 minutes, since a delivery that went out keeps its turn until the instance answers; the two behind it were refused at 745 s. **The prototype had a hole of its own behind it:** a last look that fails for good was tried for ever. It now ends after ten minutes with "may have been delivered" (`intake-words.test.ts`).

## With the prices that K measured: limits before the run

Until here each step cost the same 5.8 ms. Now each kind costs what the trial K measured on a real Worker, the middle of its two machines, after the correction that INTAKE-11 names: a step of an instance 3.8 ms, of a part 3.3, of a command, and of a key, which was not measured, 3, of a room 7.5, a question 3; a rebuild costs an instance 23 ms more, a part 36 and the others 9. By these an instance with its Message needs 80 ms in version 9's way and 76 in D's with D 7. The rest of the 140 ms that a whole ordinary instance was measured to need (U 3) lies on its eight own steps, 7.5 ms each. So one Worker is 70 % busy at 300 a minute.

The same cases and the same lines: 300 on one Worker, all stand; 300 on two, one hangs; 600 on two, all stand, and one hangs (140 % for the other); 600 on three, one hangs; one Worker at 90 and 110 %, alone; at 110 % with a second one from second 110 on; two rivals for each Message at 90 %, where the use is read anew from a course without trouble.

What I say before the run: nothing changes its side, except perhaps the rivals, since the steps that a stored question adds are now cheap beside the instance's own ones. **If version 9 finishes at least two thirds of the Worker's capacity at 110 and at 140 %, its collapse was an effect of the equal prices, and the reason to change to D with D 7 falls.** If D with D 7 finishes less than that there, it is no cure for it.

**Added before its courses ran: B3, the nearest rival of D.** It asks one question for ten seconds, then stores the question, and never leaves a Message with an instance before that one has accepted it; the looks go by D 7 as well. So it would avoid most of what a stored Message brings with it. The same is asked of it at 110 %, at 140 % (600 on two, one hangs), at 90 % and with two rivals for each Message at 90 %. It is the better choice if it finishes two thirds of the capacity at 110 and 140 % and misses no line that D with D 7 holds.

### Read afterwards

2 January 2027, in the stand-in with the prices of K. Open Messages at seconds 29 / 50 / 110 / 170 / 230.

| Case | Version 9's places | D with D 7 | B3, the stored question alone |
|---|---|---|---|
| 300 on 1, stop of 20 s | 1 / 101 / 1 / 1 / 1, slowest 34 s: held | the same: held | not run |
| 300 on 2, one hangs | held, slowest 61 s | held, 61 s | not run |
| 600 on 2, stop of 20 s | held, 38 s | held, 36 s | not run |
| 600 on 3, one hangs | held, 66 s | held, 61 s | not run |
| 300 on 1, one silent instance | held | held | not run |
| 90 %, one Worker alone | 1 / 101 / 115 / 77 / 37, 382 a minute: line 1 missed | 1 / 101 / 74 / 28 / 1, 361 a minute: held | 1 / 101 / 97 / 52 / 14, 365 a minute: held |
| 110 %, one Worker alone | 22 / 123 / 357 / 625 / 925, **16 a minute finished** | 20 / 120 / 176 / 205 / 232, 260 a minute | 22 / 123 / 244 / 281 / 336, 227 a minute |
| 110 %, a second one joins at 110 s | as before 128 s later | 47 s later | not run |
| 140 % (600 on 2, one hangs) | 1 / 106 / 426 / 1,021 / 1,621, **22 a minute** | 1 / 100 / 369 / 602 / 851, 318 a minute | 1 / 104 / 390 / 768 / 1,150, 212 a minute |
| two rivals for each Message, 73 % | held | held | not run |
| two rivals for each Message, 90 % | 1 / 101 / 387 / 636 / 888, **47 a minute**: all lines missed | 1 / 101 / 173 / 121 / 59: **line 1 missed**, 2 and 3 held | the same as D with D 7 |

- **The collapse was no effect of the equal prices.** One Worker can finish about 273 a minute in the 110 % case and about 415 in the 140 % case [C]. Version 9 finishes 6 and 5 % of that, D with D 7 95 and 77 %, B3 83 and 51 %. By the lines above, D with D 7 stays and **B3 is not the better choice:** above capacity it pays for a question that nobody hears and then for a stored one.
- **The dear steps of D in a jam are still dear.** At 140 % D with D 7 loses a fifth of the capacity, and 359 Messages were still open at the end.
- **The rivals' use had to be read twice.** The first reading ran on a busy Worker (200 ms, the ceiling of the clock) and the second with the prices scaled down but not the instances' own steps taken into the sum; 279 ms for each pair makes the 73 % course show 73 % in its own count. The five courses with the two wrong needs are kept in the results file, marked with the need they used, and count for nothing.
- **The one sender told "nobody waits" heard the truth.** Its Message was sent at 219.6 s. Its instance, held up by the same overload, reached its wait only at 233.5 s. So at the moment of sending nobody waited. The answer came at 284.4 s (traced in a throwaway copy of the course).

## What the model says for the courses on the server, asked before they are fixed

The server's courses (INTAKE-11, T) send small instances that do nothing but wait for one Message. By K such an instance costs the Workers about 90 ms: 37 for its start, 53 for its Message. So its own steps carry 1.25 ms each in place of 7.5, and one whole Worker is 45 % busy at 300 a minute. INTAKE-11 says which uses the server gets: the lowest of 50, 60, 70, 75, 80, 85 and 90 % at which a jam keeps itself going, and the step below it. It is asked of version 9's places; D with D 7 then gets the same uses, and both get 110 %.
