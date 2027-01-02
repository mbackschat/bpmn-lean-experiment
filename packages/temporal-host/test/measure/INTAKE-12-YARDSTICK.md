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
