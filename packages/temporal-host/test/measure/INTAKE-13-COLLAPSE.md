# Why a Worker that is asked for too much ends almost nothing (trial C)

Written on 2 January 2027, before anything of it ran on a server. Trial T measured that one Worker at 110 % of its capacity ends 48 Messages a minute of 273 with the stored Message (`left`). This trial finds out which step of the work is lost, by a record of every step, and by courses that differ in one thing each.

## What is supposed

A part (`runIntakePart`) begins a new Run after 250 Events. The server refuses the step with which a Run ends when something came for it while the Worker had that step (`UnhandledCommand`), and the SDK's core then lets go of the Run. The next step therefore has the Run built again from up to 250 Events. Below capacity a step is with the Worker for some milliseconds and hardly anything comes meanwhile. Above it a Worker holds a hundred steps of each half at once, each goes through the line of the Workflow thread at least twice, and a Run that is built again once more for each step of its history. So a step is with the Worker for seconds, something has nearly always come, and the building takes longer than the ten seconds of the step. All instances and Messages of that name wait for the part.

## The stand-in

`HELD=1 PRICES=K RUN_EVENTS=250` has `intake-yardstick.test.ts` use `held-steps.ts`: 100 places a half, 30 s and 10 s for a step, 10 s in a Worker's own queue, the real gate of the rebuilds, attempts after the first that the core does not report, refused ends of Runs, and a processor that the threads share. None of these numbers is fitted. What is not known is which part of a step's time the main thread has (`MAIN`, 0 or a half here).

| The stored Message, one Worker | open at the return, after 60, 120, 180 s | ended a minute |
|---|---|---|
| 80 %, measured (T 2) / stand-in | 101, 100, 60, 3 / 101, 110, 8, 1 | 333 / 339 |
| 85 %, measured (T 4) / stand-in | 102, 165, 170, 142 / 101, 158, 57, 6 | 331 / 333 |
| 110 %, measured (T 6) / stand-in, main thread none / a half | 107, 274, 514, 768 / 110, 199, 372, 582 / 112, 309, 487, 717 | 48 / 134 / 90 |
| 110 %, no end of a Run is refused | 110, 185, 143, 293 | 261 |
| 110 %, no gate | 110, 197, 362, 551 | 147 |
| 110 %, 30 s for every step | 110, 195, 345, 538 | 144 |
| 110 %, 40, 20 and 10 places, rebuilds wait outside of them | 184, 274, 414; 173, 200, 349; 192, 198, 335 after 60, 120, 180 s | 199, 243, 258 |
| 110 %, main thread a half: no refused end; 20 places outside of rebuilds; 30 s for every step | 331, 390, 450; 353, 409, 472; 277, 404, 604 after 60, 120, 180 s | 232, 217, 128 |

## The courses

All have the stored Message, 110 %, a stop of 20 s as in T, and 240 s after it. Two courses of a job run on the same machine.

| Job | First course | Second course |
|---|---|---|
| C 1 | as T 6 | the parts do not begin anew within the course |
| C 2 | 20 places for each half | as T 6 |
| C 3 | as T 6 with 440 a minute, so about half a processor | the same, and the parts do not begin anew |

A course with a whole processor for the Worker needs about 890 instances a minute. Temporal, PostgreSQL and the senders used about 1.5 processors at 300 a minute, so they would need more than four. It needs a machine with eight processors or a second one for the Worker. C 3 is what four allow.

## What counts

- **Was the Worker full?** Its use in the 20 s before the stop is at least 93 % of its use in the first minute after it. Both are read from its processor time, not from hundredths of a processor. The share itself is no bar: in T a Worker with a hundred Messages waiting used only 87 to 97 % of its share. A course that misses this says nothing, as does one with the machine above 85 %.
- **It collapses** when it ends less than two thirds of what it could, and **it still finishes** otherwise, as in T.
- **The supposition holds** if in C 1 the first course collapses and the second finishes, and if in the first at least half of the parts had a step that the server refused because something came.
- **It is refuted** if the second course of C 1 ends less than 120 a minute, or if fewer than 5 of the 20 parts had such a step. Between 120 and two thirds it is a part of the reason only.
- **The share is not the reason** if C 3 goes as C 1 does. If the first course of C 3 finishes, the collapse comes from fixed times on a small share, and T said nothing about a whole processor.
- **Few places help** if the first course of C 2 finishes and the second collapses.

## The rivals, and what each would show

| Rival | It would show |
|---|---|
| Instances that wait for their rebuild fill the places | the longest line in the Worker of the instances is 50 or more; by the stand-in it stays below 5 |
| A step's time runs out although nothing is rebuilt | "too late" in the histories of parts or commands in the course without new Runs, and "rebuilt" near 0 |
| The cache is too small | "cache full" among the reasons for which Runs were dropped |
| Questions take the places | turns that are neither steps nor repetitions make up more than half of the turns |

Each minute is told in lines that begin with `READING C`: how the steps ended in the histories of all parts and of 150 commands and instances, the places in use (every 3 s), and for each kind of Workflow the steps, repetitions, rebuilds, time in the line and time with the Worker.

The small round has parts begin anew after 40 Events and asks only whether each of these sources says something.
