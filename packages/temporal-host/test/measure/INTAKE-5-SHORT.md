# Do short Runs end the pauses of a part, and does rule 32 keep silent instances from slowing the others? Limits before the run

2 January 2027, written before any of this ran on a server. The trial before (53229164200) refuted the carried words by its own limits: they ended the endless standstill, but each time Temporal refused the end of a Run, the part stood still for 5 to 9 s, and once a Task was lost. Everything runs on one GitHub machine of four processors for each job, Temporal 1.31.2 with PostgreSQL. Answers stand in lines that begin with `RESULT`, all others begin with `READING`.

## What is known, and what is only calculated

- **Read in the SDK 1.27.0 and the server 1.31.2:** a refused end has the Worker throw the Workflow out of its memory (`handle_wft_reporting_errs`), and the next Task brings the whole history and is worked through from the first Event. The same follows a lost Task.
- **Measured:** the pause behind one refusal is 0.43 s and 6.0 ms for each Event (24 pauses at 167 to 1,017 Events, Workers of an eighth of a processor, 56 to 80 % busy). So the limit of 10 s is passed at about 1,600 Events.
- **Calculated from it:** 250 Events cost about 2 s there. With a whole processor for each Worker 1,000 Events cost under 1 s.

## First jobs

Only facts about the arrangement hold the long jobs back.

- **The words of the server:** Signals from a Workflow to one that is open, one that never was, one that ended by itself, one that an operator ended, and one whose Run has taken its 10,000 Signals. REFUTED if the protocol takes one for another: open is "stored", the next three are "gone", the full one is "later". Read without a limit: what becomes of a Signal above 2 MiB; which of its two start times the SDK means for the chain; and what reading a Run again takes by its length, with an eighth of a processor and with a whole one.
- **Small rounds** of A (arms e and f with Runs of 150 Events) and of S (two silent instances, 300 commands a minute, 45 s).

## A. A part on busy Workers

**Arrangement as before:** two Workers of an eighth of a processor, filled by plain instances, at most 150 a minute; 5 entries a second and as many removals, about 100 held; here 420 s for each arm. Then the plain instances stop, and the Worker that has the part is killed.

| Arm | A Run ends | Before it ends |
|---|---|---|
| e | at 1,000 Events | nothing |
| f | at 250 Events, and one more for each 1,200 bytes that it began with | it lets what it sent be stored, one second at most |

**Four jobs,** two with each order. **Judged on f, each of the four for itself. REFUTED if**

- nothing was completed for more than 5 s at any time, or a Task was lost at a change;
- 95 % of the words took more than 2 s, or one more than 5 s;
- an entry got no word, or the part holds another number than it should (this says nothing where a client sent a Signal twice);
- a Run had more than 700 Events.

SAYS NOTHING with fewer than twenty changes. "But never tried" if no change was refused. **The third part of rule 3 is refuted if one of the four is.**

**Read without a limit:** how often an end is refused in e and in f and by which kind of Event (what the waiting for the words is worth); all pauses behind refusals together (I expect about the same in both: four times as many changes, each a third as long); how long nothing is completed after the kill (I expect 10 s and the reading of the Run in both).

**A fifth job with a whole processor for each Worker,** 10 entries a second, 240 s, e then f. My calculation is REFUTED, not the rule, if a pause behind a refused end in e takes more than 2 s.

## S. Messages to silent instances beside healthy ones

**Arrangement:** two Workers of a quarter of a processor, 60 instances a minute with one Message by key each, 210 s before. Then 150 Messages a minute go to the silent instances for ten minutes, by a variable, and the healthy ones are measured for another 210 s while this goes on. Then the silent ones are ended.

| Jobs | What |
|---|---|
| 2 | **control:** the same times, nobody silent and no such Messages |
| 2 | one silent instance, with rule 32 |
| 1 | one silent instance, without it |
| 1 | ten silent instances, 15 Messages a minute each, with rule 32 |

**The control first.** If in one of its two jobs the second 95th percentile is both more than 1.2 times and more than 500 ms above the first, the measure moves by itself: then the limit on growth says nothing in any job, and only the one of 5 s stands. The control is why this trial can say whether the silent instance is the cause at all; the one before could not.

**Judged on each job with the rule. REFUTED if**

- 95 % of the healthy ones' Messages take more than 5 s; or more than 1.2 times and 500 ms above the time before, where the control stands;
- the healthy ones finish less than 90 % as many a minute, one is lost, or a Message finds nobody;
- in one Worker more than 7 commands a second come back over any ten seconds (12 with ten silent ones), the last look at ten minutes not counted;
- a refusal does not name a silent instance, or a command stays open for more than 11 minutes.

SAYS NOTHING with fewer than 180 Messages in a phase, if a silent instance answered, if the machine was over 90 % full, or if the part lost a Task.

**Read without a limit:** open commands each minute (I expect 1,500 after ten minutes); how soon all are decided once the silent ones are ended; how busy the Workers are.

## What this cannot say

Nothing divides here. A part that holds 300 KB, whose Runs are twice as long, does not come up. The Worker is killed once in each arm, which is no statistics. Nothing about growth with more Workers, and nothing about a silent instance that comes back to life in the middle of a question.
