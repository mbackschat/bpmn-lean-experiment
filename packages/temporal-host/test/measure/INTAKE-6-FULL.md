# A full Worker, a stop, a dead Worker, silent instances and one busy name: limits before the run

2 January 2027, written before any of this ran on a server. One GitHub machine of four processors for each job, Temporal 1.31.2 with PostgreSQL 18.4 and 128 history shards, Node 26.14.0 as the base of this branch names it, so that the numbers can be compared with the trials before. Answers stand in lines that begin with `RESULT`, all others begin with `READING`. A part without a whole result says NOT MEASURED. No limit is changed after the run.

## What is known

- **Measured (run 53248305136):** a question to an instance that waits for its rebuild hangs for all of its 5 s. An instance counts as unserved 89 s after its Worker was killed or stopped in order, and after 150 s where the Worker is cut off without an end. One that hangs counts as silent after 30 s. V1 rests on these facts, so they are not asked again here.
- **Measured before:** with whole processors nothing was refuted, but those Workers were at 11 to 14 %. Whether a full one keeps the limits nobody has seen.
- **Shown over the stand-in only:** places of their own for the rooms, for the looks and for the commands' questions; the room that sends one command ahead; the counted time that goes back to nothing.

## Small rounds

One for each of F, V1, V2, R, N and C. A long job runs only if the round it needs is whole. They hold back for faults of the arrangement, never for a slow number. The one of V1 also runs the trial's rules and the tests of the prototype.

## F. A busy part and ordinary Messages on a full Worker, four jobs

**Arrangement:** two Workers with a whole processor each, one for the instances and one for parts, keys, commands and rooms. 120 instances a minute with one Message each, and one part with ten entries a second and as many removals; every sender is a Workflow. 180 s without ballast, then the Worker of the parts is filled to 85 % by pieces of 40 ms of work in the thread of its Workflows, 600 s, then 180 s without ballast. How it is filled was changed after the first start, see the end.

**Proof first:** two readings in a row at 80 to 90 %, the measured time itself at 80 to 92 %, one processor allowed, the machine at 75 % at most. Otherwise the job SAYS NOTHING, also with fewer than 20 changes of Run or 90 % of the entries or Messages that should have come.

| Refuted if | Limit | I expect |
|---|---|---|
| nothing was completed in the part for | over 5 s | 1 to 2 s |
| a Task was lost | any | none |
| 95 % of the words took | over 2 s | 0.5 to 0.9 s |
| one word took | over 5 s | 1.5 to 3 s |
| a Run had | over 700 Events | about 300 |
| an entry got no word, or the part holds another number | any | none |
| 95 % of the Messages took | over 5 s | 1 to 2 s |
| an instance was lost, or a Message found nobody | any | none |
| finished a minute | under 90 % of 120 | 119 to 120 |

**Each of the four counts for itself; one refuted is refuted.** I expect NOT REFUTED with some 80 %, and a machine at 62 to 70 %. "But never tried" if Temporal refused no end of a Run.

## V1. Stops, four jobs

The instances' Worker, or everything (Workers, Temporal, PostgreSQL), each once by a kill and once by an orderly stop. 60 waiting instances with one Message each: a third just before the end, a third after an eighth of the stop, the rest near its end, and a second Message with the same key behind five of them.

**The times are shortened, and why they still decide:** the ten minutes of rule 11 are 150 s here and the thirty are 300 s. The instances' Worker stands for 480 s, everything for 300 s. So a clock that ran on would have refused everybody long before the return, and both stops are longer than the gap of three minutes behind which nothing counts. What this does not show is a fault that needs a long time itself, as a Timer of an hour.

**The control:** one instance whose own Worker lives, takes each Task and never answers. Its Message must be refused by its name after 150 to 290 counted seconds (I expect 180 to 250), otherwise the clock did not run and the job SAYS NOTHING.

**REFUTED if** a Message is refused, lost or still open 240 s after the return; if one finds nobody although its instance waits; if a second Message with the same key does anything; or if an instance does not go on. I expect all 60 delivered, the last one within 60 s of the return, with 90 %.

## V2. A Worker dies that holds 300 parts, two jobs

300 parts with 20 entries each on one Worker, a second Worker that may take over, two Messages and one entry a second meanwhile. SAYS NOTHING if it held fewer than 250 parts or under 100 Messages were sent. **REFUTED if** a part gives no answer 150 s after the death, a Message is refused or has no answer, a Worker that lives loses a Task, or an entry is missing. Tasks that the dead Worker held are counted and told, and do not refute. I expect the last part after 60 to 130 s.

## R. Silent instances beside healthy ones, six jobs

Two Workers of a quarter of a processor, 60 healthy instances a minute for 210 s, then 150 Messages a minute by a variable to the silent ones for ten minutes, and the healthy ones measured for another 210 s. Two jobs are the control without a silent one, two have one, two have ten.

**What is silent here:** an instance whose step throws, on the instances' own real Worker. Core reports only the first attempt of a Task and lets each later one run out (`should_report`, `attempt <= 1`), so a question is refused in the first attempt, may hang for up to 30 s in the second, and is refused at once from the third on.

**The control first:** if its second 95th percentile is more than 1.2 times and 500 ms above the first, the measure moves by itself and the limit on growth says nothing in any job. **REFUTED if**

- 95 % of the healthy Messages take over 5 s, or more than 1.2 times and 500 ms longer than before;
- the healthy ones finish under 90 % as many a minute, one is lost, or a Message finds nobody;
- the rooms and commands leave more than 10 questions to one silent instance without an answer in any 200 s, counted from the second minute on, when the pauses have grown to 30 s;
- a refusal does not name a silent instance, or a command is open for more than 12 minutes.

SAYS NOTHING with fewer than 180 Messages in a phase, if a silent instance answered, above 90 % of the machine, or if the part lost a Task. I expect NOT REFUTED with 85 %, 95 % of the Messages at about 0.33 s in the control and under 0.5 s with the silent ones, and 6 to 8 questions in 200 s. One question of a room is up to a dozen short requests to the server where it refuses at once; they are not counted and hold no place while they wait.

## N. One name at 600 instances a minute, two jobs

One part that does not divide gets ten entries, ten removals and ten looks a second from Workflows, 300 s, on a Worker with a whole processor. Limits as for the part in F, and besides 95 % of the looks within 1 s and none without an answer in 5 s. SAYS NOTHING above 75 % of the machine or with under 90 % of the entries or looks. I expect a change of Run every 1.5 to 2.5 s, 95 % of the words within 0.9 s, NOT REFUTED with 70 %. **If it is refuted, parts must divide by their rate,** and that code stays; if not, it may go.

**Read without a limit:** the same at 1,200 a minute for 180 s. I expect the one second that Temporal wants between two Runs to show there.

## C. 150 instances that hang beside healthy Messages, two jobs

Two Workers with a whole processor each and 60 healthy instances a minute. First nobody hangs, then 150 instances hang in each question for its 5 s, each with a Message of its own, then **all 48 places are full:** 150 parts that hang as well and four new hanging instances a second. Each phase takes 190 s. What hangs is a Workflow whose queue no Worker serves, since a question to it waits as long as one to an instance that waits for its rebuild. Its room therefore says "unserved" and never refuses, which the trial counts as well.

Limits as for the healthy ones in R, for each of the two later phases against the first. I expect NOT REFUTED with 85 % for the 150, and with 70 % where all places are full.

**Read without a limit, as asked:** processors of the Worker and the longest Workflow Task of the parts with all 48 questions under way. I expect at most 15 % of a processor more, since a question that hangs costs nothing while it waits, and no Task above 300 ms.

## What this cannot say

One machine, no growth with more Workers, no day of running, and models with few Events. Messages to a silent instance with a key, a Worker that is cut off without an end (150 s, shown over the stand-in), and the thirty minutes of an instance that waits for its rebuild do not come up. Each stop happens once.

## F after its first start (run 53251191758): another filling, the same limits

F was NOT MEASURED. Its small round filled the Worker to 71 % and not further. **No limit is changed:** 80 to 90 % twice in a row before, 80 to 92 % in the measured time, one processor, and all that the table of F says.

**What the readings say of the cause.** 15 pieces brought 36 %, the next 25 only 18 %, and the last five readings stood at 71 to 72 %. So 40 was the most it might add and it was reached, but more of them would have brought hardly anything. The time to settle was not too short, since three readings with 40 pieces were the same. The processor was not held back either: one second of sixty, and the machine was at 60 %.

**Why more pieces did not help [calculated, not seen].** Each piece waited for a Timer of its own, worked, and set the next Timer. Temporal may fire a Timer up to one second late (`history.timerProcessorMaxTimeShift`, 1.31.2), so a round took far longer than the second that was planned. And each waited behind all others, so the fuller the Worker was, the more seldom they came. Half of the words of the part took 635 ms, seven times as long as before. What exactly left 29 % of the processor idle these readings do not say, and the new ones will.

**The new filling.** This program sends a Signal for each piece, evenly spaced, to twelve Workflows in turn. The rate follows from the measured use: every 15 s the program reads what the pieces gained and sets the next rate from that, until two readings in a row without a change between them lie in the window. Nothing waits for a Timer, and a piece that comes while one waits at the same Workflow is dropped, so at most half a second of ballast ever waits.

**While it is measured** the filling goes on following the use, by a tenth of the proven rate at a time and by a quarter at most. Within 82 to 88 % it stays as it is. If a reading goes above, the next 15 s get fewer pieces. The job is still judged by the mean of its 600 s, so an overshoot that lasts says SAYS NOTHING, as before. The limit of a quarter is there so that the filling can not hide a part that fills the Worker by itself: then the Worker goes above 92 % and the job says so. All readings and the least and the most rate stand in the result.

**If the Worker again gets no fuller,** each reading names the three threads that used most, and the result says how long the Task of a piece took. If the first thread is near 100 % while the Worker is under 80 %, then a Worker of ours is full below 80 % of its processor, since its Workflows have one thread, and the window itself has to be judged anew, by the coordinator and not by this program.

I expect 15 to 20 pieces a second, two readings in the window within four to six, and the small round whole with 80 %.
