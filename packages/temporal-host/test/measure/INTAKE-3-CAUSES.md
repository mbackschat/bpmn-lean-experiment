# The intake's two faults and today's ingress: limits before the run

2 January 2027, written before any code of this trial ran. The second trial left two faults (A, B); a third question (C) concerns today's engine. Everything runs on one GitHub machine of four processors for each job, Temporal 1.31.2 with PostgreSQL. Each answer stands in one line that begins with `RESULT`; the other lines begin with `READING`.

## Words

- **Lost Task:** a Workflow Task that ran out of its time. **Refused change:** Temporal refused a completion with the cause UNHANDLED_COMMAND. Both are read from Event History. Temporal writes no Events for the attempts between the first and the last of a row, so how many were hidden follows from the attempt number of the one that succeeded, and the server's own log (level info) names the refused ones among them.
- **Standstill:** the longest time between two completed Workflow Tasks of the part around one change of Run. Something comes ten times a second, so a healthy part completes one well within a second.

## First job

It proves the counting and judges nothing else. Every long job of A and B waits for it. It is whole only if: a Worker that is held still makes a lost Task appear in Event History and in the time between Tasks; changes of Run under many Signals make a refused completion appear in Event History and the server's log names the same Workflow; a Task time of 30 s is still 30 s in the Run after a change; the server counts the Events of every ended Run as this trial does; entries get their word; questions to a silent instance are shared, and commands that meet it pause without asking. It also measures which share of an eighth the part needs at 5 entries a second. At 80 % or more the jobs of A run at 2.5 a second instead, and say so.

Beside it three jobs try the arrangement of A, B and C once in a small round: short Runs or one long one, 30 commands, an ingress of some 300 Events, one restart for each Task time. Their numbers are no result, and each of A, B and C begins only if its own small round came through. They were added after a first run in which every job stopped at once, since nobody had registered the Namespace; no limit below was changed.

**Corrected after the second run (2 January 2027, 53217410626).** The first job had also expected that no Run passes 600 Events where the line is 150. That number had no reason behind it, and one Run had 668. The count is the number of the last Event, which the server itself gives. The Run grew because a part ends its Run only in a Task that owes no word and during which nothing comes: each Signal that comes during that Task makes Temporal refuse the end, and each entry that it finds then first needs its word. Temporal keeps new Signals away during the one Task after a refusal (`signal_workflow_util.go`, Server 1.31.2), but the part spends that Task on words. So nothing but chance limits the growth, and the first job now tells it for each change instead of judging it. The limit of 2,000 Events for the cure of A stays as it was written before any run.

**Corrected before the fourth run (2 January 2027).** No limit of A, B or C changes; what is corrected is how this trial reads and what holds it back.

- **A standstill that still lasted as the history was read was left out.** The time between Tasks was told only once the next one was completed, so the longest standstill of all read as none. In the third run (53219618845) the Worker that held the part was held still, two of its Tasks were lost, and the first job read a longest time of 1.1 s. Such a standstill now counts with its time so far, with the attempts that the server knows of, and a change of Run that still stands is one of the changes.
- **The Worker to hold still is looked for first, and it is held until Event History shows a Task that was lost there.** If another Worker had the part by then, it is looked for anew. The first job then shows the lost Task twice: while the standstill lasts and after it.
- **Only facts about the arrangement and the counting hold the long jobs back:** the servers and Workers run, every kind of action is answered, the silent instance is silent, the new cure is switched on, the Task time is the one set, and the counting agrees with the server's own. What was merely expected, and what is being looked for, is printed beside what was expected and holds nothing back: how many changes, how many Events a Run has at its end, entries without a word, times, refused questions.
- **C:** the senders kept no reason for an attempt that failed; now it is told. Each of their starts left an instance that waits for ever, and each of their Messages asked all of those by a variable. Now each Message goes to an instance that waits for it, by its key, and a hundred of those (forty in the small round) are there before. So the times to the first answer are not those of the third run.

## A. One part stands still for about a minute

**Arrangement.** One part, two Workers of an eighth of a processor. 5 entries a second come, each as its own Signal, and as often an earlier entry is removed by a Signal of its own, as an instance does. So the part holds about 100 entries and never divides. That is twice the rate at which the fault was seen, and the Signals come from a client, not from Workflows. Each arm runs until ten changes of Run (the short Runs: forty), or 17 minutes. The times from an entry to its word are told without those sent after the Worker was ended, and once more with them.

| Arm | New Run | Task time |
|---|---|---|
| a | when Temporal suggests it, about 4,096 Events | 10 s |
| b, the cure | at 1,000 Events | 10 s |
| c | at 1,000 Events | 30 s |
| d | as a | 30 s |

The fault was seen on Workers that were 56 to 96 % full, and here the part alone leaves much free. So arms a and b run a second time with plain instances beside them that never ask a part and fill the Workers to about 85 %.

At the end of each of the four arms without busy Workers the Worker that holds the part is ended when the Run is nearly as long as it gets, and the other one rebuilds it. That shows what a rebuild alone costs.

**Hypothesis:** a refused change loses the part's place in the Worker's memory, the rebuild of the whole Run takes longer than the Task may, and so on several times. Judged on arm a, free and busy each for itself:

- SAYS NOTHING with fewer than six changes, or with fewer than three refused changes and no standstill of 10 s.
- **REFUTED** if three or more changes were refused and no refused one stood still for 10 s: then a refused change is harmless at this load. Or if half or more of the standstills of 10 s and longer came without a refused completion, or without a lost Task: then something else causes them.
- NOT REFUTED otherwise.

**Cure:** a new Run at 1,000 Events, the count of rule 19 carried along. Judged on arm b, free and busy each for itself:

- SAYS NOTHING with fewer than twenty changes.
- **REFUTED** if any change of Run stood still for 10 s or lost a Task, if a Run passed 2,000 Events, or if an entry never got its word.
- NOT REFUTED otherwise. Where no change was refused in b it says "but never tried", and where arm a of the same load showed no standstill it says nothing about a cure: there was nothing to cure. That comparison is made by the reader.

Arm c decides only whether 30 s add anything to b, arm d only whether 30 s alone would do. Each is told with the same numbers.

## B. One silent instance slows the Messages of the others

**Arrangement.** As in the second trial: four Workers of an eighth, one Message by key for each instance, 60 instances a minute (half of the highest rate of that trial, now fixed), 200 Messages before and 200 with the silent instance and 150 open commands. Each job measures the cure of the second trial alone and then with the new one, and the second job in the other order. A third job has 1,500 open commands and the new cure; they come at ten a second, and the measuring begins 20 s after the last.

**The new cure:** a Worker asks an instance one question at a time for all commands that wait to ask it; an instance that answered nothing for 5 s counts as silent in that Worker, so commands that meet it pause at once, and one question tries it again after 1 s, then twice as long up to 30 s.

**Limit, as in the second trial:** the 95th percentile of the others' Messages stays under 5 s, and is not both more than 1.2 times and more than 500 ms above its value before. Nothing lost, no Message finds nobody.

- SAYS NOTHING with fewer than 180 Messages in a phase, if the silent instance answered a command, or if the part itself lost a Task in the phase, which is fault A.
- Cure **REFUTED** if the limit is broken with it. Since ten Messages decide a 95th percentile, both jobs must say the same.
- Hypothesis **REFUTED** if the refused questions fall to a tenth or less and the limit is broken all the same: then the new searches are the cause, or something else.
- With 1,500 I expect the limit to be broken: each waiting command still wakes by itself, some 65 times a second together. If so, the cure holds for 150 and not for 1,500, and commands must wait differently.

## C. Today's ingress after the restart of its Worker

**Arrangement.** The code of tracks-c at 5fc715bf9f8f8086d11feee071260c4e34988111, nothing of the intake in it. One population, one Worker. Messages that reach an instance, Messages by a key that nobody has and starts fill the ingress's Run to 3,400 Events or more, with a Worker that is not held back. Then the Worker is stopped as an update does it and started again with an eighth of a processor. Meanwhile one Message and one start come every three seconds. Twice in each arm: the ingress as it is, with a Task time of 10 s, and one created with 30 s; the second job has the arms in the other order. So there are four restarts of each kind.

Read for each restart: from the stop to the Worker's readiness; from its readiness to the ingress's first completed Task, to the first answered Message and to the first answered start; lost Tasks; the Events to be rebuilt.

- SAYS NOTHING if a Run held fewer than 3,000 Events at the stop, or if the Task time was not the one wanted.
- The premise "today's ingress loses Tasks after a restart" is **REFUTED** if none of the four restarts with 10 s lost one. It is shown if two or more did; a restart after which no Task was completed for three minutes counts among them.
- 30 s is a cure if none of its four restarts lost a Task and the longest time from readiness to the first answered Message is shorter than with 10 s.

## What this cannot say

Whether the part stands still at the rate and the crowd of a real installation. How long a rebuild takes on other processors. Anything about growth with more Workers. Whether a part whose Worker dies should wait 30 s. What today's ingress does beside thousands of instances that are rebuilt at the same moment. Anything about more than one silent instance. An entry that comes from a Workflow is sent again by the server and not by a client, which may change how often a change of Run is refused.
