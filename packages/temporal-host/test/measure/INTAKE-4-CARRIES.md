# May a part end its Run while words are under way: limits before the run

2 January 2027, written before any code of this trial ran. The fourth run of the causes (53223749669) showed: a part on busy Workers stands still for up to twenty minutes as it is, and a new Run at 1,000 Events alone only comes to the same fault later. Here the part leaves the words that it has not said to its next Run (`scalable-intake-v5.md`, "Rule 3, second wording"). B asks once more whether one silent instance slows the others. Everything runs on one GitHub machine of four processors for each job, Temporal 1.31.2 with PostgreSQL. Each answer stands in one line that begins with `RESULT`; the other lines begin with `READING`.

No number is compared with an earlier run: the code of every arm has changed since (at most 500 words under way at once, a receiver without room is no longer taken for one that ended, a key Workflow changes its Run during a turn).

## Words

- **Word:** the Signal by which a part tells an instance that it has stored an entry. Until it comes, the instance answers nobody.
- **Lost Task:** a Workflow Task that ran out of its time. **Refused change:** Temporal refused the end of a Run because a Signal had come.
- **Standstill:** the longest time between two completed Workflow Tasks of the part around one change of Run. Something comes ten times a second, so a healthy part completes one well within a second.
- **Carried:** words that stand in the arguments of the next Run, read from the last Event of the one before.

## First jobs

**Only facts about the arrangement and the counting hold the long jobs back.** What is expected or looked for is printed beside what was expected and holds nothing back.

- **The counting,** as in the fourth run: a Worker that is held still makes a lost Task appear, refused changes appear in Event History and in the server's log, and the Events of each ended Run are counted as the server counts them. It also measures the rate for A: 5 entries a second, or 2.5 if the part alone fills 80 % of an eighth of a processor.
- **A in small:** arms b and e with Runs of 150 Events beside busy Workers, one minute each. In e each word waits 300 ms before it leaves, so that words must be under way when a Run ends. Facts: in e some Run carried words, in b none did; both changed their Runs, words were heard, the part says what it holds, instances beside it finished.
- **B in small:** 30 commands and both ways to ask. Facts: the silent instance is silent, others get their Messages, and the part was begun as one that carries its words.

## A. A part on busy Workers

**Arrangement.** Two Workers of an eighth of a processor. Plain instances that never ask a part fill them to about 85 %, at most 150 a minute. Meanwhile another part, the same in every arm, has the load of the one under test, so that the Workers are busy before it begins. Then that one stops, and the part under test begins: for 500 s, 5 entries a second come, each as its own Signal, and as often an earlier one is removed. So it holds about 100 entries and never divides. The crowd that the first arm of a job found also serves the second.

| Arm | New Run | Words that are not said as the Run must end |
|---|---|---|
| a | when Temporal suggests it, about 4,096 Events | the Run waits until all are stored |
| b | at 1,000 Events | as a |
| e | at 1,000 Events, counted from behind what was carried | the next Run says them |

**Four jobs:** a then e, e then a, b then e, e then b. So e runs four times, and both arms of a job share a machine.

**Judged on e, each of the four for itself:**

- **REFUTED** if a change of Run stood still for 10 s or lost a Task, if a Run passed 2,000 Events, if an entry never got its word, or if the part in the end holds another number of entries than it should. That number says nothing where a Signal was sent again by the client, since an entry may then come behind its removal.
- SAYS NOTHING with fewer than twenty changes and none of these.
- NOT REFUTED otherwise. "But never tried" if no Run carried a word.

**For all four together:** the wording is refuted as a cure if one of them is. It is shown as far as this trial goes only if none is, and if the arm beside it stood still for 10 s in at least one of the four jobs; else the fault did not come and nothing was cured.

What I expect: a or b stands still in two or more of the four jobs, and e in none.

## B. One silent instance slows the Messages of the others

**Arrangement** as in the fourth run: four Workers of an eighth, one Message by key for each instance, 60 instances a minute, 200 Messages before and 200 with the silent instance and 150 open commands; once without and once with the cure (one question at a time to an instance, and none to one that counts as silent). The part carries its words in both halves.

**What is new:** four jobs instead of two, two with each order. In the fourth run the cure ran second on a fast machine and first on one that was a third slower, so machine and order could not be told apart. There the jobs did not say the same, so that run has no verdict.

**Limit, unchanged:** the 95th percentile of the others' Messages stays under 5 s, and is not both more than 1.2 times and more than 500 ms above its value before. Nothing lost, no Message finds nobody.

- SAYS NOTHING with fewer than 180 Messages in a phase, if the silent instance answered a command, or if the part itself lost a Task in the phase, which is fault A.
- The cure is **REFUTED** if the limit is broken with it in two or more of the four jobs, and NOT REFUTED if in at most one and at least three jobs say something.
- Told beside it: the same job's half without the cure.

There is no part with 1,500 commands: the fourth run answered that (the waiting commands alone need more processor than the Workers have), and its cure is not built.

## What this cannot say

Nothing here divides, no signpost passes anything on, and no instance has many variables. So none of what the cold reading found in the division, in signposts and in the sizes can come up, neither for nor against the wording; the rule on dividing by size is not built. An entry has only one way to its part here, so none can come behind its removal. The entries of A come from a client, not from Workflows. Not tried: that the Worker ends while words are carried, and a part that stood still so long that thousands of words wait. Nothing about growth with more Workers.
