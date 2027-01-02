# How does a real server show that nobody serves an instance, and how long does a question hang? Limits before the run

2 January 2027, written before any of this ran on a server. Two small jobs ahead of the trial intake-full-1, on one GitHub machine each, Temporal 1.31.2 with PostgreSQL 18.4. Answers stand in lines that begin with `RESULT`, all others begin with `READING`. No limit here refutes the design; each says which of two forms of a rule the prototype takes.

## Job 1. Who serves an instance (rule 32, `whySilent`)

**Read in the server 1.31.2:** it notes in memory when a Worker's poll begins and when it ends, a poll lasts about 60 s, an orderly end of a Worker takes its name away at once, and after a restart of the server the list is empty. The prototype takes an instance for unserved if no poll is younger than 90 s.

**Arrangement:** two Workers of a whole processor, one for the instances and one for the parts. Every two seconds the prototype's own function is asked: 150 s beside a Worker that lives, for an instance that nobody ever served, and for one whose Worker takes its Tasks and never answers; then after the Worker was killed, stopped in order, and paused, each for an instance with nothing due and for one with a Task due.

| Fact | Must be | I expect |
|---|---|---|
| a served instance taken for unserved, in 150 s | never | never; the newest poll is at most 65 s old |
| one that nobody ever served, not recognised | never | never |
| a hanging one taken for unserved | never | never |
| seconds until a hanging one counts as silent | at most 45 | 30 to 33 |
| seconds until unserved after a kill | at most 100 | 60 to 92 |
| seconds until unserved after an orderly end | at most 100 | at once, or up to 92 if the name is not taken away |
| one with a Task due taken for silent after either | never | never |
| seconds until served again | at most 30 | under 5 |

**Read without a limit:** the paused Worker, which stands for one that is cut off: up to 155 s.

**If a fact is wrong,** V1 waits, and the sign becomes another one: a small Workflow that each Worker's queue must run. That costs one Workflow a minute and is surer, which is why it is the way out and not the first choice.

## Job 2. How long a question hangs (rules 7 and 32)

**Read in the server 1.31.2, never seen at work:** a question to a Run with a Task due waits for the end of that Task, or until the one who asks gives up. From the third attempt of a failing or lost Task on it is refused at once. Only one question at a time waits at a Run; a second one is refused at once. A question to a Run with nothing due goes to a Worker like a Task and waits for it.

**Arrangement:** one Worker, 300 waiting instances. It is killed and started again with a tenth of a processor, and 150 instances are asked at the same time as their rooms would ask: 5 s for each question, then pauses of 1, 2, 4, 8, 16 and 30 s, for one minute; once with nothing due and once with a Signal due for each. Beside that one instance whose Worker takes each Task and never answers, one whose step fails at once, both over three minutes with the attempt beside each question; one that nobody ever served; a second question beside one that hangs; and one whose Worker is gone.

**The word, for each case by itself,** on the questions that got no answer: HANGS ALL ITS TIME if at least 80 % took nine tenths of their 5 s, IS REFUSED AT ONCE if at most 20 % did, otherwise HANGS IN PART. SAYS NOTHING with fewer than 50 such questions (5 in the cases of a single instance). The small round is not whole if one instance that lies in the Worker's memory does not answer.

| Case | I expect |
|---|---|
| waits for its rebuild, a Task due | HANGS ALL ITS TIME |
| the same, nothing due | HANGS ALL ITS TIME |
| its step hangs, first and second attempt | 5 s each |
| from the third attempt on, after about a minute | IS REFUSED AT ONCE |
| its step fails at once | refused at once from about the second question on |
| nobody ever served it | 5 s each |
| its Worker is gone, nothing due | 5 s each, no matter how long ago |

**What follows.** If the first two hang, 150 rooms keep 16 places full and the finding of the cold reading is real: the rooms get places of their own, whose number this job prices. If they are refused at once, the finding does not hold for a rebuild, and the places of their own cost nothing either; they are built in both cases. If the third attempt is refused at once, an instance that is broken for good holds a place for about a minute and no longer.

## What this cannot say

One Worker, one machine, models with few Events: how long a rebuild takes at a customer is not measured here, only whether the question waits for it.

## After the first start (run 53247272511)

Nothing was measured: the reader refused the trial's own model, whose Process and Event were both called `Waits`. No limit changed. Since then a test without a server compiles every model that these programs deploy, and a part without a whole result says NOT MEASURED. Both jobs run on Node 26.14.0, the version that `.node-version`, `package.json` and the `Dockerfile` of this branch name; the repository has moved to 26.15.1 since. It stays so that the numbers can be compared with the trials before, which ran on the same base.
