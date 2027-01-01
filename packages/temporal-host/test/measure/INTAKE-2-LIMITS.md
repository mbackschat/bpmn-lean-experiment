# Probe of the scalable intake, second trial: reading, cures and limits

Written on 1 January 2027, after the first trial (run 53182626165) and before anything of the second ran. **[M]** measured in that run, **[R]** read in code, **[C]** calculated, **[G]** guessed. "Rule" is a rule of version 5 of the design. This branch is never merged.

## 1. What the first trial says

Price: processor seconds of all Workers for one finished instance, divided by the same for the comparison beside it in the same job. Crowd: instances under way for each Worker.

| Job, Messages | Crowd with 1, 2, 4 Workers | Price 1, 2, 4 | Refused looks for one instance | Growth 1 to 2, 2 to 4 |
|---|---|---|---|---|
| key down | 20, 40, 70 | 2.8, 3.3, 4.6 | 1, 6, 24 | 0.83, 0.70 |
| key up | 20, 40, 40 | 2.9, 3.2, 3.4 | 2, 5, 19 | 0.85, 0.97 |
| message down | 20, 20, 40 | 3.9, 5.0, 6.0 | 4, 12, 46 | 0.76, 0.83 |
| message up | 40, 30, 40 | 4.4, 4.1, 4.2 | 5, 5, 13 | 1.07 (comparison 1.66, not valid), 0.94 |
| counter-proof | 20, 70, 80 | 2.9, 3.7, 4.7 | 2, 0.2, 0.2 | 0.58, 0.53 |

- **The measure loaded the Workers unequally.** It raised the crowd until the least busy Worker was at 95 %. All four doublings whose crowd for each Worker grew by three quarters or more came out at 0.70 to 0.85; of the four others three came out at 0.94 to 1.07 and one (message down, 1 to 2) at 0.76. Whether the crowd is the cause or follows from slowness cannot be told from this run.
- **Refused looks are not what costs the processor.** The counter-proof had the same price, 4.7, with 0.2 refused looks for one instance instead of 24. At one call's price of at most 1 ms (12 ms for a whole Message in `ceilings`, which makes over 12 calls) 5,512 refusals are at most 5.5 s of the 27 s that four Workers spent too much [C].
- **They cost time instead.** The client library repeats a refused call itself, after 1, 2, 4, 8 and then 10 s, ten tries in all, which is 65 s (`retry.rs` of the SDK 1.27.0 [R]). Measured were 66 s at the 95th percentile (key up, four Workers), though each command looked only once. The Activity's limit is one minute, so Temporal starts a second search while the first goes on [R].
- **My people are part of the load.** Somebody who waits for the task "Ship" asks the instance every two seconds, as long as it waits for its Message. With 280 instances that is up to 140 Queries a second [C], in the counter-proof as well. Nobody counted them.
- **One name = one part = one look at a time.** The server keeps one waiting Query for a Workflow with a Task under way. The part answered about two looks a second in a full Worker of an eighth, and over 70 a second with a whole processor (`ceilings` [M]). So not its processor time is the passage, but its turn in a Worker that has everything else to do. This is real, and it is the same mechanism as the refusals, not a second one. That all four Workers were full does not refute it, since the crowd was raised until they were.

## 2. The cures in words

**For the repeats (a).** An addition to rule 7, three sentences:

1. *A Worker asks a part one question at a time. Looks that begin meanwhile go together in the next one, which is sent only after each of them began.*
2. *A refused look waits 50 to 100 ms, each time twice as long, at most 1 s, and the library does not repeat it.*
3. *A Worker searches for at most 16 commands at once, in a queue of its own, and none for longer than 5 s: then the command's Workflow waits, 1 s and each time twice as long up to 30 s, and looks anew.*

- The queue of its own is needed: with the places shared, 16 searches that hear "ask again" (rule 15) could hold up the Activity that opens the part's children and so lets the entries be stored. The 5 s are needed: 16 silent instances would otherwise take all places of a Worker.
- Sentence 2 needs a connection of the ordinary client beside the Worker's own, whose repeats no setting switches off in SDK 1.27.0 [R]. No new dependency.
- Promise of rule 18 and 20 (an entry is seen by every look that begins after it was acknowledged): kept, since the shared question is sent after every look in it began, and a Query is answered behind everything stored before it.
- Model: no rule changes its meaning. Two commands that share a question are two looks with nothing in between, an order that the searches already contain (argued, not run). The new round after 5 s is rule 8's "looks again". Nothing to repeat. One case is new and cheap: a search given up between its look and its questions, then begun anew (argued to be the same as a command that is slow).
- Hub check: the argument and answer of the look become lists, a type that only the part and the search read; no hook, no kernel type, nothing new at a commit. No hub.

**For the one name (b).** Cure (a) should be enough: whatever the number of commands, a part then answers at most one question of each Worker at a time. **I recommend to build nothing more unless the trial below still shows a difference between one name and 64.** If it does, the smallest further cure is:

*A part that answers more than a number of looks by variable a second opens copies. It passes each new entry on to all copies and acknowledges it only when all have stored it. A look asks any one copy, or the part itself.*

- Dividing (rule 19) does not help a look by variable, which asks every half. For looks with a key rule 19 already is the cure, above ten a second.
- Promise kept: what was acknowledged stands in every copy. A removal that reached only one copy leaves a stale entry, which costs a question and no wrong answer (model 3, suspect 5).
- It touches rules 18, 19 and 20. To repeat in the model: `split_value` (also with `direct=1 leafAck=1`), `hand_over_split`, `move_key_any`, `move_wait`, `next_after_task`, `again_waits`, `lost_part`, `one_part`; new: an end from outside of one copy, and a copy opened while entries are under way.
- Hub check: the copies stand in the part's own state alone; instances hear the same acknowledgement as today. No hub.

## 3. What runs

All with Messages by key unless said, PostgreSQL behind Temporal, one machine of four processors for each job, at most 45 minutes. "Name" means a model of its own with that Message name.

| Part | Jobs | Question |
|---|---|---|
| separate | 2, orders mirrored | Crowd fixed at 40 for each of 4 Workers of an eighth: 1 or 64 names, without or with cure (a), each twice; and once more with 1 name without cure and people who look as in the first trial. In the others they look after 0.3, 0.6, 1.2 s and so on up to 10 s |
| service | 2 with cure and 1 name (orders 1, 2, 4 and 4, 2, 1), 1 with cure and 64 names, 1 without cure | Highest rate held, section 4 |
| service, quarters | 1 | 1 and 2 Workers of a quarter |
| service, counter-proof | 1, RED IS WANTED HERE | The shared passage of the first trial put in again |
| growth as before | key and message, each in both orders, with cure | The old measure and its limit 0.9, unchanged |
| growth, same crowd | key in both orders, with cure | The old measure with 40 for each Worker |
| overload | 4 Workers with cure, 1 Worker with cure, 4 Workers without | Section 5 |
| shares | 1 | Section 6 |

Counted in every phase besides what was counted before: looks and questions asked, refused and given up; the people's looks; Workflow Tasks that ran out of time; how many looks shared a question; the Worker in which the part lives and its use.

**separate decides so,** on finished instances a minute, the mean of the two phases of each kind, and only where both jobs agree:

- (a) is real if the cure brings 20 % or more at 64 names. 20, because two equal phases of one job differed by up to 16 %.
- (b) is real beside it if 64 names bring 20 % or more over one name **with** the cure. Without the cure the same difference only says that both are one mechanism.
- Neither: my reading is wrong, and the crowd itself has to be explained first.

## 4. Growth as a service sees it

Machines of the first trial differed by more than twice for the same work (123 to 259 a minute with one Worker), so rates are set for each job by its own machine: **U** is the rate at which one Worker of the share would be full, from its price for one instance at 15 a minute, measured first in the same job.

- Steps: 0.5, 0.6, 0.7, 0.8 and 0.9 times U times the number of Workers. Each has Workers and a population of its own, 30 s to settle and 150 s that count. It begins at 0.7 and goes up or down one step at a time.
- **A step is held if** all of this is true: 95 % of Messages are done within **5 s** from being sent; at least 95 % as many instances finish as start; those under way do not grow; no median time grows by half; no call takes over 30 s, where the platform answers 503; no instance is lost.
- Why 5 s: without load a Message took 0.25 s at the 95th percentile with half a processor [M], so about 1 s with an eighth [C]. 5 s leaves five times that for waiting and is a sixth of the platform's 30 s. The shares of steps that would be held at 3 s and at 10 s are told beside it and decide nothing.
- With one Worker a step counts about 60 to 110 Messages, so three to six of them decide the percentile. Therefore only whole steps count.

**Stop values.** Going from 1 to 2 or from 2 to 4 Workers the highest step held may be at most one step lower.

- **REFUTED:** two or more steps lower in both jobs, or 4 Workers with the cure do not hold 0.6 in both.
- **SAYS NOTHING:** the two jobs disagree; the machine is over 60 % full or Temporal or PostgreSQL over 2.8 processors at a step held; or the counter-proof is not refuted.
- **NOT REFUTED:** otherwise. At U of about 50 a minute, 0.6 with four eighths is 120 instances a minute for half a processor of Workers [C].

## 5. Overload and back

**H** is the highest rate held, found first in the same job. Normal rate: half of H. Two minutes of it, three minutes at twice H, then the normal rate until it is back, at most nine minutes.

- **During it:** steps done a minute (starts, tasks and Messages with an answer) in the last two of the three minutes are not fewer than at H. Instances finished are told beside it and do not decide: an engine that serves in order of arrival gives new instances their first steps while the old ones wait for their last, so even without any waste it finishes 1.0 times H if H was 0.7 U, 0.8 times at 0.8 and 0.6 times at 0.9 [C, 12 steps one after another]. **"No less may be finished" could therefore be asked only of an engine that holds back starts.** That would be a further rule, for which I see no need yet.
- **Afterwards:** back means that for a whole minute 95 % of Messages are done within 5 s and no more than 1.5 times as many instances are under way as before the overload. Limit: twice the time that the work left over takes at full speed, 2 · 3 min · (2H − C) / (C − H/2) with C = U times the Workers: 3.7 min if H was 0.7, 8.7 min if it was 0.9 [C]. The time measured is told.
- **REFUTED:** fewer steps than at H; not back within the limit; an instance lost; or looks given up that go on rising after the overload. The machine may be up to 85 % full during it; above that it SAYS NOTHING.

## 6. Shares

The first trial has no failed look that only the small share explains: with half a processor at 94 % there were 1,254 refused looks, at 58 % and less none [M]. An eighth makes every turn about eight times longer, so looks meet more often. That is a multiplier, not yet shown to be a cause. The `heldBackS` of the first trial is a sum over processors and not a share of the time.

- Part `shares`, without and with cure (a): 4 eighths, 2 quarters and 1 half at 0.5 U for each, which is the same work for the same half processor.
- **The eighth itself makes looks fail** if more than 1 look in 100 is refused with eighths and less than that with quarters. Then only quarters count.
- What can then still be shown on four processors: **one doubling, 1 to 2 Workers.** Four quarters need a whole processor for Workers and about four more for Temporal and PostgreSQL (0.58 s for one instance beside the Worker's 0.145 [M]). Growth to four Workers of useful size needs a larger machine.
