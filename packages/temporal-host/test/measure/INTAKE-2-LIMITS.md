# Probe of the scalable intake, second trial: reading, cures and limits

Written on 1 January 2027, after the first trial (run 53182626165) and before anything of the second ran; changed once, still before any code, after a cold reading. **[M]** measured in the first run, **[R]** read in code, **[C]** calculated, **[G]** guessed. "Rule" is a rule of version 5 of the design. This branch is never merged.

**What a machine with four processors does not show, whatever comes out:** 300 or 600 instances a minute at all; Workers of a useful size beyond one doubling; Temporal and PostgreSQL on machines of their own; hundreds of thousands of instances that wait; long runs. **And in every reading stands:** in the first trial the growth with Messages missed the limit of 0.9 in 5 of 7 valid doublings.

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

- **One result speaks against "the crowd explains it":** message down, 1 to 2 Workers, the same crowd of 20 and growth 0.76. Part `growth, same crowd` repeats exactly this. The reading says whether the new run explains it; if not, it stays open.
- **Signals were refused too, cause open.** Four Workers of a half, used to 34 to 48 %, did not hold 240 a minute with both kinds of Message: 208.7 finished, Messages by key 10 s at the 95th percentile, 1,310 Queries and 460 Signals refused, machine 79.5 % [M]. The server refuses a Signal of one Workflow to another with these words if it has waited half a second for the receiver's lock (`history.cacheNonUserContextLockTimeout`, `workflow/cache/cache.go`, server 1.31.2 [R]), which each write to PostgreSQL holds. My suspicion [G]: the part, which writes 35 to 38 Events a second, one after another. Part `signals` tries it: with 64 names these refusals must vanish, else it is something else.

## 2. The cure in words

An addition to rule 7:

1. *A Worker asks a part one question at a time. A look that begins meanwhile goes into the next one. It uses only an answer whose question was sent after the look began, and never joins one that was already sent or is being repeated.*
2. *A refused question waits 50 to 100 ms, each time twice as long, at most 1 s, always spread at random, and the library does not repeat it.*
3. *A Worker has 16 places for questions under way, at most 4 of them for one part or one instance. Who waits for a shared question, for a place or through a pause holds none.*
4. *A search that hears nothing for 5 s ends: the command's Workflow waits 1 s, each time twice as long up to 30 s, spread at random, and looks anew, until the ten minutes of rule 11 are over.*

- The searches have a Task Queue of their own, so that those which hear "ask again" (rule 15) never hold up the Activity that opens a part's children and so lets the entries be stored. The 5 s begin again with each answer, else a command with 30 questions would begin from nothing for ever in a slow Worker.
- Sentence 2 needs a connection of the ordinary client beside the Worker's own, whose repeats no setting switches off in SDK 1.27.0 [R]. No new dependency.
- Promise of rules 18 and 20 (an entry is seen by every look that begins after it was acknowledged): kept by sentence 1, since a Query is answered behind everything stored before it.
- Model: no rule changes its meaning. Two commands that share a question are two looks with nothing in between, an order that the searches already contain (argued, not run). New and cheap: a search given up and begun anew.
- Hub check, by reading: the look's argument and answer become lists, read by the part and the search alone; no hook, no kernel type, nothing new at a commit. No hub.

**No copies of a busy part** (my earlier cure b): one lost or slow copy would hold up every new entry of its name. Instead `separate, own Workers` tries what section 7 of the design wants: parts, keys and commands in Worker processes of their own with the same share in all. In the first trial they shared the process and its share with the instances.

## 3. What runs

Messages by key unless said, one machine of four processors for each job, at most 45 minutes. "64 names" are 64 models, each with Message names of its own. "Cure" is section 2. People look after 0.3, 0.6, 1.2 s and so on up to 10 s; in `growth` as in the first trial, at least every 2 s.

| Part | Jobs | What |
|---|---|---|
| first | 1, at most 15 minutes | Each new piece once on the real server with few instances, no word on scale. The others begin only if it is whole |
| separate | 3: two in mixed orders, the third runs only if the words of the first two differ | 4 eighths, 40 instances for each: 1 or 64 names, without or with cure, each twice; and 1 name without cure with people as in the first trial |
| separate, own Workers | 1 | 1 name, with cure: everything in one process, or instances in 4 and the rest in 2 processes, the same half processor in all |
| service | 3: order 1, 4 and 4, 1, the third runs only if the words of the first two differ | Highest rate held, with cure, section 4 |
| service as it was | 1 | The same without cure |
| service, quarters | 1 | 1 and 2 Workers of a quarter |
| service, counter-proof | 1, RED IS WANTED HERE | The shared passage of the first trial put in again |
| growth | key in order 1, 2, 4; message in order 4, 2, 1; with cure | The old measure with its 0.9, unchanged |
| growth, same crowd | message, order 4, 2, 1, without cure | The old measure, 20 instances for each Worker throughout |
| overload | with and without cure | Section 5 |
| silent | 1 | Section 6 |
| shares | 1 | Section 7 |
| signals | 1 | 4 halves, both kinds of Message, 240 a minute: 1 or 64 names, without or with cure, each twice |

18 jobs behind `first`, the two thirds among them. The 64 names are chosen so that no two share a part; with the numbers 1 to 64 their 128 Message names would have had only 119 parts. Dropped as the least telling: `service` with 64 names and `growth` in the two other orders, since `separate` and `service` answer the same; `overload` with one Worker.

Counted in every phase besides what was counted before: looks that shared a question, refused and given up; the people's looks; Workflow Tasks that ran out of time; locks not got in time; refused Queries and refused Signals, each by itself; Messages that found nobody although their instance waited, which the design's promise forbids; the Worker in which the part lives.

**separate decides so,** on finished instances a minute, the mean of the two phases of each kind. **20 % or more is an effect; 10 to 20 % means "not shown", never "none";** two equal phases of one job differed by up to 16 % [M].

- The repeats are a cause if the cure brings 20 % or more at 64 names.
- The one name is a cause beside them if 64 names bring 20 % or more over one name **with** the cure. Without it the same difference only says that both are one mechanism.
- Neither: my reading is wrong, and the crowd itself has to be explained first.

## 4. Growth as a service sees it

Machines of the first trial differed by more than twice for the same work (123 to 259 a minute with one Worker), so each job sets its rates by its own machine: **U** is the rate at which one Worker of the share would be full, from its price for one instance at 30 a minute. It is measured before and after; **if the two differ by more than 10 %, the job is void.**

- Steps: 0.5, 0.6, 0.7, 0.8 and 0.9 times U times the number of Workers. 30 s to settle, then **at least 200 Messages** and at least 150 s. It begins at 0.7 and goes up or down one step at a time. A step ends early once more than 5 % of the Messages it was to have took over 5 s.
- **Held** if all of this is true: 95 % of Messages are done within **5 s** from being sent; at least 95 % as many instances finish as start; those under way do not grow; no median time grows by half; no call takes over 30 s, where the platform answers 503; no instance is lost. Whether 2 s would have been held is told beside it and decides nothing.
- Why 5 s: without load a Message took 0.25 s at the 95th percentile with half a processor [M], so about 1 s with an eighth [C]. 5 s leaves five times that for waiting and is a sixth of the platform's 30 s.
- **Plain comparison:** at the lowest step that 4 Workers do not hold, the same Process without Messages runs at the same step of its own U. If it does not hold either, Temporal, PostgreSQL or the machine is the brake and not the intake.

**Stop values.** From 1 to 4 Workers **together** the highest step held may be at most one step lower.

- **REFUTED:** two or more steps lower, or 4 Workers do not hold 0.6, in both jobs, or in one of them and the third.
- **SAYS NOTHING:** U differs by over 10 %; the machine is over 70 % full at the step that decides; the plain comparison does not hold; or the counter-proof is not refuted.
- **NOT REFUTED:** otherwise. At U of about 50 a minute, 0.6 with four eighths is 120 instances a minute for half a processor of Workers [C].

## 5. Overload and back

**H** is the highest rate that 4 Workers hold, found first in the same job. Normal rate: half of H. Two minutes of it, three minutes at twice H, then the normal rate until it is back, at most nine minutes; then no more starts, and two minutes for what was begun.

During it, in the last two of the three minutes:

- Starts, tasks and Messages with an answer, each counted by itself, are not fewer a minute than at H (0.95 of it, for the noise of two minutes).
- Finished instances are at least 0.9 of the calculated value. An engine that serves in order of arrival gives new instances their first steps while old ones wait for their last, so even without waste it finishes 1.0 times H if H was 0.7 U, 0.8 times at 0.8 and 0.6 times at 0.9 [C, 12 steps one after another]. No rule holds back starts.

Afterwards:

- Back means that for a whole minute 95 % of Messages are done within 5 s and at most 1.5 times as many instances are under way as before. Limit: twice the time that the work left over takes at full speed, 2 · 3 min · (2H − C) / (C − H/2) with C = U times the Workers: 3.7 min if H was 0.7, 8.7 min if it was 0.9 [C]. The time measured is told.
- The oldest open command is never older than the overload plus that limit. No Message that was answered is lost, and everything begun finishes.

**REFUTED** if one of these fails. Over 85 % machine during the overload it SAYS NOTHING about the steps. It SAYS NOTHING either if H was only 0.5: twice H is then no overload, and the limit above would be 0 s. Section 4 has refuted the intake by then, since 4 Workers did not hold 0.6. (Added after the first job of run 53193307294, before any long part ran.)

## 6. One silent instance

The owner's rule: one troubled instance never slows the others. Four Workers, all ordinary instances at H/2 (H found first). One instance that stands in the same part holds a Workflow Task for two minutes at a time and answers nothing, and 150 Messages without a key, each of which has to ask it, are open.

- **REFUTED** if the 95th percentile of the others' Messages is over 5 s, or over that of the same population just before by more than a fifth and 0.5 s, each with at least 200 Messages; or if one of the others is lost. The same without the cure is told beside it.

## 7. Shares

The first trial has no failed look that only the small share explains: with half a processor at 94 % there were 1,254 refused looks, at 58 % and less none [M]. An eighth makes every turn about four times longer than a half, so looks meet more often. The `heldBackS` of the first trial is a sum over processors and not a share of the time.

- Without and with cure: 4 eighths, 2 quarters and 1 half, all at 0.5 U of four eighths, which is the same work for the same half processor.
- **The eighth itself makes looks fail** if more than 1 look in 100 is refused with eighths and fewer with quarters. Then only quarters count, and four processors show one doubling alone: four quarters need a whole processor for Workers and about four more for Temporal and PostgreSQL (0.58 s for one instance beside the Worker's 0.145 [M]).
