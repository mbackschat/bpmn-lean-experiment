# Whether four processors carry 450,000 open instances with the cured list

This branch is never merged. The bars and the meaning of each result were written on 2 January 2027 before the first run and are not changed afterwards. A bar that falls is told with its number.

## The question

Trial 9 (run 53292651469) measured the pages of open tasks at 450,000 open instances beside 1,000,000 ended ones, and nearly all bars fell on a computer that was used to 99 %. Reading its numbers gave one cause for most of it: each look went through all instances with which something was done since they were read. That is 200 to 300 ms at 1,000 of them, about 0.8 of a processor in all, and it grows while the recovery Workers fall behind, which it makes them do. The cure reads that once a second for everybody and lets each look add only what came after it. "Behind" and the ages now come from an index, and a reading that failed is repeated only after a pause. Is that the cause, is it cured, and does what is left fit on four processors?

## The parts

All parts run one after the other on one computer, and each begins with an empty queue or says what it begins with. In all of them three recovery Workers of the product are to store 80 readings a second over an engine stand-in that answers after 60 ms, 33 tasks a second are done, 16 instances a second begin and as many end, and the whole list is confirmed page by page. Five free tasks a second are claimed through the 16 connections of the server that the people look at, as in the product.

| Part | What 200 people see, each every 5 seconds | Minutes |
|---|---|---|
| A, the load alone | nothing, nobody looks | 3 |
| B, the load and the page alone | each look asks for its page. Everything beside it gets the answer that the first look had | 4 |
| C, the load and the list as it is now | the product's list with the cure | 5 |
| D, the load and the list as it was | the list before the cure (`fe587f10e3`), a copy that is on this branch alone | 5 |

The small job has 18,000 open and 20 seconds for each part. It shows that the trial works, and decides no bar.

## The bars

The letter of the part stands before the number. D has the same bars, which are expected to fall and decide nothing about the cure.

| | What is measured | Holds if |
|---|---|---|
| 1 | readings stored a second | at least 72 of 80 |
| 2 | the processors, with what the computer did not get from the one that it runs on | used to at most 85 % |
| 3 | claims of free tasks, by one rule in all parts: whatever does not come back as claimed is a refusal | none refused |
| 4 | B, C: the statement of a page of 100 with its count | 99 of 100 within 20 ms |
| 5 | C: what each look reads beside the page | 99 of 100 within 10 ms |
| 6 | C: what is read every 5 seconds for everybody, all its statements together | 99 of 100 within 50 ms |
| 7 | B, C: the one server of the 200 people | at most half of a processor |
| 8 | B, C: looks that fail | none |
| c9 | C less B: the server of the people and PostgreSQL's processes for it | at most 0.2 of a processor |

4, 5 and 6 are the bars b1, b4 and b6 of the trials before, and 7 is b11. They are harder here: the time is that of the server of the 200 people itself, from the question to the last row, with the waiting for one of its connections, where a program apart asked before. A statement that failed counts as endless. Above 70 % used a fallen bar for times says ON A FULL COMPUTER, and it falls all the same.

## What each result means

| Result | It means |
|---|---|
| A misses 1 or 2 | four processors do not carry this load, whatever list stands beside it. Then the bars of B and C say nothing about the list, and the load has to become cheaper first: the readings, the recorded actions, or the confirming of the whole list |
| A holds, and B misses 4 while less than 70 % is used | the design of the page does not carry 450,000 on four processors |
| A holds, and B misses 1, 2 or 3 | the page is right and too dear for this computer: B less A says by how much. Fewer looks or a cheaper page would be needed |
| A and B hold, and C misses 1, 2, 4 or c9 | the cure is not one. What stands beside the page is still too dear |
| C holds all | the lines of the earlier trials are met for the page, what stands beside it and what is shared. What was not in this trial stays open, see below |
| D holds 1 to 6 as well | the cause told for trial 9 is not the cause, or this computer is faster than that one. Then C holding proves nothing about the cure |
| D falls, and "done since, as it was" has most of the time of the people's statements | the cause is confirmed |

Expected, and no bar: A uses 2.3 to 2.9 processors, B 0.3 to 0.6 more, C less than 0.1 more than B, and D 0.8 or more above B. The earlier calculation for C was 3.05 of 4 processors, which is 76 %.

## What a recorded action takes

In trial 9 each action that got a number held the one row of `work_audit_source_head` for 15.6 ms, so at most 64 came through in a second, and claims were refused for want of a connection. This trial tells for each part what those 15.6 ms are:

- Twice a second it looks at what every process of PostgreSQL waits for (`pg_stat_activity`). Where somebody waits for that row, it follows who blocks whom (`pg_blocking_pids`) to the one that has it, and counts what that one is at: waiting for the disk to have the log (`IO:WalSync`), waiting for another lock (`LWLock:…`), waiting for the next statement of its own program, or nothing, which means that it has a processor or stands ready for one.
- With `track_wal_io_timing` PostgreSQL tells how often and how long it waited for the disk (`pg_stat_io`, object `wal`), and how much log there was (`pg_stat_wal`).
- `pg_stat_statements` tells how long each statement of those transactions took, `COMMIT` among them.

| What the holder is at for most of the samples | It means |
|---|---|
| `IO:WalSync` or a lock for the log | the commit is most of it. The shorter numbering, which takes the row last, still holds it over the commit and brings little. Several entries would have to get their numbers at once |
| the next statement of its program, or a statement without a wait | the statements between the number and the commit are most of it, and the shorter numbering takes them out of it |

This version has the shorter numbering (`112b6b283f`): an action looks first whether it is a repeat, then takes the row, and holds it for one statement and the commit. The branch `measure/list-pages-10` has the numbering as it was and is otherwise the same. The two do not run on the same computer, so a difference of a few per cent between them says nothing. What counts is what the one that has the row is at, and how long each claim takes.

## What is not as in the product

- The engine is a stand-in, and Temporal and the other tasks of the recovery Worker are not there. They would need processors, too.
- The database, three Workers, the server and the trial share four processors. What a database on a computer of its own would need is told apart.
- Not here: HTTP and the web page, the search, a backup beside it, 100,000 owed readings, an outage, servers that start. The bars of trial 9 for these stay fallen until they are measured again.
- No limit on how many connections looks may take. The server tells how many places looks, what they share and claims took at the same time, on average and at the most.
- The recovery Workers keep the plans of their statements, as in the product of this branch. The server and those who do tasks plan each one anew, as in the product.

## What keeps the large job from beginning

Only what would make its numbers worthless, in the small job: a part that was cut off or failed, another number of anything in the fill, a program that ended by itself, or a part in which nobody looked, claimed, did or read anything. Everything else is told as RESULT or as TOO LITTLE.

## The tests

The suites, the platform tests and the types run beside it, wait for nothing and check out the commit of the product itself, 5c6c75fe6e: the branch `feat/list-pages-2` at `fca428989b`, the cure of the deadlock between two recovery Workers (`2f0707762b`), the shorter numbering (`112b6b283f`) and the tests that go with it (`1baeea7da7`). So nothing of this trial is in them, and the product's own `verify.yml` stands where a test reads it. In trial 9 a copy of it in the checkout had kept all platform tests from running.

PostgreSQL is the image that the product ships, 18.7.
