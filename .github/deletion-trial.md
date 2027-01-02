# The deletion of ended instances on the joined version, before it lands

The parent commit is under test: the deletion of ended instances, which nobody can turn on yet, joined with the mainline. This branch adds only the trial and is never merged.

**Questions.** Does every suite still pass? How long does a start wait while migration 0067 runs beside a million instances? Does the removal of old notes keep up, and does it slow new instances down?

## What runs

| Job | What | Limit |
|---|---|---|
| 1 | All 12 PostgreSQL suites, each in a database of its own, and the types of their tests. The suite of the recovery Worker may take 420 s and that of the action history 200 s here. In the repository each has 90 s, so their times are to be read | 25 min |
| 2, 3 | All platform tests without a database | 25 min each |
| 4 | All types | 20 min |
| 5 | Both measurements with 5,000 and 20,000 rows. Their bars decide nothing and only show that the programs work | 25 min |
| 6 | The migration beside 1,000,000 instances and 30 starts a second | 38 min |
| 7 | 1,000,000 old notes beside 300 new instances a minute | 39 min |

No job waits for another, and no failed part turns a job red. A part whose result is missing is NOT MEASURED, never passed. The programs count what they filled in and stop if it differs.

## Migration 0067 beside starts

A million instances, each with its start and its place in both lists, and 100,000 Messages whose answers name an instance. 30 starts a second come in for a minute, then the migration runs in one transaction as in the product, then for another minute. That is six times the load of 300 a minute.

**A start's time** begins at the moment in which it was wanted and ends when its row is stored, which is what a person waits for. The writer waits for up to 120 s, so that the whole wait is seen. The server of the product gives up a wait for a lock after 2 s, so the program also counts how many starts waited longer. Whoever sent one of them reads that the platform cannot answer now, and sends it again.

| Bar | Why there |
|---|---|
| No start waits longer than 10 s | The instances alone took about 3 s in an earlier trial, and the starts add about as much. The rest is room for a slower machine |
| No start is lost | Each wanted one is stored in the end, and nothing fails |

If the first falls, the operators are told to update while nobody works, with the time measured here.

## The removal of old notes

A million notes of instances that were deleted 500 days ago. Five complete new instances a second are written the whole time. After a minute of warming up come 4 minutes without removal, 12 minutes with two recovery Workers, and 4 minutes without. Each part begins just after a checkpoint.

**A transaction's time** begins before its first statement and ends after its commit.

| Bar | Why there |
|---|---|
| At least 100 notes a second | Ended instances are cleared at no more than 50 a second, so notes cannot come due faster than that |
| No transaction longer than 2.5 s | Half of the 5 s after which a statement is ended |
| At most 4 KB of write-ahead log for a note, with what PostgreSQL writes by itself | A million notes then write 4 GB, less than half of the 8.7 GB that the migration wrote in an earlier trial |
| 95 % of the starts are stored at most 50 ms later than without removal, and none takes longer than 2 s | 50 ms are not noticed by a person. After 2 s the server gives up a wait for a lock |
| At least 99 % of the wanted new instances are written | The removal takes no throughput away |
| Only one Worker removes at a time | That is the design |
| Nothing fails, and only notes go, each once | |

How long a whole million takes is calculated from the rate, not measured.

## Not measured here

Real data of a customer, a slower disk than GitHub's, clearing beside the removal of notes, and Messages and Signals going in large numbers.
