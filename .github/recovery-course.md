# What holds the readings up at 450,000 open instances, and the course of 30 minutes with the form *beside*

This branch is never merged. The bars below were written before the first run and are not changed afterwards. A bar that falls is a result and no fault of the trial. The question, the forms and the bars of the trial before it are in [recovery-shares.md](recovery-shares.md) and stay as they are, bar c4 included.

## Why there is another trial

The course of the trial before measured nothing of an ordinary half hour: of 120,600 steps only 1,759 were read, and 13,814 beside a backup. Its log and the code lead to one statement, and not to the silent instances or to the list of what is due.

- Each recovery Worker asks for the instances that were read longest ago, **the turn**: every 2 seconds while others are due, and whenever nothing else is. That statement asks whether an instance is open by a join with the view of the open instances. The view is a UNION of two tables, so PostgreSQL has to put all of it together before the first row, which is 900,000 rows here.
- The claims of a Worker follow one another. Each that asks for the turn holds up the places of its Worker, and every fourth claim does.
- A batch ends only when a claim finds nothing. While the statement takes longer than 2 seconds the turn is always overdue and always offers something. So a batch that began with a few instances goes on with the turn up to its 1,000th claim, and what is due is not listed again until then.

*beside* asks for the turn in the same way, so it would be held up as well. The branch has the repair: the turn, and the list of what somebody waits for, ask by key for each row. The trial runs both programs with and without it.

## The parts

Four processors, PostgreSQL 18.4, four recovery Workers with four places each, 450,000 open instances, and an engine stand-in that answers after 60 ms. **As before** is the statement without the repair, and everything else is **by key**. A reading of a part as before says RED IS WANTED HERE.

- **cause**: both statements at 450,000, explained and timed. Then 33 steps a second with no silent instance at all, 3 minutes each: *today* as before, *today* by key, *beside* as before, *beside* by key.
- **piled**: no silent instance, by key. How often *today* and *beside* read while 600 are due and while 100,000 are, as after an outage of the engine. Then 33 steps a second while all 450,000 are to be read again, as after an update.
- **course**, 30 minutes of *beside* by key with 67 steps a second and 20 instances that never answer, in four arms:
  - **ordinary**;
  - **backup**: `pg_dump` of the whole database, read so slowly that it lasts 20 of the 30 minutes;
  - **backlog**: it begins with 100,000 due;
  - **slow**: from minute 5 to minute 10 the engine answers after 1 s instead of 60 ms.

## The bars

| | What is measured | Holds if |
|---|---|---|
| s | the turn and the list of what somebody waits for, by key, with one action and one open page | each of 20 askings takes under 20 ms |
| k1 | the cause, with *today* and no silent instance | as before it reads fewer than half of the 33 steps a second, and by key at least 95 % |
| k2 | the same with *beside* | the same |
| g1 | *today* by key with 100,000 due | it reads at least 6/7 as often as with 600 due |
| g2 | *beside* by key with 100,000 due | the same |
| g3 | *beside* by key while 450,000 are read again | 95 % of the steps are read within 10 s, as c6 asks with 40,000 |
| L | the load of the arms ordinary and backup | at least 95 % of the steps that were to come were told and read; otherwise the arm measured nothing |
| L | the load of the arms backlog and slow | at least 95 % of the steps were told |
| a1 | ordinary: each list of due instances as the Workers themselves ask for it | in every slice of 5 minutes at least 99 of 100 took under 20 ms |
| a2 | backup: the same in the slices with the backup | the same |
| a3 | ordinary and backup: its course | half of the last 5 minutes took at most twice as long as half of the first 5 minutes, plus 1 ms |
| w | ordinary and backup: from the page that told a step until its reading is stored | 95 % within 10 s |
| d1 | backlog: how many are due | fewer at the end of each slice than at its beginning, until fewer than 1,000 are |
| d2 | backlog: what the lists of what is due cost | in every slice at most a twentieth of the time of the Workers |
| e1 | slow: questions of one Worker at once in the 5 slow minutes | at most 9, which are twice its places and the one silent instance |
| e2 | slow: questions that were ended though their instance would have answered | at most 1 of 100 readings in the slow minutes |
| e3 | slow: the last 10 minutes | 95 % of the steps told in them are read within 10 s |

## What follows

- If k1 and s hold, the repair of the statement goes before everything else of the design: no form of sharing helps without it.
- If k1 falls because *today* by key is slow as well, the cause is another one or not the only one, and *beside* is not built before it is found.
- If g1 or g2 falls, the list of what is due is a cause of its own. It then needs another order or the time at which the news was told as an index, which is a migration. If both hold, it needs neither.
- If d1 falls only for lack of processors, the figure to read is the share of time in d2.
- If e2 falls, a question may be ended only when it is much older than the slowest usual answer, and not as soon as the places beside are full.

## What reading and arithmetic expect

These are expectations and no bars.

- As before, a claim with the turn takes 3 to 4 seconds: in the last course four Workers that had listed nothing read about 1.2 instances a second, and one with a full page took three of them in 3.8 s. So *today* as before reads roughly 4 a second and *beside* as before hardly more.
- By key the turn reads a few rows in the order of the index over the time of the reading.
- The list of what is due costs more the more is due, 0.25 to 0.55 s in the last course with 200,000 to 350,000 due. It gives 1,000 instances each time, so it should cost a Worker 1 or 2 % of its time: dearer, but no circle.
- Four Workers of *beside* read 98 a second on four processors with 100,000 open. So 67 a second leave about 30, and 100,000 due are not gone after 30 minutes. A step told meanwhile waits behind them, as a page goes by key and not by age.
- e1 and e2 are in danger. With answers after 1 s a place is free again after half a second, so the places beside are full just when the first answers come, and the oldest question, which is the next to be answered, is the one that is ended.
- The engine sees more questions than the Workers count, as an ended one still runs there. In the last trial one Worker had up to 15 with 20 silent and up to 60 with 300.

## What the trial does not show

- The real engine: the stand-in answers as late as it is told to, however many questions it has. So e1 tells how many it would get and not what they do to it.
- The other families of a recovery Worker and the servers, which share the processors and connections in an installation.
- Services under way, long rests of histories, Workers that end in the middle of an attempt, and a network between the Workers and PostgreSQL.
- A backup while 450,000 are read again. The list of the re-reading took 2 to 4.6 s in an earlier trial when half had been read and nothing was cleared up, which is near the limit of 5 s.
- More than 30 minutes, and a backlog until it is gone.
