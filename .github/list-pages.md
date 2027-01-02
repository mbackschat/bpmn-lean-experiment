# Whether the pages of open tasks keep their bars at 450,000 open

This branch is never merged. The bars below were written before the first run and are not changed afterwards. A bar that falls is told with its number and is no fault of the trial.

## The question

The database now picks a page of the open tasks, and a reading stores beside each task all that the list shows of it. An earlier trial measured a sketch of that. Here the product's own code runs for the first time over PostgreSQL: its migration, the writers of a reading, a claim and a registration, the recovery Worker's loop with its leases, and the list with everything that it tells beside the tasks. Do the bars hold at 450,000 open instances beside 1,000,000 ended ones, while 80 readings a second are stored?

## The order

1. **small**: every part once with 6,000 open. Nothing else begins unless it ran to its end and found nothing that it did not expect. Its bars decide nothing, as it is too small.
2. **suites**, **tests** and **types**: all database suites, all platform tests without a database, and the types of the whole code. They are told and keep nothing back: the large parts also say something where a test fails.
3. **people**, **backup**, **others** and **reading**: the large parts, each on a computer of its own.

## The parts

A third of all tasks belongs to one group and the rest to 20 others, and one more group has ten tasks. The tasks of a group lie scattered among the others, in the population and on the disk. Most people are in three groups, ten are in 20, five are in the small one alone, and two are operators. One task in a hundred is claimed. Three registrations are gone without a word, and the list has to find just these.

- **people**: for 10 minutes 200 people look every 5 seconds at one server. A second process looks again and again by itself and tells how long each statement takes: a first page, the page after the last one of the same person, and now and then the claimed tasks of everybody. Meanwhile the product's recovery Worker stores 80 readings a second over an engine stand-in that answers after 60 ms. 33 of them are at the front of the list, where every other instance ends and the rest go on to their next task. As many new instances begin as end, the rest make a step anywhere, and 5 tasks a second are claimed.
- **backup**: the same for 10 minutes while another connection holds a snapshot open all the time, as a backup does, so that nothing deleted can be cleared away.
- **others**, beside 80 readings a second: claims, 20 a second, of tasks of one instance with 1,000 tasks that is read without a pause, once with each task replaced and once with nothing changed; 40 servers from their start until all is counted, 20 of them while the engine's list has stood still for ten minutes; and the looks while 100,000 instances are owed a reading, as after an outage.
- **reading**: the time of one reading, from its question to the end of its transaction, beside the same in the release before the pages (`53ac90451cb1e1d33b3b7bbdd9c51d135c24f0e8`), both on the same computer, each with its own 450,000 open instances, in turns and with nothing else going on.

## The bars

| | What is measured | Holds if |
|---|---|---|
| b1 | people: the statement of a page of 100 with its count, first and later pages and those of the claimed tasks | 99 of 100 within 20 ms |
| b2 | backup: the same, in its last 2 minutes, when the most is left to be cleared away | 99 of 100 within 20 ms |
| b3 | others: a claim that meets a reading of an instance with 1,000 tasks | 99 of 100 within 200 ms, with every task replaced and with none |
| b4 | people: what each look reads beside the page (b4b: backup) | 99 of 100 within 10 ms |
| b5 | others: the same with 100,000 instances owed a reading | 99 of 100 within 100 ms |
| b6 | people: what is read every 5 seconds for everybody, all its statements together (b6b: backup) | 99 of 100 within 50 ms |
| b7 | others: the full reading of all ages, every 30 seconds while the engine's list stands still | each of 20 within 1 s |
| b8 | others: the first count of the lost records, all its parts together | each of 40 within 1 s |
| b9 | others: the first look of a server | each of 40 takes at most 50 ms more than its own statements, and says that the lost records are not counted yet |
| b10 | reading: the mean time of a reading with one and with three tasks, with one task replaced and with none | each of the four at most 1.5 times as long as before the pages |
| b11 | people: the one server of the 200 people (b11b: backup) | at most half of a processor |

The times are those that the server sees, from the question to the last row. A page counts alone, also where a look reads the next one because nothing of the first could be shown.

## What reading and arithmetic expect

These are expectations and no bars.

- **b2** is the bar in danger, as in the earlier trial: each reading at the front leaves a deleted entry there, which costs every look for as long as the snapshot may need it.
- **b5**: both searches end after 1,001 instances, and each of these is then looked up in five places. That should take 20 to 40 ms.
- **b10**: a reading writes a longer row with two more index entries and, where a task is another one, asks once for the business keys. A reading whose tasks are all as before writes none of them.
- The database, the Worker, two servers and the trial itself share four processors, which are two cores. Where a bar falls while `SELECT 1` is slow as well, the computer was full and not the database.

## What the trial does not show

- A reading with a hundred tasks and eight readings at once are told without a bar.
- HTTP, the web page, and the search, which still goes the old way.
- The incidents, whose list still reads everything. Nobody looks at it here, so its cost is not in the numbers.
- The migration of a database that is in use, and its first hour, when every instance is read again.
- A page whose first tasks are all of instances that were cancelled a moment ago. A look then reads up to five pages.
- Very long names of groups and people. A test has one task with the longest names.
- More than one server, and PostgreSQL on a computer of its own.
