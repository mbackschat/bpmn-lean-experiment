# Whether the pages of open tasks keep their bars at 450,000 open

This branch is never merged. The bars below were written before the first run and are not changed afterwards. A bar that falls is told with its number and is no fault of the trial.

## The question

The database now picks a page of the open tasks, and a reading stores beside each task all that the list shows of it. An earlier trial measured a sketch of that. Here the product's own code runs for the first time over PostgreSQL: its migration, the writers of a reading, a claim and a registration, the recovery Worker's loop with its leases, and the list with everything that it tells beside the tasks. Do the bars hold at 450,000 open instances beside 1,000,000 ended ones, while 80 readings a second are stored?

## The order

1. **small**: every part once with 12,000 open. Its bars decide nothing, as it is too small.
2. **suites**, **tests** and **types**, which begin at once and beside it: all database suites, all platform tests without a database, and the types of the whole code. They keep nothing back: the large parts also say something where a test fails.
3. **people**, **backup**, **others** and **reading**: the large parts, each on a computer of its own. They begin only if the small one ran to its end and found nothing that it did not expect, so also only if it held its 80 readings a second.

## The parts

A third of all tasks belongs to one group and the rest to 20 others, and one more group has ten tasks. The tasks of a group lie scattered among the others, in the population and on the disk. Most people are in three groups, ten are in 20, five are in the small one alone, and two are operators. One task in a hundred is claimed. Three registrations are gone without a word, and the list has to find just these.

- **people**: for 10 minutes 200 people look every 5 seconds at one server. A second process looks again and again by itself and tells how long each statement takes: a first page, the page after the last one of the same person, and now and then the claimed tasks of everybody. Meanwhile three recovery Workers of the product store 80 readings a second over an engine stand-in that answers after 60 ms. 33 of them are at the front of the list, where every other instance ends and the rest go on to their next task. As many new instances begin as end, the rest make a step anywhere, and 5 tasks a second are claimed.
- **backup**: the same for 10 minutes while another connection holds a snapshot open all the time, as a backup does, so that nothing deleted can be cleared away.
- **others**, beside 80 readings a second: claims, 20 a second, of tasks of one instance with 1,000 tasks that is read without a pause, once with each task replaced and once with nothing changed; 40 servers from their start until all is counted, 20 of them while the engine's list has stood still for ten minutes; and the looks while 100,000 instances are owed a reading, as after an outage.
- **reading**: the time of one reading, from its question to the end of its transaction, beside the same in the release before the pages (`53ac90451cb1e1d33b3b7bbdd9c51d135c24f0e8`), both on the same computer, each with its own 450,000 open instances, in turns and with nothing else going on. At last the **pace**: how many readings one recovery Worker and three of them store in a second in each of the two, with more due than they can read.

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

## Added on 2 January 2027, after run 53266644008 and before the next one

In that run the small part held all its bars and was not whole, so the large ones did not begin. Three things were not as expected.

- **46 to 51 readings a second in place of 80.** The trial had one recovery Worker. It has four places, as the product's setting is, and by arithmetic a reading whose answer takes 60 ms holds one of them for about 80 ms, so one Worker stores about 50 a second however idle the computer is. The 79 a second of the trial of 2 January 2027 on silent instances came from two Workers. This trial now has three. Whether the new writers have a part in it, the **pace** beside the release before the pages has to show.
- **Every claim beside the backup was refused.** The trial claimed the same tasks as in the part before it, which somebody had by then. Each part now takes free tasks that nothing else of the trial touches, and a single refused claim makes the small part not whole.
- **Fewer than half of the instances told as old while the engine's list stood still.** About 3,500 of the 6,000 had been read or shown by a page within the last minute, and the trial expected most to be old. It now counts them itself from the stored rows.

Two bars are added. The others stay as they are.

| | What is measured | Holds if |
|---|---|---|
| b9, with this beside it | others: the page of a server's first look | 99 of 100 within 20 ms, as waiting for nothing says little where the look itself is slow |
| b12 | reading: the readings a second of one recovery Worker and of three, with more due than they can read | each at least 9/10 of what it is before the pages |

## Added on 2 January 2027, after run 53267841188 and before the next one

In that run the small part stopped itself twice, so the large ones did not begin, and eight database tests were red. The tests found three faults of the product, which are cured on the branch that is measured, and one of the test's own data. The times of the small part were those of a full computer: 94 % of four processors were used, and the same page that had taken 9 ms at the longest hundredth in the run before took 54 to 69 ms.

### How a page's time is told apart from waiting for a processor

The bars stay as they are, and the whole time decides, as people wait for the whole time. What is new is what a fallen bar says.

- **Used** is the part of all processors that was busy or taken away by the computer that this one runs on, from `/proc/stat`, over the time of the measurement.
- **Up to 70 % used**: a bar that falls is the fault of the statement or of what it reads.
- **More than 70 % used**: a bar that falls falls as well, and the line says ON A FULL COMPUTER. It then says that so many processors are too few for all the programs of the trial, and nothing about the statement alone. Beside it stands the time without the waiting: for each statement of the clock Linux tells how long PostgreSQL's process and the asking program stood ready and got no processor (`/proc/<pid>/schedstat`). This second time never turns a fallen bar into one that holds.
- **Which program uses how much** is told for each part, in parts of one processor: PostgreSQL's processes by whom they work for, each recovery Worker with its engine stand-in, the server of the 200 people, the clock, and the trial itself. The stand-in, the clock and the trial are not there where the product runs.
- **The ladder**: after the 10 minutes the people look on for 90 seconds each beside 20 and 40 readings a second. From how much the processors are used at each pace follows what one reading a second costs in all programs together, and how many processors 80 need. That number is a result of its own, whatever the bars say.

b1, b2, b3, b4, b5 and b6 are told in this way. b7 and b8 are statements that nobody waits for, b9 compares a look with its own statements, and b10 to b12 are not times of a statement beside others.

### What was repaired in the trial

- **The pace beside the release before**: the list of the engine told of 4,999 instances, and 5,630 had a time to be read again. The 631 others had never been shown by the list, or had made steps that it did not show. They are now shown with their steps, every copy is made of an instance at rest, and the fill is counted as wrong if anything is due.
- **The servers that start** took 3 seconds in the small part, less than the Workers need to come to their pace. The load now lasts at least 15.
- **A Worker that reads what the trial names** took the number of steps from its own memory, which a new Worker begins anew. Where an earlier one had read more, the engine stand-in contradicted what was stored, and the reading was given up for good. The step now follows what is stored.
- **12,000 open in the small part** in place of 6,000, or with the ladder the front of the list would come to the instances that are read anywhere. Each part checks that it does not.

### What can keep the large parts from beginning

| The small part stops where | It holds because |
|---|---|
| a part is cut off or fails | the longest, the readings beside the release before, needed 166 seconds up to the pace, which takes about 170 more, and has 480. All of them together have 1,560 and need about 600 |
| the fill is not what was wanted | it was whole in the last three runs, and nothing of it is another but the number of open instances, which the program under test counts itself |
| fewer than 9/10 of the readings were stored | three Workers stored 78.5 to 78.8 a second of 80 in parts of 16 seconds and more, also on a computer used to 94 %. About 30 readings are missing at the beginning of each part, and a part now has at least 1,200, or 300 at the pace of 20, where 8 are missing |
| more than one failure in a hundred readings | the last run had none in any part, and the cause of those of the trial of the search is taken away above |
| a claim was refused | each part takes tasks that nothing else touches; none of 132 was refused |
| fewer looks of the 200 people than 9/10 of what 5.5 seconds between them give | there were 797 in 20 seconds, and 655 are needed; 15 seconds give about 580, and 491 are needed |
| a first page was empty, or a list reported something | neither happened, and the front of the list stays in its own part |
| the lost records or the old instances are not the number that is stored | both were right in the last run, within the readings that came meanwhile |
| the pages are not the whole list | they were the same for 10 people, field by field; twice as many tasks take about 20 of 120 seconds |
| other instances are due than the list told of | see above. The rule for what is due was tried with the same readings over SQLite: an instance that was shown with the step that was read is at rest |
| a Worker of the pace fails or does not stop | never tried in a run before. The same Worker stored the readings of the other parts and stopped by itself each time |

One red test is expected in the tests of the engine: "builds feedback graphs once and keeps independent lanes parallel" looks for a command in `verify.yml`, which this branch replaces.

**PostgreSQL's version.** The runs up to and with the one of commit `2c109ae1ee` used `postgres:18.4`, while the product ships 18.7 (`.github/workflows/platform-postgresql-quality.yml`). Nothing known changes a plan between the two, and nothing here proves it. Every later trial uses the image that the product ships.

## The diagnosing trial, written on 2 January 2027 before its first run

Run 53270802670 measured the large parts. b8, b10, b11 and b12 held. b2, b3, b5, b6, b7 and b9 fell, and b1 and b4 on a computer used to 91 %. Reading its numbers gave causes, and nothing has proven them yet. This trial tells each statement's plan and time, asks cures in the same run beside what the product asks today, and plays the engine more truly. The cures stand in `list-pages.forms.ts` alone and not in the product.

All jobs use the image of PostgreSQL that the product ships, 18.7. The small part has 18,000 open. The ladder, the **reading** and the **pace** are left out: b10 and b12 are measured again with the cures, once they are in the product. The sections above describe the earlier runs; where they differ from this one, this one holds.

### What is asked

| Statement | As the product has it | Proposed |
|---|---|---|
| behind: how many instances are behind for too long, and since when the first is | counts all that are behind | counts to 1,001 from the oldest on, over an index by that time |
| done since: instances with an action that no reading knows | takes different instances, in order, up to 1,001 | goes from one instance to the next in the index and ends after 1,001 |
| ages: how many readings are too old | reads all open instances | counts to 1,001 from the one read longest ago on |

The clock asks each in both forms every 5 seconds, in another order each time, over a connection of its own, and has them explained with their buffers at the beginning, between and at the end. The index that the proposed "behind" needs is there in every part, so its cost at each writing is in all of them.

### The parts

- **people**: 10 minutes as before. The clock now keeps what the others share for 5 seconds, as the product does. Then **today's list**, which every server has until the pages are there: three looks as the product has them, which ends a statement after 5 seconds, and three that may take as long as they need, beside the same work, in a process of its own.
- **backup**: 40 minutes in place of 10, told for each 5 minutes. Beside it one search in 10 seconds, in turns by somebody with 20 groups, with three that include the largest and with three others, each for an instance that there is and for a word that nobody has. The search goes over the index that run 53271786815 decided for, which is there in this part and in the small one alone. So b2 here is the page beside an index more than in the earlier run.
- **others**: as before. The claims on the large instance come from a process of their own. Each server that starts has new connections, and each statement of its first look is told, and the first look of another list over the same connections.
- **outage**: the engine's list tells of a step of 300,000 instances at once, as after an outage or after Temporal was put back. When all of that is older than a reading may be, one server looks for 4 minutes while the work goes on and the recovery Workers read what is due.

Of each part that has work beside it PostgreSQL's own counts (`pg_stat_statements`) tell how often each statement ran, how long it took to run and to plan, for the recovery Workers, the people, the clock and those who do tasks apart. So it says which statements the Workers' time goes to. Counting costs a little time itself. Two statements of the Workers belong to the trial: the one that begins with `SELECT listed_mark`, by which the stand-in knows the step of an instance, and, in the parts where the Workers read what the trial names, the page that tells each step.

### The bars

The bars above stay as they are. b2, b4b and b6b are judged in the last 5 of the 40 minutes, which is harder than before. The others are for the cures and begin with p or o.

| | What is measured | Holds if |
|---|---|---|
| p4, p4b | people, backup: the proposed "done since" | 99 of 100 within 10 ms |
| p5 | others: the same with 100,000 instances owed a reading | 99 of 100 within 100 ms |
| p6, p6b | people, backup: what is read every 5 seconds, with the proposed "behind" in place of its own | 99 of 100 within 50 ms |
| p7 | others: the proposed "ages" while the list stands still | 99 of 100 within 1 s |
| o1 | outage: the list as it is gives every look a page | no look fails |
| o2 | outage: the proposed "behind" | 99 of 100 within 50 ms |
| o3 | outage: the proposed "done since" | 99 of 100 within 100 ms |
| o4 | outage: the proposed "ages" | 99 of 100 within 1 s |

Of fewer than 100 all have to be within. The search has no bar here. It has to say how its time grows in 40 minutes.

What is expected, and no bar: "behind" grows by about 8 microseconds for each instance that is behind, so with 300,000 it takes about 2.5 s and may or may not fail. Today's list with 450,000 open is cut off after 5 s.

### What the real engine does that the stand-in does not

| | In this trial |
|---|---|
| 1. Its list shows a new instance | New since this trial: 1 s after the start, once it was read. Before, each stayed "behind" for ever |
| 2. Its list no longer shows an ended instance, and the product deletes its reading | New since this trial: 210 s after the end, as long as a whole look at 450,000 takes with its rest (450 pages, three in a second), by the statement of a whole look. Before, each stayed "behind" for ever |
| 3. People complete tasks, which writes audit rows and owes a reading | New since this trial: 33 a second by the product's writers |
| 4. Its list comes late | 1 s, always. In reality it varies; an earlier trial once saw 91 s |
| 5. The product looks at the whole list again and again and confirms every row anew | NOT played. The trial only writes that a look was there. What a whole look writes in 450,000 rows, and what that leaves for the pages, is not in any number here |
| 6. Questions that fail, take long or get no answer | NOT played. Each answer takes 60 ms |
| 7. Activities and times to look again, which are read again without a step | NOT played |
| 8. Long histories | NOT played. Each step is one batch |
| 9. Forms, called instances and business keys above them | NOT played. Hardly any instance has a business key |
| 10. Incidents | More than in reality: the stand-in has one for each instance |
| 11. Starts that are confirmed late or never | NOT played. Both registrations are there at once |
| 12. Temporal itself and the recovery Worker's other tasks | NOT there. They would need processors too |

### What can keep the large parts from beginning

Nothing of the new load, the new statements and the search has run over PostgreSQL before. The types are checked, and the texts of the three statements were read as the product makes them. The small part runs each part once and stops the large ones if fewer than 9/10 of the readings were stored or of the tasks done, if a free task was refused, if a statement has no plan, or if PostgreSQL's counts are not there.

## The trial after that, written on 2 January 2027 before its first run

Run 53275347920 had a small part that did everything and was not whole, so the large parts did not begin. What it found, and what this trial changes:

- **The load is more than four processors carry.** 51 readings a second came through in place of 80, at 97 % used. Of the 3.9 processors the database took 2.2 and the recovery Workers with their stand-ins 0.6. The program that carries each byte over a published port took 0.38: the trial now speaks to the database at its own address. The clock rests 0.4 seconds between two rounds and no longer 0.05.
- **Much of the database's time goes into planning.** The product has every statement planned anew each time. Of the time that the statements of the recovery Workers took, 34 of 85 seconds were planning, and 18 of 54 of those of the people. So **people** is measured twice for 10 minutes: as the product is, and then with connections that keep the plan of each statement, for all programs of the trial. The bars b1, b4, b6 and b11 are told for each of the two. The **backup** is measured with the plans kept alone. Everything else is as the product is.
- **Ended instances are no longer among those that are behind** in the proposed form: its index leaves them out. In the product the list keeps the last step of an ended instance until a whole look finds it gone, so they are the oldest of all that are behind.
- **The whole look is played**, which was number 5 of the table above: a page of 500 three times a second for 300 seconds, then a rest of 149, and each row written anew by the product's own statement. Ended instances stay for 5 to 12 minutes by their place, which was number 2. The arithmetic of the trial before had pages of 1,000.
- **Today's list** is asked in **others**, for 5 minutes at most.
- **The row that numbers the recorded actions**: those who do tasks waited 110 ms on average for it in the small part, at 104 actions a second. Each action holds it over four more statements and its commit. In **others** claims go on with nothing beside them, with 1, 4, 16 and 32 connections, 8 seconds each, once as the product is and once with that row taken last, for one statement and the commit. Told are the entries a second and how often and how long PostgreSQL waited for the disk (`pg_stat_io`, object `wal`). With 1 and 16 the same is asked once more with `synchronous_commit = off`, which is a diagnosis and no way to run the product. Before that the same action is sent twice at the same time while somebody else holds the row, in three ways, and what is told and stored has to be the same in both forms. A flag in the surroundings of the program (`TRIAL_TAKES_HEAD_LAST`) decides the form, on this branch alone. None of it has a bar.
- **One plan for all values**: PostgreSQL may take such a plan from the sixth call on where a connection keeps the plans. For each statement the trial tells how many plans were made for its calls, and what the clock asks is explained once with the plan for its values and once with the one for all. The suite `postgresql-recurring-statements.test.ts` tells on this branch which statements of the recovery Workers read more with it, as lines with READING general plan. They do not turn the suite red.
- **Memory**: for each kind of program the most memory of its own that one connection had.
- **The deadlock** of two recovery Workers that enter the same new items, which the log of the last run shows twice, is cured in this version (`2f0707762b`).

The bars stay as they are, and none is added.

### What keeps the large parts from beginning

Only what is wrong with the arrangement: another number of something than there has to be, a part that is cut off or fails, a program that reports an error, a statement without a plan. That less was done than was meant depends on how much the computer can do and on the cold beginning of a short part. Such a part says TOO LITTLE, its times decide no bar, and the large parts begin all the same. The same holds for a large part: where fewer than 9/10 of the readings were stored, the line TOO LITTLE stands there, and its bars are those of another load than was wanted.

### What is expected, and no bar

At 80 readings a second and with plans made anew the programs need about 4.3 processors by the numbers of the small part, so this half will probably say TOO LITTLE. With the plans kept it should be about 3.4. Then the bars for times are still those of a computer used to more than 70 %. What a database on a computer of its own would need is told apart, as PostgreSQL's part of the processors.

## The trial after that, written on 2 January 2027 before its first run

Run 53279162327 had a small part that did everything and was stopped by two lines of one kind: claims of free tasks refused, "hostingProcessInstanceId must be nonempty well-formed Unicode". The cause was the trial. Its part with the recorded actions claimed all free tasks but 25 and gave none back. The part after it asked for 183 and handed in no identity at all for 158 of them, and the last part found none free and did so for all 115. The product refused them before it stored anything, as it should. What this trial changes:

- **Recorded actions give their tasks back.** Each lane claims a task, releases it and goes on, so that the tasks go round, each step lasts its 8 seconds in the small part too, and nobody holds one at the end, which the trial counts after each step. An entry is now a claim or a release, each of which takes the one row in the same way. Both are told with their times.
- **A slow disk** is played by PostgreSQL itself, with 1, 4 and 16 connections in both ways: with `commit_siblings = 0` every commit waits `commit_delay`, here 5 ms, while it holds the lock for writing the log, and only then writes. A real slow disk differs in one thing: whoever commits during those 5 ms is still taken along, and there would be taken along only by the next writing. Entries that hold the one row until they are committed cannot come together there, so the two are the same as long as the log says "for 1.00 entries at a time". Where it says clearly more, the number is too good and does not count.
- **A part begins with an empty queue.** Before each part the recovery Workers read what the part before has left, with nothing beside them, for at most 180 seconds (40 in the small part). The trial says with how many due and owed the part begins. What ended in an earlier part the Workers of a later one are now told.
- **The part with 100,000 owed readings comes last** in **others**, and the small part has the same order.

What each part leaves for the next one, read through once in this order:

| Part | Leaves | What makes that harmless |
|---|---|---|
| people, twice, and backup | instances to be read; 5 tasks a second that somebody has now; the front of the list is further on; ended instances that the list still shows | the queue is emptied; each part asks anew which tasks are free and has at least six times as many as it claims; in all parts together the front stays below 3/10 of the list, which is checked; ended ones stay, as they would for minutes |
| same | nothing | it only reads |
| crowd | one open instance with 1,000 tasks, 50 to 1,000 of them claimed | all in one group, where 980 of them stand back behind the tasks of others; whatever is read of it later has a single task |
| starts | the look at the engine's list stood still for ten minutes | a new one is stored before its load ends |
| actions | six claimed tasks, and two rows in the record for each round of a task | all others are free again, which is counted; the three tables are cleared up; nobody is owed a reading for a claim |
| today | what people leaves | as there |
| owed | up to 100,000 owed readings in the large part | nothing comes after it there; in the small part 1,500, which are read first |
| outage | most instances due | it is the last one |

The bars stay as they are, and none is added.

## The trial after that, written on 2 January 2027 before its first run

Run 53281455981 had a small part with everything in it, and two lines kept the large jobs from beginning for the third time. Both are explained:

- **"1 of 973 were refused: Query read timeout"** with a disk that takes 5 ms longer is an answer about the product and no reason to hold anything back.
- **"10500 instances are due, and not 12000"** was the trial's fault. The part "owed" completes a task of the last 1,500 instances, and the Workers read them afterwards. But the stand-in's list never showed that step. So these instances stood there as read ahead of the list, and the step that "outage" then told of them was the one that had been read already. Exactly those 1,500 were missing. Now the list shows the step after "owed".
- One or two instances also stayed due before every part, and each pause between two parts lasted its whole 40 seconds for them. One is the large instance of "crowd", whose reading the list never showed. The other probably comes from the played whole look, which reads the marks of a page and writes them back: a step in between was lost with that. Now all that the engine's list tells is written one after the other, the list shows what was read of "crowd", a pause ends after 15 seconds without a change, and the trial names what stays due.

### What keeps a large job from beginning

Only what would make its numbers worthless: a step that did not run at all, books that do not agree, or a program that ended by itself. Each such line says UNEXPECTED with its part, and holds back only the large job that has the same part. What goes wrong in the fill, or between the pages and the whole list, holds back all four. Everything else is told as RESULT, which is an answer, or as TOO LITTLE, which takes its bars the right to decide.

| What the trial checks | UNEXPECTED, holds back | RESULT | TOO LITTLE |
|---|---|---|---|
| The fill is counted by the program under test | another number of anything | | |
| A part | cut off or failed | | |
| The pause before a part | | | the part says with how many due and owed it begins |
| PostgreSQL counts the statements | | not there | |
| Looks of the people, of the clock and both forms compared | none at all | single ones that failed, a plan that is not told, anything that a list reports | fewer looks than meant |
| First pages | one is empty although the person has tasks | | |
| Recovery Workers | one ended by itself, or they read nothing | more than 1 of 100 failures, one that had to be stopped | fewer than 9/10 of the readings |
| People who do tasks | the program ended by itself, or nothing was done or claimed | single failures | fewer than 9/10 of the tasks, the free tasks ran out |
| Claims of free tasks | all refused | some refused | |
| The whole look that confirms instances at rest | wrote nothing | | |
| The front of the list | | | it came to the instances that are read anywhere |
| same: the pages and the whole list | differ in any field | | |
| crowd | no claim came through | what the reading reports | |
| starts | none measured, another number of lost records, another number of old instances than the stored rows have | | fewer starts than meant |
| today | no look was told | its looks are cut off | |
| owed | nobody is owed a reading | | another number than meant |
| outage | nothing is due | looks that fail (bar o1) | fewer are due than meant |
| The recorded actions in both forms | the two told or stored something else, or all refused | some refused, a task that did not become free again | |

### What is no longer there

The part with the recorded actions has its answer and runs in no job any more; `list-pages.measure.ts actions …` still measures it. The platform tests of this branch get the product's own `verify.yml` back before they run, since one of them reads it (`.github/verify-of-the-product.txt` is its copy).

The bars stay as they are, and none is added.
