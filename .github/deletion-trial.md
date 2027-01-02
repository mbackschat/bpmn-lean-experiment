# Trial 4: two recovery Workers delete ended instances beside 300 new ones a minute

This branch is never merged. It runs commit 4 of the deletion of ended instances, whose data is cleared an hour after the decision. Nobody can turn the deletion on yet: the tests and the trial take the `CHECK` away that says so. Start it with `workflow_dispatch`; nothing else starts it. The bars were written before the first run. Trials 2 and 3 (2 January 2027) measured nothing, since their preparation failed: a reserved word as a name, rows that broke a check, and a copied instance that the platform was still reading, which holds every copy back. So the small job now runs every step of the trial once with a thousand instances, goes on after one that fails, and names each. The bars that are new stand in the table below; none of the old ones was changed. Read the lines that begin with READING and BAR; a job never turns red.

| Job | Question | Expected |
|---|---|---|
| small, `tables` | Is every table of the migrated schema cleared with its instance, or named with a reason? Is nothing of a deleted instance left but its note, and every row of the one beside it kept? | exit 0, none skipped |
| small, `clearing` | The hour, the way back, one of a hundred that fails, a cut connection, two Workers, very many rows, Messages, a late entry, the rests, and plans under nine conditions | exit 0, none skipped |
| small, `rehearsal` | Does each of the steps below work at all? It has a thousand instances, so its bars decide nothing | exit 0, and "all steps were done" |
| small, the others | Do the tests beside them pass? | exit 0 each |
| red, `red table` | Is a table found that the clearing leaves out? | exit 1, by the first and the last test of `tables` and no other |
| red, `red alone` | Is it found if a failing instance takes all others back with it? | exit 1, by both tests of one of a hundred and no other |
| red, `red hour` | Is it found if nothing waits for the hour? | exit 1, by the test of the hour and that of the way back. Others may follow, since the data then goes in the very turn that decides, but none by an error of the database |
| red, `red late` | Is it found if a server that hung writes a cleared instance anew? | exit 1, by the test of the server that hung, that of the start that is delivered late and that of whoever acts on a task, and no other |
| red, `red foreign` | Is it found if an entry of another instance goes with one? | exit 1, by the two tests of the decision whose entry names another instance, and no other |
| red, `red column` | Is it found if a table is cleared by the wrong one of two columns with an instance? | exit 1, by the last test of `tables`; the one of the indexes may fail, too |
| units, suites | Every other test, with and without a database, and all types | exit 0 each |
| try | The trial with 100,000 ended instances. Its bars decide nothing; it shows that the trial works, and `large` begins only then | exit 0 |
| large | The trial with a million | the bars below |

## The trial

**What is copied.** The product's own server and recovery Worker run the invoice model `invoice-rework.bpmn` over a real Temporal and a real PostgreSQL, once straight and once with a rework. Every row that they wrote for the second is copied under names of its own. The rows lie among those of other instances, as steps of many are written at the same time.

**What runs.** Two processes run the product's own loop over the family `operate.instance-deletion`, with the product's deadlines and its lease. Beside them 300 instances a minute are written, each registration with the product's question before it whether the instance was deleted, 80 steps a second of 50,000 open instances are told, read and stored by the product's code, and both lists and the questions of the recovery Worker are asked.

**What may not go.** Every fifth ended instance is within its days. Before anything is decided, the trial counts its rows in each table and sums a hash over their content, and compares both after all parts. Of the others, a Message names three in fifty: two that Temporal has forgotten, which go with their instance, and one that it still knows, which keeps its instance.

**The steps after the fill,** each told with its number, its name and its time, or as failed with the reason:

1. Count every table, the large instance, the open ones and the Messages.
2. Read both lists.
3. Count the instances whose days are over.
4. Note what has to stay, with its rows and their content.
5. Decide on one instance without a Message, and clear it. Then the same with one whose Message Temporal forgot, and with one whose Message it still knows, which has to be held back by `messageKept`. Where one is held back for another reason, the reason and everything that the decision looks at are told.
6. Decide on the stock.
7. The part that warms up, then the part without clearing.
8. Let the stock come due.
9. The part with two Workers, and the verdicts.
10. The part with faults: locks, a Worker that ends itself, a Worker that is halted.
11. Let the large instance come due, and the part with it.
12. Compare every table with what has to be there.
13. The books of the marks, the notes and the lists.

**The hour.** Deciding and clearing at the pace for 30 minutes needs instances that were decided on an hour ago. The trial lets the program decide on them beforehand and then gives them moments an hour back, so that 50 become due in each second. So both steps have as much to do as in an installation with a large stock.

**The parts:** 3 minutes to warm up, 5 minutes with nothing cleared, 30 minutes with two Workers, 7 minutes with faults, 9 minutes with a very large instance.

| Bar | Holds when |
|---|---|
| Filled | exactly a million ended instances, counted table by table by the program |
| Pace | 45 to 50 a second for both Workers together (50.5 allows for the edges of the part), by the count in the database |
| One at a time | no two transactions of deciding or clearing overlap, by the times that the programs note, also with the faults |
| Dead rows, every 30 seconds | at most 5 % in every table with more than 10,000 rows, and in the last ten minutes no more than in the ten before plus 0.5 points |
| A start is recorded | 95 % within twice the time without clearing or 50 ms more, and 99 % of the 300 a minute written |
| A step, from told to stored | 95 % within 1.5 times the time without clearing or 250 ms more, and 97 % of all stored |
| Nothing fails | no error of any statement in the 30 minutes |
| A lock of 1.5 seconds, six times | at least five hold up a clearing transaction, and each pause is at least as long as what was before it, give or take 50 ms |
| A Worker ends in the middle of a clearing transaction | the other clears within 45 seconds |
| A Worker is halted for 50 seconds between two transactions | it writes nothing more in that turn, and the other goes on within 45 seconds |
| An instance with 100,000 records, 100,000 steps and 100,000 batches | it is gone after 9 minutes, the others go at 40 a second or more, nothing fails. The longest transaction is told |
| What had to stay (new) | in each table as many rows as before, with the same content, and no open instance lost a registration or a row of its history |
| Every other one (new) | whole or gone, table by table: not decided on, decided on or new with all its rows, gone with none but its note, kept by a Message with its registrations, its note and the Message alone; all together as many as were filled |
| The books at the end | as many empty notes without a registration as were counted for the version, a mark for every entry, no record lost |

Told without a bar: how long the question takes that each registration of a start asks first, why instances are held back after each part, the size of the note that stays of each instance, the write-ahead log for a cleared instance with everything that follows from it, the time of both lists, and the dead rows three minutes after the end.

**If a bar falls:** the pace or the share of dead rows means a slower pace or a table with a setting of its own, before commit 4 is joined. An overlap, a write in an old turn, a row missing of what had to stay or books that do not agree mean that the program is wrong, and no other result counts. The large instance alone means a smaller share or an index for its batches.

**What it does not show.** The server and Temporal do not run beside the trial, and how long Temporal keeps an ended instance is given and not asked. No Message is sent meanwhile. No export and no daily check of the action history runs. Both Workers, the database and everything beside them share one machine of GitHub with PostgreSQL's settings as its image has them.
