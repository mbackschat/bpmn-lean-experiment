# Trial 6: two recovery Workers delete ended instances beside 300 new ones a minute

This branch is never merged. It runs commit 4 of the deletion of ended instances with the corrections of the audit, whose data is cleared an hour after the decision. Nobody can turn the deletion on yet: the tests and the trial take the `CHECK` away that says so. Start it with `workflow_dispatch`; nothing else starts it. The bars were written before the first run. Read the lines that begin with READING and BAR; a job never turns red.

Trial 6 differs from trial 5 in this, written down before it runs:

- **30 and 20 steps a second, and nobody reads today's two lists.** In trial 5 the million used 99 % of four processors at 80 steps and 91 % at 40, both without any clearing, so its steps and its pace say nothing of what the clearing costs. 300 instances a minute make 20 to 30 steps a second, as each instance of the sample has four to six readings. With 50,000 open tasks today's lists take up to ten seconds for a look and 0.7 to 1.2 processors, and new lists will replace them. What the clearing does to those has to be measured with them.
- **Wanted: at most 60 % of the processors without clearing.** Calculated from trial 5: 55 to 66 % at 30 steps and 50 to 61 % at 20. So the range leaves the larger pace open, and the smaller one is there to decide if that is fuller. If both are, a bar of the steps or of the pace that falls says nothing of the clearing here either, and the next trial needs a larger computer.
- **No bar is moved.** The same numbers hold for both paces, and now also the time without waiting for a processor is judged at both.
- **The large instance has a fifth of each transaction for itself.** Until now it shared that with up to fifty ordinary ones that just did not fit in. By calculation its 400,000 rows now take 401 transactions, one a second, and not 729. It still has 12 minutes.
- **The marks are compared with the entries that went, also those of half cleared instances.** Trial 5 told 450 marks more than entries. 50 instances were half cleared at its end, and the trial had left out the nine entries of each, which had gone with their marks.
- **The cure of the deadlocks** between two recovery Workers that enter the same new items is in it. All eleven in trial 5 came from there. With 100,000 instances four of them within four seconds held up the steps of the part with two Workers, of which 95 % were stored within 5.1 seconds; two other parts with as much clearing and load had 0.8.
- **The bar of the dead rows stays at 5 % and is told with what can be reached.** Migration 0067 lets PostgreSQL clean these tables from 1 % on and not from 20, but PostgreSQL looks only once in a minute. At 50 a second two rows of each instance die in `work_processes`, which is 6,000 a minute: 6 % of 100,000 instances and 0.6 % of a million. In `instance_readings`, with its 50,000 rows, the readings alone made 9 to 23 % without any clearing in trial 5, and 24 to 33 % with it. So for each table above 5 % a line tells how much dies in a minute and whether 5 % can hold there at all. Such a table falls all the same.

| Job | Question | Expected |
|---|---|---|
| small, `tables` | Is every table of the migrated schema cleared with its instance, or named with a reason? Is nothing of a deleted instance left but its note, and every row of the one beside it kept? | exit 0, none skipped |
| small, `clearing` | The hour, the way back, one of a hundred that fails, one that cannot even be set aside, the guide's statement after a loss, a cut connection, two Workers, very many rows, Messages, a late entry, the rests, and plans under nine conditions | exit 0, none skipped |
| small, `decision` | What keeps an instance, and the instance with 50,000 entries of the action history | exit 0, none skipped. Its line "the instance with 50,000 entries" tells the pages: at most 5,000 in all statements of the decision together |
| small, `rehearsal` and `migration rehearsal` | Does each of the steps below work at all? They have a thousand instances, so their bars decide nothing | exit 0, and "all steps were done" |
| small, the others | Do the tests beside them pass? | exit 0 each |
| red, `red table` | Is a table found that the clearing leaves out? | exit 1, by the first and the last test of `tables`, each of which names `work_claims`, and no other |
| red, `red alone` | Is it found if a failing instance takes all others back with it? | exit 1, by the three tests that begin with "one of a hundred", and no other |
| red, `red hour` | Is it found if nothing waits for the hour? | exit 1, by the test "an instance goes an hour after the decision" and no other |
| red, `red late` | Is it found if a server that hung writes a cleared instance anew? | exit 1, by four tests: that of the server that hung, that of the start that is delivered late, that of whoever acts on a task and that of the answer to a completion that comes after the deletion, and no other |
| red, `red foreign` | Is it found if an entry of another instance goes with one? | exit 1, by the two tests of the decision whose entry names another instance and by the one with 50,000 entries, at its wrong copy and not at its pages, and no other |
| red, `red column` | Is it found if a table is cleared by the wrong one of two columns with an instance? | exit 1, by the last test of `tables` and no other |
| units, suites, types | Every test without a database, every test with one, and all types. They wait for no other job | exit 0 each |
| try | The trial with 100,000 ended instances. Its bars decide nothing; it shows that the trial works, and `large` begins only then | exit 0 |
| large | The trial with a million | the bars below |
| migration | How long does each statement of migration 0067 take on a million ended instances and a million answered Messages, how much write-ahead log does it write, and which tables does it lock until the end? What does PostgreSQL clean up by itself afterwards, for at least three and at most twenty minutes? It waits for no other job, and tries itself with a thousand first | exit 0 and a line for each of 18 statements. No bar; the README of the migrations gets the numbers |

## The trial

**What is copied.** The product's own server and recovery Worker run the invoice model `invoice-rework.bpmn` over a real Temporal and a real PostgreSQL, once straight and once with a rework. Every row that they wrote for the second is copied under names of its own. The rows lie among those of other instances, as steps of many are written at the same time.

**What runs, each as a program of its own.**

- Two Workers run the product's own loop over the family `operate.instance-deletion`, with the product's deadlines and its lease.
- One program writes 300 instances a minute, each registration with the product's question before it whether the instance was deleted.
- Three recovery Workers run the product's own loop over the family `instances.reading`, with its leases, its shares, four places each and its turn through all open instances. The engine is a stand-in that answers after 60 ms.
- The trial itself tells the steps of 50,000 open instances as the engine's list does, 30 or 20 a second, and watches the processors.

**What may not go.** Every fifth ended instance is within its days. Before anything is decided, the trial counts its rows in each table and sums a hash over their content, and compares both after all parts. Of the others, a Message names three in fifty: two that Temporal has forgotten, which go with their instance, and one that it still knows, which keeps its instance.

**How the time of a step is told.** For each step: how long it waited in the queue, how long it took from being taken to being stored, and the same without waiting for a processor. Each reading has a connection of its own, so that Linux tells how long PostgreSQL's process for it stood ready and got no processor (`/proc/<pid>/schedstat`). That and the waiting of the Worker itself between two statements are taken off. What the Worker waited **while** a statement was under way is told beside it and not taken off, since it may have cost the step nothing. So the time without waiting is rather too long than too short.

**The parts,** in this order:

| Part | Seconds in `large` | Steps a second | Workers that clear |
|---|---|---|---|
| warming up, counts for nothing | 180 | 30 | 0 |
| nothing cleared | 300 | 30 | 0 |
| nothing cleared, fewer steps | 300 | 20 | 0 |
| two Workers | 1,800 | 30 | 2 |
| two Workers, fewer steps | 600 | 20 | 2 |
| with faults: locks, a Worker that ends itself, one that is halted | 420 | 30 | 2 |
| with a large instance | 720 | 30 | 2 |
| nothing cleared any more, fewer steps | 300 | 20 | 0 |
| nothing cleared any more | 300 | 30 | 0 |

After each part the recovery Workers get up to a minute for what is still to be read, and that counts for nothing. Before the first part, and after the stock has come due, the trial waits 12 seconds and cleans up after its own changes.

**The hour.** Deciding and clearing at the pace for 30 minutes needs instances that were decided on an hour ago. The trial lets the program decide on them beforehand and then gives them moments an hour back, so that 50 become due in each second. So both steps have as much to do as in an installation with a large stock.

| Bar | Holds when |
|---|---|
| Filled | exactly a million ended instances, counted table by table by the program |
| Pace | 45 to 50 a second for both Workers together (50.5 allows for the edges of the part), by the count in the database |
| One at a time | no two transactions of deciding or clearing overlap, by the times that the programs note, also with the faults |
| Dead rows, every 30 seconds | at most 5 % in every table with more than 10,000 rows, and in the last ten minutes no more than in the ten before plus 0.5 points |
| A start is recorded | 95 % within twice the time without clearing or 50 ms more, and 99 % of the 300 a minute written |
| A step, from told to stored, at 30 a second (the numbers unchanged) | 95 % within 1.5 times the time without clearing or 250 ms more, and 97 % of all stored |
| The same at 20 a second | the same |
| A step at 30 and at 20 a second, from taken to stored, without waiting for a processor | 95 % within 1.5 times the time without clearing or 250 ms more |
| Nothing fails | no error of any statement in the 30 minutes |
| A lock of 1.5 seconds, six times | at least five hold up a clearing transaction, and each pause is at least as long as what was before it, give or take 50 ms |
| A Worker ends in the middle of a clearing transaction | the other clears within 45 seconds |
| A Worker is halted for 50 seconds between two transactions | it writes nothing more in that turn, and the other goes on within 45 seconds |
| An instance with 100,000 records, 100,000 steps, 100,000 batches and, new, 50,000 entries of the action history in both records | it is gone after 12 minutes, the others go at 40 a second or more, nothing fails. Trial 4 gave 9 minutes for the 300,000 rows without the entries; these are 400,000. The longest transaction is told, and how long the decision took |
| What had to stay | in each table as many rows as before, with the same content, and no open instance lost a registration or a row of its history |
| Every other one | whole or gone, table by table: not decided on, decided on or new with all its rows, gone with none but its note, kept by a Message with its registrations, its note and the Message alone; all together as many as were filled |
| The books at the end | as many empty notes without a registration as were counted for the version, a mark for every entry that went, also those of the large instance and of half cleared ones, no record lost |

**How the three bars of a step are judged.** The time without clearing is the mean of the part before the clearing and the part after it. If these two differ by more than the bar allows, the verdict is CANNOT BE JUDGED, and not HOLDS or FALLS. If more than 60 % of the processors were used already without clearing, the line of the old bar says so; a bar that falls falls all the same.

Told without a bar: the processors that each program, PostgreSQL for each of them and PostgreSQL's own cleaning used in each part; how many processors the clearing costs in all; for each part and each table what PostgreSQL cleaned up by itself and with how much work, and in a line of its own the cleaning of the second records of the entries, which migration 0067 makes come earlier; how long the question takes that each registration of a start asks first; why instances are held back after each part; the size of the note that stays of each instance; the write-ahead log for a cleared instance with everything that follows from it; for each table with more than 5 % dead rows how much dies in a minute; and the dead rows three minutes after the end, in every size of the trial.

**If a bar falls:** the pace or the share of dead rows means a slower pace or a table with a setting of its own, before commit 4 is joined. An overlap, a write in an old turn, a row missing of what had to stay or books that do not agree mean that the program is wrong, and no other result counts. The large instance alone means a smaller share or an index for its batches.

## What can stop a part, and what makes it true

Only the rehearsal outlives a step that fails; `try` and `large` end there, and what they told until then stands.

| Check | What makes it true |
|---|---|
| The sample has both instances, and none of them is still read | `sample.ts` waits up to four minutes until the product has closed, read and copied everything of both, and fails before the trial otherwise |
| As many instances as wanted | 5.3 GB for 100,000 (trial 4), so 53 GB for a million beside some 100 GB that are free; half a minute for 100,000. The fill may take 30 % of the time of the whole |
| Each table has the rows of the template for each instance, and the large one its records and entries | the same statements wrote them as in trial 4; new are the entries, whose numbers begin behind those of all others, and the two heads stand behind them |
| Both lists tell something and lack nothing | the heads of the population are set to what was registered, with the large instance |
| One instance each can be decided on and cleared, and one is kept by its Message | unchanged since trial 4 |
| The time that is left is enough | `try`: 2,070 s of 3,600; `large`: 7,500 s of 14,400, of which the fill may take 4,320 |
| The stock can be decided on | 43,000 of 80,000 in `try`, 198,000 of 800,000 in `large`. The parts decide on 36,000 and 177,000 more at most, so there are enough |
| Each program says that it is ready | it ends before only if it cannot connect or a module is missing. All programs together have at most 75 connections of 97: 15 of the trial itself, 16 of the one that writes, 36 of the three that read and 8 of the two that clear at a time |
| The large instance can be decided on | its entries are copied and name it in both records. The statement has five seconds; the test with 50,000 entries reads some hundred pages |
| A moment to put the large instance first | the earliest of those that are still to go, or an hour ago where none is left |
| The processors can be watched | if not, the line says so and the part stands |
| `large` begins after `try` only if `try` is whole | all steps done, nine parts, each with stored steps of which the waiting for a processor is known for 99 %, something cleared at both paces, a Worker halted, the books agree, and at most 20 failures outside the part with faults. Linux told the waiting on the same computers in trial 5 of the lists |
| The migration can be taken back and comes out the same | the statements that take it back are its own in reverse, and the whole schema is compared before and after. That runs with a thousand instances first, in the small job and again in its own |
| No statement of the migration takes longer than 300 seconds | nothing makes that sure for a million: it is the limit of the product's own tool, kept here on purpose. If one is stopped there, the migration would fail for such an installation too, and that is the result |

**What it does not show.** Nobody reads a list while instances are cleared. The server and Temporal do not run beside the trial, and how long Temporal keeps an ended instance is given and not asked. No Message is sent meanwhile. No export and no daily check of the action history runs. All programs and the database share one machine of GitHub with PostgreSQL's settings as its image has them, but for the log of each cleaning.
