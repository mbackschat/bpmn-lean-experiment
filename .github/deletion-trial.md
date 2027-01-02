# Trial: clearing a million ended instances beside 300 new ones a minute

Written before the first run, on a branch that is never merged. The question: does one recovery Worker clear as many ended instances as 300 a minute bring, and what does everything beside it lose?

**What is copied.** The sample job step runs the repository's invoice model (`packages/bpmn-source/test/fixtures/business-public-delivery/invoice-rework.bpmn`, row PC-DELIVERY-01: review, a service that validates, a decision, rework, finalize) over a real Temporal, a real PostgreSQL and the product's own server and recovery Worker. It runs once straight, with two tasks, and once with one rework, with three. The rows that the product itself wrote for the second are copied, each under names of its own; the rows of both are printed by table. No number of rows is assumed.

**What the trial adds to the schema**, as the design has it: the end and the decision on the registration, the note's day, the marks (one row for each 1,000 entries), the count of deleted instances by version, an index for the oldest ended ones, three indexes by instance, and cleaning up after 1 % of changed rows on every table that loses rows.

**What runs beside it.** 300 instances a minute, written by the transactions in which the product writes one, both registrations under the lock on the head of their list; 30 steps a second of 50,000 open instances, told, read and stored by the product's own code; both lists every two seconds; the lists of the recovery Worker every second.

**The parts** of each large job: three minutes to warm up, 5 minutes with nothing cleared, 10 minutes at 5 instances a second, 30 minutes at full speed. Not the whole million goes in that time: it is the stock out of which is cleared. One job has one clearing Worker and one has two. The small job tries everything in minutes with 20,000; the large ones begin only if it came to its end. The program counts every table itself, lets the product's lists and the deciding statement confirm the fill, and clears one instance whole before it measures; otherwise it says that the fill is wrong. If the disk holds less than a million, it fills what fits and says how many.

| Bar | Holds when | If it falls |
|---|---|---|
| One Worker at full speed, 30 minutes | at least 5 instances a second with all their rows; 10 is room to spare | each input has to be stored once instead of twice before clearing is built, or clearing needs several Workers from the start |
| Two Workers | at least 1.5 times what one clears; the program checks 7.5 a second, the comparison is made by hand from both jobs | more Workers do not help: the marks, the count by version or the heads of the lists hold them up, and have to be written apart |
| The pace that is needed | at least 4.9 of 5 instances a second | as the first |
| Both lists | 95 % within 1.5 times of before or 50 ms more, none above 5 s | clearing gets a pace of its own, or smaller transactions |
| A step, from told to stored | 95 % within 1.5 times of before or 250 ms more, and 97 % of all stored | the same |
| Recording a start | 95 % within twice of before or 50 ms more, none above 1 s, and 99 % of the 300 a minute written | the heads of the lists may not change in the clearing transaction |
| Write-ahead log | clearing an instance makes no more than writing one | archives and replicas would carry more than twice of today; the indexes of the action history are looked at first |
| Dead rows after full speed | at most 5 % in every table, and autovacuum came to each that lost over 2 % | the setting of 1 % does not do, and the tables need one of their own |
| Nothing fails | no error, no lock that timed out, no deadlock | the order of the locks is wrong |
| What was cleared | is counted as deleted and never as lost, each entry has its mark, the note stands empty | the statements are wrong, and no other result counts |

**What it does not show.** The server of the platform and Temporal do not run beside it; the new instances are real rows written in real transactions, but by the trial. The leases of the recovery Worker are left out for the readings. No instance is so long that it needs several transactions. No export and no daily check runs during the clearing. The hour between deciding and clearing is left out. PostgreSQL has the settings of its image, and everything shares one machine of GitHub.
