# Trial 7: the pause between two clearings, and the instance with very many rows

This branch is never merged. It runs commit 4 of the deletion of ended instances with the cures of the two bars that fell with a million in trial 6. Start it with `workflow_dispatch`; nothing else starts it. Everything here was written before the first run. Read the lines that begin with READING and BAR; a job never turns red.

**It measures only these two.** The pace, the dead rows and the steps beside the clearing are not judged: trial 6 told them with a million, and neither cure changes what a transaction does. It fills in 120,000 ended and 5,000 open instances, runs at 20 steps a second, and has the large instance at its full size. No bar is moved.

| What fell in trial 6 | Cause, as found in the code | Cure |
|---|---|---|
| After a lock of 1.5 seconds the shortest pause was 0.01 times as long as what was before it, and had to be as long | The pause between two turns was asked for only when a Worker lists its work. One that had listed it while the turn before was still being stored took the turn at once | The Worker asks for it again under the lease |
| The instance with 400,000 rows was not gone after 12 minutes | The days of the version are joined to the picked instances, and the join answers them the last one first. So the share of the one decided on first went to others, mostly | The program sorts them again |

| Job | Question | Expected |
|---|---|---|
| small, `clearing`, `tables`, `decision` | The tests of the clearing over a real PostgreSQL, two of them new: a Worker that looked for work before the turn of another ended, and the order of the begun ones with three ways to join | exit 0, none skipped |
| small, `turn` | The tests of the turn without a database | exit 0 |
| small, `red pause` | Is it found if the pause is not asked for under the lease? | exit 1, by the test "a Worker that looked for work before the turn of another ended" and no other |
| small, `red order` | Is it found if they are not sorted? | exit 1, by the test "of the instances that are partly cleared the one decided on first is the first" and no other |
| cured | The trial with both cures | the bars below hold |
| uncured | The same trial without the two cures. It shows whether this trial can find the two causes at all | at least one pause by the other Worker is too short, and the large instance is not gone. If one of them does not show, the trial says nothing of that cure, and only the tests do |

| Part | Seconds | Workers that clear |
|---|---|---|
| warming up, counts for nothing | 60 | 0 |
| with faults, as in trial 6: six locks, a Worker that ends itself, one that is halted | 330 | 2 |
| with one lock after the other | 300 | 2 |
| with a large instance | 720 | 2 |

| Bar | Holds when |
|---|---|
| A lock of 1.5 seconds, six times (unchanged) | at least five hold up a clearing transaction, and each pause is at least as long as what was before it, give or take 50 ms |
| The same with one lock after the other for 270 seconds (new) | all but one hold up a transaction, and each pause as above |
| A Worker that ends itself, and one that is halted (unchanged) | the other clears within 45 seconds; the halted one writes nothing more in its turn |
| An instance with 100,000 records, 100,000 steps, 100,000 batches and 50,000 entries of the action history in both records (unchanged) | it is gone after 12 minutes, the others go at 40 a second or more, nothing fails. By calculation it takes 401 transactions, one a second, and without the cure 727 |
| One at a time | no two transactions of deciding or clearing overlap, in any part |
| Nothing lost | nothing that was cleared is counted as lost |

While the large instance goes, a line every 30 seconds tells how many of its rows are left in five tables. By calculation about 1,000 go with each transaction, and without the cure about 550.
