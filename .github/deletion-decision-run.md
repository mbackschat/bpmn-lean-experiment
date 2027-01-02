# The decision which ended instances are deleted

This branch is never merged. It runs commit 3 of the deletion of ended instances, which no product path calls yet. Start it with `workflow_dispatch`; nothing else starts it. The bars were written before the first run. Read the lines that begin with READING; a job never turns red.

| Job | Question | Bar |
|---|---|---|
| small, `decision` | Is an instance marked in all three records or in none? Does each of twelve obstacles keep it, without keeping others, and does it go once the obstacle is gone? Do 20,000 instances that are not due cost a decision no rows? | exit 0, 19 tests, none skipped |
| small, `deleted` | Does every reader pass over a deleted instance, also the numbers of the page Incidents, and does no late writer bring it back? | exit 0, none skipped |
| small, `starts`, `release`, `count`, `recurring`, `migrate` | Do the tests beside them pass, with the note of a start, with a released instance that is asked for until an answer came after its 30 days, and with the changed index? | exit 0, none skipped |
| small, `script types`, `cost 3000` | Is the measuring script sound, and does it work in small? | exit 0, all bars met |
| cost | The same beside 1,000,000 ended and 450,000 open instances of 5,000 versions, with 3,000,000 entries of the action history | see below |
| units | Every test of the platform without a database | exit 0 |
| suites | Every database test | exit 0 for `types` and `suites` |
| types | All projects and the tests of the pages | exit 0 for both |

The bars of `cost`, each told as `met` or `MISSED`:

- **Filled:** the program counts what it stored; every number is exact, and half of the ended ones are past their days.
- **Migration 0065:** at most 2 minutes, in which the platform stands still.
- **Turned off:** half of 100 decisions take at most 5 ms.
- **Decided:** 1,000 decisions of 50 one after the other mark exactly 50,000 instances within ten minutes and hold none back.
- **One decision of 50:** 99 of 100 take at most 250 ms. The clearing will take one a second at the most.
- **A start beside it:** 95 of 100 take at most twice as long as without decisions, or 50 ms more.
- **Counts:** the three records agree on every instance, none within its days is marked, and none counts as lost.
- **Nothing due:** at most 2.5 seconds, as each version is looked at once. What it really takes says how often the product may ask.
