# The days of history on a real database

This branch is never merged. It runs what `feat/delete-ended-1` needs PostgreSQL 18.4 for, since no developer's computer runs a database. Start it with `workflow_dispatch`; nothing else starts it. The bars were written before the first run.

| Job | Question | Bar |
|---|---|---|
| small, `days` | Does migration 0063 give each version of a database of migration 62 its row, does a recovery Worker read each file once, and does one that the engine cannot read rest for a day? Is what a deployment says stored with its version, also an empty text, a NUL and 2147483647? | exit 0, 4 tests, none skipped |
| small, `days` | How many pages does the question for unread versions read beside 50,000 versions that were read? It is asked several times a second by each Worker | at most 10 pages for each statement |
| small, `worker` | Does the whole recovery Worker ask the engine for three old files exactly three times, also four rounds later? | exit 0, 1 test, none skipped |
| small, `neighbours` and `migrate` | Do the tests beside them still pass with the new table, family and epoch? | exit 0, none skipped |
| suites | Does any other database test of the platform know the former tables or epoch? | exit 0 for `types` and `suites` |

Not asked here: the page in a browser, the showcases, and the guard over recurring statements, which another branch brings and which takes up the new family by itself.
