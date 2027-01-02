# The join of the deletion decision with the readings beside silent instances

This branch is never merged. It runs `integrate/next-186`. Start it with `workflow_dispatch`; nothing else starts it. What is expected was written before the first run. Read the lines that begin with READING; a job never turns red. The cost of the decision and the trials of both joined branches are not repeated.

| Job | Question | Expected |
|---|---|---|
| small, `plans`, `recurring` | Do the statements that run several times a second pass over the rows that were listed and never tried, and over what waits, also with the parts for a clock that was put back? | exit 0, none skipped |
| small, `leases`, `readings` | Does nothing wait for the hour by which the clock of the database was put back, and does a pause from since then still hold? | exit 0, none skipped |
| small, `decision`, `deleted`, `upgrade` | Do the four database tests pass that failed in the run of the decision? | exit 0, none skipped |
| small, `migrate` | Do all migrations up to 0066 run one after the other? | exit 0 |
| red, `red untried …` | Without the condition on tried rows, do `recurring` and `plans` find that the statement reads the untried ones? | exit 1 each, by their rows read or their index and by nothing else |
| red, `red clock …` | Without the cure of the clock, does the hour hold items up? | exit 1 each, by the tests that name the clock or the instances with an attempt, and by nothing else |
| units | Every test of the platform without a database | exit 0 |
| suites | Every database test | exit 0 for `types` and `suites` |
| types | All projects, then the tests of the pages on a new build | exit 0 for both |
