# The guard of the recurring statements on a busy machine

This branch is never merged. It runs `integrate/next-186` after the database suites found three statements that read more in one run and none in another of the same content. Start it with `workflow_dispatch`; nothing else starts it. What is expected was written before the first run. Read the lines that begin with READING; a job never turns red.

| Job | Question | Expected |
|---|---|---|
| small, `calm …`, `busy …` | Does the guard pass whatever the speed of the machine is? Its second line tells the pages of each statement by the number of items it was given | exit 0 each |
| small, `earlier guard, busy …` | Does the guard from before find the same statements again on a busy machine? | told, no bar: exit 1 at least once would show the cause |
| red, `red untried` | Is a statement without items found that goes through the rows that were never tried? | exit 1, by the statement with `lease.lease_expires_at` and no other |
| red, `red lookup` | Is a lookup of listed items found that goes through all rows of its family? | exit 1, by `recovery:waiting-candidates` and no other |
| suites | Every database test | exit 0 for `types` and `suites` |
