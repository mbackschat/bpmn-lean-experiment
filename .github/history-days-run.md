# The days of history on a real database, after the audit

This branch is never merged. It runs what `feat/delete-ended-1` needs PostgreSQL 18.4 for, since no developer's computer runs a database. Start it with `workflow_dispatch`; nothing else starts it. The bars were written before the first run. Read the lines that begin with READING; a job never turns red.

| Job | Question | Bar |
|---|---|---|
| small, `days` | What the run before asked: migration 0063, one reading of each old file, a day's rest, and what a deployment stores. New: is a version that an old server stored without a record `notRead`, does it get its record once although two Workers add it together, is it then read once, and is nothing asked two rounds later? Does a version whose name a disk damaged get no record under that name, so that the repair of the backup guide still works? | exit 0, 6 tests, none skipped |
| small, `days` | How many pages does the question for unread versions read beside 50,000 that were read? | at most 10 pages for each statement |
| small, `worker` | Does the whole recovery Worker read four old files exactly once, one of them without a record? | exit 0, 1 test, none skipped |
| small, `neighbours`, `repair` and `migrate` | Do the tests beside them pass, among them every repair of the backup guide with the sixth statement? | exit 0, none skipped |
| small, `script types` and `beside 500` | Is the measuring script sound, and does the measurement work in small? | exit 0, all bars met |
| beside | A Worker with its default settings reads 50,000 unread files of 30 steps each, which the program fills and counts itself. How late do the other families come? | see below |
| units | Does any test without a database know the former number of families, notices or sentences? | exit 0 for `units` and `reader` |
| suites | Does any other database test of the platform know the former tables or epoch? | exit 0 for `types` and `suites` |

The bars of `beside`, each told as `met` or `MISSED`:

- **Actions of people:** one action every half second stands in the second record within 2 seconds for 99 of 100, and within 5 seconds always. Five seconds are the longest pause that the families allow themselves for which more than one item waits.
- **Other families:** the same number of families runs as in the quiet minute before, and no family's longest time from round to round is more than 5 seconds longer than there.
- **Reading:** all 50,000 within 30 minutes, each file once, 180 days stored for each, no failure of this family.
- **Missing records:** all 50,000 are added by one statement within 4 seconds, since the Worker's limit of 5 seconds ends it. Without a missing one the look takes at most 1 second.
- **Question of each round:** half of 20 questions beside 50,000 unread versions take at most 250 ms, which is the pause between two rounds.

Nothing answers for the engine but the reader, so what the other families ask of the engine fails at once, before, while and after the reading alike. So this shows how late they come and not how long their own work takes. Not asked here: a page in a browser, the showcases, and a Worker under the load of running instances.
