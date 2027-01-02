# The repair of a damaged stored file

This branch is never merged. It runs what `fix/repair-stored-file` needs PostgreSQL 18.7 for, and every test that names what it changes. Start it with `workflow_dispatch`; nothing else starts it. The bars were written before the first run. Read the lines that begin with READING; a job never turns red.

| Job | Question | Bar |
|---|---|---|
| small, `store` | Do both stores refuse damaged bytes, take the right ones in their place, also of three at once, and change nothing for other bytes? | exit 0, none skipped |
| small, `steps`, `records`, `log` | Do the recovery of planned starts and versions, the repairs of the guide and the log keep their answers for a missing or damaged file? | exit 0, none skipped |
| units, suites | Every other test of the platform, without and with a database | exit 0 |
| types | All projects, tests and showcases included, and the tests of the pages | exit 0 for both |
| guide | Do the commands of the backup guide still run as they stand there, with the new section in it? | exit 0 for both |

Not asked here: a page of the table that the disk damaged (`XX001`). PostgreSQL then refuses to read it, so nothing is repaired, and the guide says so.
