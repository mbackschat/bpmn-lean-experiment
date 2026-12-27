# Recovery runtime

`@bpmn-lean/platform-recovery-runtime` owns generic Product 2 PostgreSQL lease mechanics, the pager over a family's candidates and the bounded process-local loop that drives one caller-owned recovery family. It owns no domain population, payload, table, gateway, public HTTP fact, or application lifecycle.

A module describes which of its rows are candidates and the columns that identify them; `RecoveryCandidatePager` alone orders and limits them. Each page continues after the family's previous one and wraps at the end, because a member may stay a candidate for good and a page that always began at the lowest key would never reach those behind it. A loop accepts no other list of keys: the page type can only come from the pager.

Claims and retry eligibility use the PostgreSQL database clock. Claim transactions commit before handlers run. A handler may use its lease-bound `applyWhileOwned` context method to commit a database-only pre-dispatch transition while retaining the exact lease unchanged, perform external work after that transaction closes, and return a completion callback for the separately fenced final transition and lease deletion. A stale token invokes neither callback. Handler deadlines bound what the loop awaits and may signal cooperative cancellation to the handler; they do not promise cancellation of PostgreSQL work or an already dispatched external operation.

A module whose recovery uses its server's own transitions gives its repository `leaseFencedDatabase`: every transaction then proves the lease first and throws `RecoveryLeaseLostError` once it is lost. A handler whose item stays open returns a retry with `recoveryBackoffMs`; completing the lease instead would delete the attempt count and poll the item without pause.

The continuous polling API requires an observer and reports every bounded run before sleeping or starting another batch. Observer failures propagate to the application supervisor so permanent failures, lease loss, and infrastructure errors cannot disappear inside a silent loop.

The default package test is database-free. Run the explicit PostgreSQL 18 witness through the repository wrapper:

```sh
./scripts/with-postgresql-18.sh ./scripts/pnpm.sh --filter @bpmn-lean/platform-recovery-runtime test:postgresql
```

The caller owns PostgreSQL runtime lifecycle and application polling lifecycle.
