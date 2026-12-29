# Recovery runtime

`@bpmn-lean/platform-recovery-runtime` owns generic Product 2 PostgreSQL lease mechanics, the pager over a family's candidates and the bounded process-local loop that drives one caller-owned recovery family. It owns no domain population, payload, table, gateway, public HTTP fact, or application lifecycle.

A module describes which of its rows are candidates and the columns that identify them; `RecoveryCandidatePager` alone orders and limits them. Each page continues after the family's previous one and wraps at the end, because a member may stay a candidate for good and a page that always began at the lowest key would never reach those behind it. A loop accepts no other list of keys: the page type can only come from the pager. A row whose key cannot be read, is longer than a lease key may be, or begins with the byte reserved for such rows takes its turn under the digest of that key: the loop records it as permanently failed (`unrecoverableKey`) without calling the handler, and the rest of its family is served.

Claims and retry eligibility use the PostgreSQL database clock. The loop claims one item at a time, when a place for its attempt is free, and that claim commits before its handler runs. The attempt's deadline never lies beyond its lease, which the loop measures on its own clock from before the claim. A handler may use its lease-bound `applyWhileOwned` context method to commit a database-only pre-dispatch transition while retaining the exact lease unchanged, perform external work after that transaction closes, and return a completion callback for the separately fenced final transition and lease deletion. A stale token invokes neither callback. An item decided elsewhere leaves its lease row behind; the family's next claims delete such rows once they have been due, or their lease has been over, for a day, while a permanently failed row stays as evidence. Handler deadlines bound what the loop awaits and may signal cooperative cancellation to the handler; they do not promise cancellation of PostgreSQL work or an already dispatched external operation. An `applyWhileOwned` transaction still under way at the deadline keeps the lease's row locked, so the loop writes no retry then: it goes on with other items, and this one is taken again once its lease has run out. After the deadline `applyWhileOwned` begins no transaction and answers that the lease is lost.

A module whose recovery uses its server's own transitions gives its repository `leaseFencedDatabase`: every transaction then proves the lease first and throws `RecoveryLeaseLostError` once it is lost. A handler that could not decide its item returns `Undecided`, with what it has to write as `apply`: the loop alone computes the delay, which doubles with every attempt. Completing the lease of an item that stays a candidate would instead delete the attempt count and poll the item without pause. A handler asks an engine through `answerWithinAttempt`, so that a silent one leaves time to record that no answer came. It passes the end of that wait on with every request that changes something, since the abandoned call goes on and would otherwise send it after a later attempt settled the item.

Every outcome names its `cause`: the error the handler caught, or `null` where it caught none, so that a handler that answers an error with an outcome cannot lose it unseen. The loop gives each cause, what a handler throws and each failed write of an outcome to `reportFailure`, whose own failure changes nothing, and stores none of them.

`recoverAtStart` serves the local mode, which has no Worker: it takes every open item one step at the platform's start, all at once and within a bounded wait, and reports each failure by itself; `readableItems` does the same for a stored identity that cannot be read. A SQLite repository selects such an identity as bytes and reads it through `withExactTexts`, because SQLite's own text turns a damaged one into another name instead of failing.

`OpenRegistrations` also serves the local mode: it gives a work or incident list the registrations it has to cover and, above the ceiling, asks some of them whether they have ended ([rule](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#registrations-that-count-toward-the-ceiling)).

The continuous polling API requires an observer and reports every bounded run, with the first error behind its `errors`, before sleeping or starting another batch. Observer failures propagate to the application supervisor so permanent failures, lease loss, and infrastructure errors cannot disappear inside a silent loop.

The default package test is database-free. Run the explicit PostgreSQL 18 witness through the repository wrapper:

```sh
./scripts/with-postgresql-18.sh ./scripts/pnpm.sh --filter @bpmn-lean/platform-recovery-runtime test:postgresql
```

The caller owns PostgreSQL runtime lifecycle and application polling lifecycle.
