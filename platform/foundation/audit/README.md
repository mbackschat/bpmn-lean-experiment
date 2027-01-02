# Platform audit foundation

`@bpmn-lean/platform-audit` provides append-only Product 2 audit event construction, storage, and canonical cursor search. An entry is never changed. It is removed only together with its ended instance, when the days of that instance are over and deletion is on, and it leaves its mark: its number and the last day of deletion. It owns infrastructure mechanisms, while authorization and business-event meaning remain with their calling modules.

## What you can do

Persist and page Work or incident-action audit events with exact filters, idempotent source identity, and opaque exclusive cursors. SQLite and PostgreSQL sinks retain each producer-owned source ordinal as a strict contiguous suffix. PostgreSQL reads show the events up to the producer's head at their beginning. They wait up to two seconds for the delivery of those and compare the newest 10,000 entries of producer stream and sink, every entry that they show, and those that the daily check found damaged. What differs, cannot be read, is missing or is not delivered is [marked in its place](../../../docs/BPM-PLATFORM-HUMAN-WORK-SPEC.md#marks-and-completeness). They fail closed where nobody can tell which of the two is right. An entry that neither has is no loss where its mark says that it was deleted. `ActionHistoryCheck` reads and compares every entry of both once a day for the recovery Workers, stores the numbers of the damaged ones, which this package alone reads, and counts the entries through each index by which a look finds them. Each repository can also capture one bounded, source-local snapshot for a hosting Process instance without claiming a shared order across the two audit streams.

## Quick start

```sh
./scripts/pnpm.sh --filter @bpmn-lean/platform-audit test
```

The ordinary package loop is database-free. Run the explicit real PostgreSQL 18 witness only when changing the PostgreSQL adapter or its migration:

```sh
./scripts/with-postgresql-18.sh ./scripts/pnpm.sh --filter @bpmn-lean/platform-audit test:postgresql
```

## Learn more

- [Human-work specification](../../../docs/BPM-PLATFORM-HUMAN-WORK-SPEC.md) owns Work audit behavior.
- [Incident-operations specification](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md) owns incident-action audit behavior.
- [Architecture](../../../docs/ARCHITECTURE.md#foundation-packages) owns the package boundary.
