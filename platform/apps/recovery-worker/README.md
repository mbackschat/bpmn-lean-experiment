# PostgreSQL recovery worker

This application is the thin shared-mode composition root for the sixteen bounded Product 2 recovery families. It owns one PostgreSQL runtime, one engine-gateway runtime, one lease store, readiness, supervision, and shutdown. Business recovery decisions and candidate identity stay in their owning modules.

The ordinary package loop is database-free:

```sh
./scripts/pnpm.sh --filter @bpmn-lean/platform-recovery-worker test
```

The explicit PostgreSQL 18 witness is separate:

```sh
./scripts/with-postgresql-18.sh ./scripts/pnpm.sh --filter @bpmn-lean/platform-recovery-worker test:postgresql
```

The worker requires `PLATFORM_PROJECTION_REFRESH_AFTER_MS` as the age at which it proactively replaces completed projection generations. Set it below the API's `PLATFORM_PROJECTION_MAX_AGE_MS` so rebuilding starts before readers reach their fail-closed freshness boundary.

The families `operate.replaced-snapshots` and `work.replaced-snapshots` delete the [generations nobody needs any more](../../../docs/BPM-PLATFORM-SHARED-PERSISTENCE-AND-PROJECTION-PROPOSAL.md#generations-that-are-kept). After an upgrade from before migration 0031 they may be busy for a while; each of their runs then says `completed: 1`. A deletion that fails is tried again for ever, and no page or readiness check shows it. If `recoveryFailure` names one of these two families again and again, replaced generations pile up in the database; the lists stay right.

The family `operate.step-statistics` counts the finished instances from before migration 0032 into the [stored sums of the step metrics](../../../docs/BPM-PLATFORM-SHARED-PERSISTENCE-AND-PROJECTION-PROPOSAL.md#stored-sums-of-the-step-metrics) and has nothing to do afterwards. Until it is through, the step metrics of a version with more than 100 uncounted instances are unavailable. A `recoveryFailure` with `storedCorruption` in this family names an instance whose stored history is damaged; the metrics of its version stay unavailable.

Standard output has one JSON line for each batch, with counts only. Standard error says why something failed, with only what the [failure log](../../foundation/failure-log/README.md) may tell of an error:

| `event` | When | Fields |
|---|---|---|
| `recoveryFailure` | a step, or the write of its outcome, met an error; the item goes on as its outcome says | `family`, or `engine` for a read that the engine host failed for any family, `error`, and `repeated` or `others` where earlier ones were not told |
| `recoveryWorkerFailure` | the worker ends, with exit status 1 | `message`, `family` where one family ended it, `error` with its `cause` |

The same `recoveryFailure` of a family has one line in five minutes. A step that waits because the engine answered that it cannot tell has no line.

The worker never migrates, performs a startup population scan, or exposes an HTTP reconciliation path. Apply migrations with `postgresql-migrate` before starting it. [The architecture](../../../docs/ARCHITECTURE.md#applications) owns the application boundary, and [the shared persistence proposal](../../../docs/BPM-PLATFORM-SHARED-PERSISTENCE-AND-PROJECTION-PROPOSAL.md) owns its durability and projection contract.
