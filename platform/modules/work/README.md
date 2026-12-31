# Work module

`@bpmn-lean/platform-work` owns Product 2 human-work registration, discovery, detail, claim, release, completion, and self-audit behavior. It observes engine-published tasks through private locators. Local mode retains no task rows, while shared mode stores only the last reading of each open instance; neither mode treats task rows or host history as semantic truth.

## What you can do

Register confirmed Process instances, assemble the current actor-visible task inbox, inspect legacy or exact-catalog-bound structured detail, claim or release work, validate and submit retry-safe completion, and read the actor's audit trail. Structured forms support Text, Boolean, Integer, Date, Single choice, Multiple choice, multiple resolution actions, and action-dependent input without moving form semantics into Product 1.

Local mode uses the exact SQLite schema. Shared mode uses the caller-owned PostgreSQL runtime and checksum-bound migrations in `migrations/`; its Work state changes and audit-source outbox append commit atomically. `PostgresqlOpenTasks` is this module's part of the [reading of an open instance](../../../docs/BPM-PLATFORM-SHARED-PERSISTENCE-AND-PROJECTION-PROPOSAL.md#readings-of-the-open-instances), and an inbox read takes the last reading of every open instance with the live claims in one PostgreSQL statement, and tells which instances it lacks and how old it is. Explicit PostgreSQL tests remain outside the ordinary database-free package loop.

`WorkCompletionSubmission` alone sends a bound completion and records its outcome. A user's request, the recovery at a local start (`WorkCompletionReconciliationService`) and the shared `work.completion` family (`PostgresqlWorkCompletionRecoveryStep`) all go through it, and [the completion lifecycle](../../../docs/BPM-PLATFORM-HUMAN-WORK-SPEC.md#completion-lifecycle) owns what they may do.

`TaskBusinessKeys` names the [business keys](../../../docs/BPM-PLATFORM-HUMAN-WORK-SPEC.md#business-keys) in a list that is already cut to what the actor sees, with one read for the whole list. For a search it also reads those of the instances that a task's own was reached through, which the engine names from the instance's identity.

## Quick start

```sh
./scripts/pnpm.sh --filter @bpmn-lean/platform-work test

# Explicit shared-mode witness with BPMN_TEST_POSTGRES_URL set
./scripts/pnpm.sh --filter @bpmn-lean/platform-work test:postgresql
```

## Learn more

- [Human-work specification](../../../docs/BPM-PLATFORM-HUMAN-WORK-SPEC.md) owns lifecycle, authorization, retry, and audit behavior.
- [Structured Human Work specification](../../../docs/BPM-PLATFORM-STRUCTURED-HUMAN-WORK-SPEC.md) owns catalog joining, Zod-backed validation, canonical patch computation, and bounded structured form behavior.
- [BPM platform browser walkthrough](../../../docs/BPM-PLATFORM-BROWSER-WALKTHROUGH.md) follows the maintained Work and Operations journeys through the public UI.
- [Architecture](../../../docs/ARCHITECTURE.md#business-modules) owns the module boundary and persistence direction.
- [`implementation-status-owner:BPM-PLATFORM`](../../../docs/BPM-PLATFORM-IMPLEMENTATION-MAP.md) records current Work capability and evidence.
