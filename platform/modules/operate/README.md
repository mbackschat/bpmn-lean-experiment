# Operate module

`@bpmn-lean/platform-operate` owns Product 2 cross-instance discovery, committed-execution projection, incident operations, and exact-definition flow-node metrics. It keeps private engine locators behind the module boundary and never treats platform persistence or Temporal Event History as semantic authority.

## What you can do

Register confirmed Process instances, search them by public identity, inspect committed execution, retry or cancel published incidents, export complete bounded per-instance operator audit, and aggregate version-bound flow-node frequency when the authoritative projection is complete. Completed durations are always `null`: neither engine publication carries a timestamp.

Four Promise-only repository contracts have local SQLite adapters. The Process registry and the incident actions have shared PostgreSQL adapters as well; the committed-execution and flow-node-occurrence projections have none there, because the recovery Workers' reading of an instance is their only PostgreSQL writer. PostgreSQL owns an ordinal-0003 checksum-bound migration for the Process registry, incident actions and source-ordered audit outbox, committed-execution prefix, and flow-node-occurrence prefix. Its adapters use a caller-owned `PostgresqlRuntime`; they never own the pool lifecycle. Projection writes append only a validated suffix; the explicit rebuild, which may replace a complete prefix, exists for SQLite only.

Shared incident-action recovery is one exact action at a time and two-phase. It prepares Product 1 work outside PostgreSQL, but every action-state or outcome/outbox mutation remains inside the supplied lease-completion session; `reserved` and `indeterminate` actions first advance to `submitting`, and the same or a later lease prepares the content-bound Product 1 result, a refusal of which decides only the submission of the lease that moved the action from `reserved`, while leaving its outcome audit pending for the separate incident-audit family.

`PostgresqlOpenIncidents` is this module's part of the [reading of an open instance](../../../docs/BPM-PLATFORM-SHARED-PERSISTENCE-AND-PROJECTION-PROPOSAL.md#readings-of-the-open-instances): it checks the engine's answer outside PostgreSQL, and in the reading's transaction it locks the registration and replaces what is stored of the incidents and waiting steps of that instance. `PostgresqlInstanceHistory` is its other part: it appends to the execution and the occurrences what the same answer has after their stored heads, and notes what keeps a history from going on in `operate_history_faults`, so that it costs the lists nothing. Shared incident list and detail reads prove in one SQL statement that each registration was read or is told as missing, within the age bound, and return the standard projection-freshness headers; local reads retain the same bodies without freshness metadata.

The ordinal-0009 migration adds a constrained redundant current Process status to the append-only committed-execution header. How old a stored history is comes from the readings of the instance and the looks at Temporal's list (`stateConfirmedAtSql`), and the headers hold no time. Shared per-instance execution reads require one aligned E1 and occurrence head that was confirmed at a known time, while shared metrics materialize and validate one exact-definition population cut in one SQL statement. `stateConfirmedAt` decides for the page, the export and the metrics alike which state has such a time; one without it is refused (`requireConfirmedState`), and the metrics leave it out. An old one is answered with its age, and only who calls `requirePermittedAge` refuses it: the export. An instance whose steps cannot be counted does not refuse the metrics: they leave it out and count it in `notYetCounted`. Neither path calls Product 1 from the request.

The [failed-Process increment](../../../docs/BPM-PLATFORM-FAILED-PROCESS-SPEC.md) adds the ordinal-0012 status-constraint migration and schema epoch 12. The SQLite repository and PostgreSQL recovery preserve exact failure bytes. Closed execution caching requires complete healthy E1 and an aligned occurrence head with no open occurrence; closed registration alone supplies no metrics. A matching closure records a definite rejected result, including `failed`, for the first submission of an incident action, and an unknown outcome after an uncertain one, without creating a repair action.

The ordinal-0021 migration adds the reason an instance stopped for without a BPMN end, redundantly to its stored state, so that recovery stops reading it and the shared execution and metrics reads serve it without an age limit. A closed registration whose stored state is still running and has no reason yet stays unavailable until recovery has read it once more.

The ordinal-0023 migration admits the projection status `endedOutside`, for an instance that was terminated in Temporal and answers no Query any more. The metrics then count what is stored of it ([rules](../../../docs/kernel/semantics/PUBLICATION-AND-OBSERVATION-SEMANTICS-SPEC.md#platform-consumption)). Recovery asks for it again at growing intervals.

The ordinal-0032 migration adds the [stored sums of the step metrics](../../../docs/BPM-PLATFORM-SHARED-PERSISTENCE-AND-PROJECTION-PROPOSAL.md#stored-sums-of-the-step-metrics), so that finished instances cost an answer nothing. Local databases take the same tables with their epoch 9; those of epochs 6 to 8 are upgraded when they are opened. `replaceStepContribution` holds the arithmetic for both stores.

The ordinal-0033 migration stores when an instance is registered, by the database's clock. The metrics need it to tell an instance that is [not counted yet](../../../docs/kernel/semantics/PUBLICATION-AND-OBSERVATION-SEMANTICS-SPEC.md#platform-consumption) from one that recovery cannot read.

The ordinal-0034 migration stores the [gaps](../../../docs/kernel/semantics/PUBLICATION-AND-OBSERVATION-SEMANTICS-SPEC.md#steps-that-can-no-longer-be-reached) of a history, the occurrence status `lost` and how many counted instances have a gap, and has the histories read once more that an earlier Worker had given up for one or because the engine did not know the instance. It also notes on each registration until when its history was read whole (`history_read_at_epoch_ms`), at most ten minutes behind, and nothing once no step can follow, and since when the engine does not know the instance (`unknown_to_engine_since_epoch_ms`), and nothing while it does. Local databases take the same with their epoch 10; those of epochs 6 to 9 are opened in place and keep every row.

The ordinal-0035 migration adds the one row that names [the engine this store belongs to](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#the-engine-of-this-environment). The row's revision lets a look write only over what it read, so of two looks at the same time the slower one never takes a sound Temporal for an older one.

The ordinal-0036 migration adds the [search for instances without a record](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#instances-without-a-record): one row that says for which engine and up to which moment it came through, with the page a round in progress goes on at, and one row for each instance found. Every step writes both in one transaction and only over the revision it read, so a step of another Worker or one before a crash is never counted twice. Local databases take the same with their epoch 12; those of epoch 11 are opened in place and keep every row.

The ordinal-0040 migration lets the search record [what the engine began by itself](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#instances-the-engine-began-by-itself): one row says when its half-minute round comes again, and one row for each deployment without a version here keeps what the engine told of it. That round writes no revision of the search, so neither can make the other's step fail. The table of the engine's numbers belongs to [Definitions](../definitions/README.md). Local databases take the two with their epoch 14; those of epoch 13 are opened in place and keep every row.

The ordinal-0041 migration stores the [releases](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#releasing-them) of instances that the engine does not know: one row for each release with who gave it and against which engine, one row for each instance with what was known of it, and one that says when the engine is asked for it again. The first two are never changed or removed. It adds the execution status `released` and counts the released instances in the stored sums. Local databases take the same with their epoch 15; those of epoch 14 are opened in place and keep every row. That epoch also notes when each history was last read whole and since when the engine does not know an instance, which the shared store has since migration 0034.

The ordinal-0045 migration adds the [wishes for a new reading](../../../docs/BPM-PLATFORM-SHARED-PERSISTENCE-AND-PROJECTION-PROPOSAL.md#instances-somebody-looks-at) of an instance that somebody looks at: one row for each instance with the time of the wish, which `PostgresqlReadingWishes` writes and deletes and the candidate source of recovery reads.

The ordinal-0046 migration adds two indexes over the stored occurrences: one of the open ones, from which a step of recovery goes on, and a unique one over their keys, which refuses an occurrence that starts again after it ended. The rules are in the [suffix projection](../../../docs/BPM-PLATFORM-SHARED-PERSISTENCE-AND-PROJECTION-PROPOSAL.md#suffix-projection). Local databases need neither.

The ordinal-0048 migration adds the table of the business keys, as the local database has one too: the key of a started instance, kept with its registration, and the own key of each instance it calls, kept with the batch of steps that tells of its beginning. There is a row only where there is a key, so recovery makes one statement more for a page with keys and none for any other. `readBusinessKeys` answers the keys of the instances it is asked for, and a row that cannot be read keeps nobody from the others. In local mode, where no recovery Worker reads the steps, `BusinessKeyCollector` reads the keys from them in rounds and stores nothing else.

The ordinal-0050 migration adds the index for the [search by a business key](../../../docs/BPM-PLATFORM-PROCESS-INSTANCE-SEARCH-SPEC.md#searching-by-a-business-key), over the digest of the key. The local table has none. It also adds the column in which [Definitions](../definitions/README.md) keeps the key of a start by a Message.

## Quick start

```sh
./scripts/pnpm.sh --filter @bpmn-lean/platform-operate test
```

The ordinary command is database-free. Run the explicit real-PostgreSQL 18 witness separately:

```sh
./scripts/with-postgresql-18.sh ./scripts/pnpm.sh --filter @bpmn-lean/platform-operate test:postgresql
```

## Learn more

- [Process-instance search specification](../../../docs/BPM-PLATFORM-PROCESS-INSTANCE-SEARCH-SPEC.md) owns discovery and paging.
- [Incident-operations specification](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md) owns authorization, actions, reconciliation, and audit.
- [Committed-execution publication specification](../../../docs/kernel/semantics/PUBLICATION-AND-OBSERVATION-SEMANTICS-SPEC.md) owns history and current-position projection.
- [Flow-node occurrence metrics specification](../../../docs/kernel/semantics/PUBLICATION-AND-OBSERVATION-SEMANTICS-SPEC.md) owns aggregate availability and calculations.
- [Architecture](../../../docs/ARCHITECTURE.md) owns module placement and the [`implementation-status-owner:BPM-PLATFORM`](../../../docs/BPM-PLATFORM-IMPLEMENTATION-MAP.md) owns current coverage.
