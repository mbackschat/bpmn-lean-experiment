# BPM platform shared persistence and projection proposal

## Status

Lifecycle: owner-approved
Review: approved-with-required-edits

## Current boundary

Owner-approved on 2026-08-16 after independent proposal review and one correction round; implemented, context-cold closure-reviewed, and evidence-closed for Horizon 1 on 2026-08-17. The shared PostgreSQL runtime, checksum migration command through ordinal 0009 and epoch 9, exact artifact storage, all twelve business-repository adapters, both Audit sinks, generic bounded recovery lease kernel, all eleven candidate and lease-fenced recovery families, append-only freshness reads, recovery-worker composition, and shared API composition are implemented with separate database-free and PostgreSQL 18 evidence. Two API replicas share exact definition, source, generated presentation, Human Task catalog, start, Schedule, and Message Start state. Two recovery workers claim disjoint bounded work, reclaim one dead lease, and refuse its stale callback without duplicate or lost facts. API and worker readiness remain independent of 5,000 retained registrations. The gate records the required version, epoch, replica, batch, lease, freshness, and wall-time facts. This proposal selects the focused Product 2 architecture required by Horizon 1 of the owner-approved [Temporal BPMN execution scalability roadmap](TEMPORAL-BPMN-EXECUTION-SCALABILITY-PROPOSAL.md#horizon-1-remove-product-2s-single-node-scale-boundary). It changes no BPMN meaning, semantic profile, Product 1 Workflow behavior, public semantic observation, or capacity claim.

The [failed-Process addendum](BPM-PLATFORM-FAILED-PROCESS-SPEC.md#persistence-and-projection-rules) advanced the catalog to ordinal 0012 and epoch 12; where the catalog ends now, [one constant](../platform/foundation/postgresql-runtime/src/schema-epoch.ts) says. The addendum requires paired complete terminal publication evidence before age-independent reads; closed registration alone is insufficient. The Horizon 1 receipt below retains its original epoch and review boundary.

[ARCHITECTURE.md](ARCHITECTURE.md) owns the implemented deployment shape after this proposal closes. [PLAN.md](PLAN.md) owns sequencing, the [`implementation-status-owner:BPM-PLATFORM`](BPM-PLATFORM-IMPLEMENTATION-MAP.md) owns current absences, and the existing Product 2 specifications retain their business and public API contracts except for the bounded projection-freshness rule selected here.

## Decision

Use one shared PostgreSQL 18 database as the first production persistence boundary for every Product 2 repository and for the exact admitted BPMN source bytes currently owned by `ExactArtifactStore`. Keep the modular monolith and business-module ownership, but add independently scalable API and Product 2 recovery-worker processes over the same database. Replace request-time fleet-wide Temporal Query aggregation with durable, leased background projection work and bounded projection-backed reads.

This is the smallest complete Horizon 1 design because the current admitted definition source is capped at 1 MiB. PostgreSQL `bytea` can keep those exact source bytes in the same transactional system as their metadata, so Horizon 1 needs no object store, distributed transaction, dual write, or metadata-to-blob repair protocol. Definitions-owned Human Task catalogs and generated-DI sidecars remain closed Definitions records with their existing canonical-byte and digest checks rather than becoming generic artifact-store values. A separate object store becomes justified only when measured artifact volume, artifact size, transfer cost, or lifecycle isolation exceeds this bounded admitted-source use case.

The shared database removes the current node-local application boundary. It does not claim unlimited database write scale, database high availability, or production capacity. Product 1 Workflow-chain bounds and distributed capacity evidence remain Horizons 2 and 3.

## Required, optional, and excluded

Required:

- PostgreSQL major version 18 with the latest supported patch release in production;
- one logical database shared by every Product 2 API and recovery-worker replica;
- asynchronous repository ports, with PostgreSQL and local SQLite implementations of the same closed business capabilities;
- exact admitted BPMN source artifacts stored as verified immutable `bytea` rows in that database;
- durable domain-owned pending work, bounded leases, idempotent application, and safe worker replacement;
- suffix-only committed-execution and occurrence projection during ordinary operation;
- projection-backed Work, incident, metrics, and per-instance execution reads with one explicit bounded-freshness contract;
- no whole-population reconciliation during API startup;
- concurrent correctness evidence with at least two API replicas and two recovery-worker replicas.

Optional after measurements:

- read replicas for explicitly lag-tolerant queries;
- table partitioning, connection pooling through an external pooler, or separate worker pools by projection family;
- change-driven Product 1 publication that reduces polling without changing semantic authority;
- moving immutable artifacts behind the existing artifact-store port when the reopen condition below is met.

Excluded:

- an ORM, generic repository framework, event bus, service mesh, or microservice split;
- cross-database transactions, dual writes, local-file sharing, or SQLite on a network filesystem;
- using Temporal Visibility, Event History, Search Attributes, database order, or wall-clock order to reconstruct BPMN facts;
- returning an unlabelled stale snapshot;
- read-replica use for claims, commands, lifecycle state, leases, freshness decisions, or any read requiring current completeness;
- importing the current local SQLite data into the first shared pre-release deployment;
- performance or capacity claims before representative distributed evidence.

## Deployment shape

```text
browser or API client
          |
          v
  two or more API replicas --------------+
          |                               |
          v                               v
  shared PostgreSQL 18 <---------- two or more Product 2 recovery workers
          ^                               |
          |                               v
          +---------------------- Product 1 public Query and command gateways
                                          |
                                          v
                                      Temporal
```

`platform/apps/server` remains the stateless HTTP composition root. A new `platform/apps/recovery-worker` composition root runs Product 2 repair, outbox, and projection loops. It is not a Temporal Workflow or Activity Worker and belongs under `platform/apps`, not `platform/workers`. Business services remain in their current modules; neither composition root owns a business rule.

Two explicit storage modes remain:

- `local`: one development or focused-test server using the existing SQLite and filesystem implementations, with no horizontal claim;
- `shared`: API replicas and recovery workers using PostgreSQL only.

There is no hybrid mode. One deployment may not combine PostgreSQL metadata with local artifacts, mix SQLite and PostgreSQL repositories, or let one replica run startup repair while another uses background repair.

## Shared persistence contract

### Repository ownership

The PostgreSQL implementation replaces all twelve SQLite repository owners without combining their domain contracts:

| Domain | Shared repository responsibilities |
|---|---|
| Definitions | definitions and version allocation, canonical Human Task catalogs, generated-DI sidecars, Schedules, Message Start publications, and confirmed Process registrations |
| Operate | Process-instance search, incident actions, committed-execution projection, and flow-node-occurrence projection |
| Work | Process registrations, observations, claims, structured completion bindings, actions, and the Work audit outbox |
| Audit | Work audit events and incident-action audit events as two separately ordered streams |
| Artifact store | exact admitted BPMN source bytes addressed by lowercase SHA-256 |

Module repositories remain the owners of table meaning and domain invariants. A narrow Product 2 PostgreSQL runtime owns the bounded connection pools, transaction callback, cancellation and deadline propagation, database-clock access for leases, and clean lifecycle. It owns no domain table, query, migration, or projection meaning. Business modules do not import a concrete driver outside their PostgreSQL adapters.

All repository capabilities become asynchronous. The SQLite implementations adapt to the same Promise-returning ports rather than preserving a second synchronous service path. The pre-release change replaces every producer, consumer, fake, and test atomically.

### Exact stored values

Canonical JSON that participates in equality, content binding, audit integrity, or export remains canonical UTF-8 bytes or text. It is not stored only as `jsonb`, because `jsonb` does not preserve the original canonical byte representation. Indexed identity and filter fields use typed columns beside the canonical value.

Private insertion and projection cursors may use PostgreSQL `bigint`, but adapters reject values outside the existing non-negative JavaScript-safe integer domain before they reach current TypeScript contracts. Database sequence or row order never becomes semantic or cross-stream causal order.

### Definition artifacts

The shared artifact table replaces only the current `ExactArtifactStore` and has one admitted BPMN source row per verified digest with at least `sha256`, `byte_length`, and `bytes`. `put` snapshots and hashes caller bytes before SQL. Insertion never replaces an existing row whose bytes fit its digest. An existing row is read and compared exactly, preserving the current `stored`, `already-present`, digest-mismatch, and conflict distinctions. One whose bytes do not fit their own digest is damaged: the bytes of this `put`, which do fit it, take its place, and the answer is `repaired`. `get` returns a detached byte array and rechecks length and SHA-256 before returning it across the trust boundary.

The immutable Human Task catalog remains a canonical JSON value in the Definitions repository under exact `{processId, version, sourceSha256, semanticProfile}` identity. The generated-DI sidecar remains a Definitions-owned record under exact `{schemaEpoch, sourceSha256, effectiveGeneratorSha256}` identity and preserves its exact DI UTF-8 bytes, sidecar metadata, digests, insert-or-compare behavior, and corruption refusal. Both move from SQLite tables to corresponding PostgreSQL tables without being widened into the source artifact store. Their existing byte and identity contracts remain authoritative.

Deployment publishes artifact bytes before definition metadata. A foreign key prevents metadata from naming a missing artifact. A metadata failure may leave an unreferenced immutable artifact, which is safe and invisible; deletion and garbage collection remain excluded. No successful definition publication can precede its exact source bytes.

This same-database ordering is the cross-store publication decision: Horizon 1 deliberately has no second durable artifact system. If artifacts later move to object storage, a new proposal must select staged publication, verification, orphan handling, metadata visibility, deletion, and recovery without weakening the current invariant.

### Transactions and concurrency

PostgreSQL `READ COMMITTED` is the default. Each business invariant is enforced through unique or foreign-key constraints, compare-and-set updates, and the narrowest row lock needed by its repository. Definition version allocation locks only the row owning one Process ID; it does not serialize unrelated Processes. Serialization and deadlock failures are retried only by the owning bounded transaction wrapper and never across a Temporal call. A projection-backed response that depends on multiple tables must obtain its population head, coverage, freshness inputs, and selected result rows from one SQL statement and therefore one `READ COMMITTED` statement snapshot. Merely issuing several `SELECT` statements inside one default-isolation transaction is not a coherent read.

One transaction may atomically update domain state and its domain-owned outbox in the same database. Audit delivery remains at-least-once with sink-side unique identities and byte-equality checks, so a lost acknowledgement is harmless. The Work and incident audit streams keep independent source-local order and never acquire a fabricated merged chronology.

No database transaction remains open while compiling BPMN, querying or commanding Temporal, generating presentation, or performing other external work. A service first commits a durable intent or reservation, performs the external operation, then conditionally records the observed outcome. Existing content-bound identity, retry recovery, conflict, indeterminate, and process-closed distinctions remain unchanged.

## Recovery and projection workers

### Claiming work

Each lifecycle or projection family owns its pending rows and state machine. Shared mechanics may claim pending rows in order using `FOR UPDATE SKIP LOCKED`, stamp a database-clock lease expiry and opaque lease token, and commit before external work begins. PostgreSQL documents `SKIP LOCKED` as suitable for queue-like consumers rather than general reads; this proposal uses it only on those pending rows. A batch takes the rows that have been eligible longest, one at a time and each only when its attempt begins, so an item that waits behind others is free for any Worker and its attempts are counted when they are made. No attempt lasts longer than its own lease, measured on the Worker's clock from before the lease was asked for, since another Worker may take the item and settle it afterwards. Every family's candidate page, which the shared recovery runtime makes, continues where the previous page ended and wraps at the end, so a member that stays a candidate, as an open instance does however often it is projected, or a permanently failed one never keeps the members behind it from their turn.

A batch stores the lease rows of its items and reads their order once, at its start, and each claim offers the database only the first few items of that order. The work for a batch therefore grows evenly with its items. The order is a proposal and the claim judges by the row as it is then:

- **An item that becomes due during the batch** is taken in it, behind those due before.
- **An item that another Worker holds, settled or put off meanwhile** is left to the next batch. So two Workers share the items of a round, and neither repeats what the other has just done.
- **A Worker that dies** leaves only the leases of the attempts it had begun, which run out as before. All other items of its batch are free at once. The next Worker repeats such an attempt at once. Where the item had an attempt before that one since it last came through, it waits first, one to two times the length of a lease and later longer, but never more than five minutes, however long the lease is. Part of that is left to chance, also where a date ends the pause, so that items that were lost together do not come back together. So an item that ends every Worker that takes it leaves the others time to go on. No pause goes past a date that the item is needed for, neither this one nor one after a failure: that of a planned start, the next one of a timer that the engine has yet to be told to hold or to start, the next one of a running timer that a version waiting for its registration replaces (after a lost Worker only if that timer has no other date, since each date of a timer that repeats would end the pause anew), and the one on which such a version begins itself. It ends one attempt's time before that date at the latest. An item that ends its Workers gets one attempt earlier by that for each such date and no more, since the lease of that attempt lasts longer than what is left until the date. The family `instances.reading` counts [such attempts itself](#instances-that-could-not-be-read). How many attempts in a row ended so is not stored, so an item that had failed in other ways before, as in an outage of the engine, waits too after one Worker that was killed. Nor can it be told from a Worker that lives and whose writes failed or came too late, which are repeated in the same way.

Every Worker lists what is pending before each batch, so a list costs what is pending and never what is finished: it finds its rows through an index of the pending ones alone. For the histories these are the instances whose last reading left something of it, and the closed ones that the [step metrics](#stored-sums-of-the-step-metrics) do not hold for good or of which a stored status asks for more. An accepted Message start stays on its list until recovery has seen that its instance is confirmed, and a mark that nothing else reads then takes it off. The one-time schedules are an exception, whose list still compares each started one with its instance.

The family of the readings takes no batches. Its places are shared by six lists, and each has its own page and, after a failure, its own pause, so that one that fails or is slow stops its own instances alone:

| List | Its share |
|---|---|
| the instances of which [something new is told](#readings-of-the-open-instances) | comes first and may have every place. Of its claims every other one takes what became due last of its page of up to 1,000, so that it does not wait behind many without an answer, and the others take what has waited longest. Either holds half of the places at most. While the longest waiting get no answers and the latest do, the latest have all places and the longest waiting are asked beside them. A full page of which only instances without an answer are left is given up for the next one, as is one of the two lists below that have full pages: after half a second without any answer, or twice the time that the last answer took, and later each time while none comes, five seconds at most |
| what somebody acted on or [looks at](#instances-somebody-looks-at), and the turn where it did not go on for two seconds | one of four claims |
| what is to be read again after an update, a restored Temporal or a clock that was put back | every other one of the one claim in four for the lists beside the news, and half of the places at most while others are due |
| a [history that is still to be read on](#the-history-in-a-reading) | the other ones of these claims, and a quarter of the places |
| the instances whose last question had no answer, once their pause is over | one at a time, beside the places, and once one of them was answered also the places that nothing else fills |
| [the turn through all instances](#the-turn-through-all-instances) | when nothing else is due |

So at least half of the claims stay with the instances of which something new is told. That is half of the claims and not of the time. Each Worker keeps the shares by itself, over all its places. A question without an answer leaves its place after half a second and goes on; [the guide of the Worker](../platform/apps/recovery-worker/README.md) says how many may then be under way. It counts no longer once two questions that began later were answered. By that order, and not by a time, the Worker tells an engine that is slow for all, which it must not ask more and more, from one that is silent about some instances.

A worker applies an outcome only when the row still carries its lease token and expected state. Lease expiry makes work reclaimable after process loss. A lease row whose item was decided elsewhere is deleted by a later batch of its family, a day after it was due. Duplicate work remains safe through existing content identities, unique constraints, exact stored-result comparisons, and idempotent producer operations. A lease, attempt count, worker identity, cursor, or poll schedule is private infrastructure state and never enters a Product 1 command or public BPMN fact.

Every loop has configured batch size, lease duration, per-item deadline, retry delay, and concurrency. A failed item cannot hold a database transaction or block unrelated rows while waiting for its delay. Poisoned or integrity-failed work becomes an explicit failed state and visible operator signal rather than an infinite hot loop. An item an attempt could not decide without its being poisoned, as an action of an instance the engine no longer knows or a start the engine does not find, keeps its lease row instead of completing it, and the loop doubles its delay with every attempt up to 5 minutes. So does a start, a planned date or a version while the engine is away, and an attempt that throws. No family computes a delay of its own. One whose single item everything else waits for sets a shorter longest delay. The reading of one instance does not, because instances that never answer would then take every place from the others. A planned date is asked for once more ten seconds before it is due, however long its delays have grown. In the Work completion and incident action families, an engine that stays silent for three quarters of an attempt leaves such an item too; in every other family a silent engine ends the attempt at its deadline, and the item waits longer in the same way. Whatever an attempt of any family still has under way at its deadline sends the engine nothing more, [but for a start and the deletion of a Schedule](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#repeated-inputs), so it does not go on beside the next attempt.

### Required families

The recovery-worker composition must own all current autonomous repair rather than leaving any family at API startup:

| Family | Durable responsibility |
|---|---|
| Engine registration | register every stored definition version with the engine, in version order |
| Confirmed registrations | deliver each confirmed Process identity to Operate and Work exactly by its published identity |
| Direct start | resolve a retained start reservation and deliver its confirmed registration without redispatch |
| Schedule | reconcile prepared, created, paused, deleted, accepted, or failed Schedule lifecycle state |
| Message Start | reconcile publication lifecycle and confirmed Process delivery without redispatch |
| Incident action | resolve retained Retry or Cancel actions and deliver their audit outbox |
| Work completion | send every open completion action again under its stored binding and record its outcome ([contract](BPM-PLATFORM-HUMAN-WORK-SPEC.md#completion-lifecycle)) |
| Work audit | deliver pending Work audit events to the Work audit store |
| Incident audit | deliver pending incident-action audit events to the incident audit store |
| Check of the action history | compare every entry of both audit streams in both of their records once a day ([contract](#the-daily-check-of-the-action-history)) |
| Look at the engine's list | read Temporal's list of running instances whole and note which of them changed ([contract](#readings-of-the-open-instances)) |
| Reading of an instance | with one Product 1 observation of a Process, replace what is stored of its open tasks and incidents, and append to its execution and its occurrences what follows their stored heads ([contract](#readings-of-the-open-instances)) |
| Step metrics | count the instances that were stored before the sums were ([contract](#stored-sums-of-the-step-metrics)) |

At its start, an API server checks only configuration, database connectivity, exact schema epoch, and required dependency health. It never scans the Process population. This is not what [`GET /readyz`](../platform/apps/server/README.md#who-watches-the-server) tells of a server that runs: that address asks only whether the database answers, and neither for the epoch nor for the engine. The check at the start of a recovery Worker likewise proves it can claim work and reach required gateways, not that the backlog is empty.

Each audit-producing domain also retains a monotonic private source head. Audit delivery applies a strict contiguous source suffix and advances the corresponding sink head in the same transaction as sink insertion. Work self-audit, incident audit, and operator-audit export perform no delivery work. Their read compares the newest entries of both records through the captured source head, reads from both what it shows, and [marks](BPM-PLATFORM-HUMAN-WORK-SPEC.md#marks-and-completeness) what lags, is gone, differs or cannot be read. Everything else is compared once a day, and every answer says up to where and when, so that none seems more complete than it is (owner, 2027-01-01). Time-bounded projection freshness never weakens this exact audit completeness rule.

An event is delivered a moment after it is stored, by the recovery Worker, so a read that begins between the two waits: it keeps the source head of its first statement and asks for the heads again every 100 ms, for at most two seconds for each stream, which outlasts one delivery that fails at once. No connection is held meanwhile, and a client that leaves or a server that stops ends the wait. The answer has every event through that head and none behind it. The statement for the heads reads the last entry of each table, so that a record that goes on behind its own head is found out before anything is waited for or compared.

**What a look reads does not grow with the history.** Of the newest 10,000 entries it compares totals over blocks of 1,024 ordinals: the number of events, and sums of 64-bit hashes of each event's text and identities, seeded with its ordinal. Such a hash stands in for the bytes and misses an accidental change once in 10^19; whoever could make two contents with the same hash on purpose could as well change both tables, which no comparison finds. Of a block that differs it compares the contents, and whether an entry stands there twice. Where no entry explains the difference the look refuses the comparison. It takes the ordinals of a selection from an index of the sink, those of one instance from an index of the outbox too, and adds those that the daily check found damaged between the first and the last entry of its page, or among the newest. A page that few entries fill reaches to the end of the history and so adds all that the check names, 1,000 at most. From the disk that can take a second where they lie far apart (measured with 1,000 of 13 million for a look that read all of them: 0.9 s, hosted, 2027-01-01). All these it reads from both records by their key and judges one by one. Without a filter the ordinals are a range, so no index can hide one. An index by person or kind of action that lost an entry does hide it from that selection, as if the sink had lost the entry. So does one by instance only if the index of the other record lost it too. The daily check counts for that. That is about 20,000 rows in all, whatever PostgreSQL expects of the tables. Before, every look read both tables whole, 4.4 and 5.7 seconds from disk for 1,050,000 entries (hosted, 2026-12-29 and 2027-01-01), and PostgreSQL ends a statement after five.

**Where one record is of no use, the whole of the other is still read.** What the sink does not have after the wait is read from the source alone: the first 10,000 entries one by one, and of the others, 200,000 in one statement, those on the page and those that PostgreSQL cannot judge by their texts. Where a record as a whole cannot be read or contradicts the other in more than 1,000 of the newest entries, the one that is complete by its own head is shown alone, if it is exactly one, or the longer one if the other is exactly its beginning. Every such look goes through this again. At 1,050,000 entries it took 1.2 to 1.4 seconds from memory with the first record alone, 2.0 to 2.6 with the second alone, 4.4 to 5.1 where the first was the beginning of the second, and 1.3 to 1.4 with 400,000 entries that waited for their copy, (one hosted machine, 2027-01-01). From disk it took 3.8 seconds with the first alone and 7.6 to 8.2 with the first as the beginning of the second. With the second alone it was refused, since one statement passed the five seconds. The five seconds limit one statement, and [30 seconds](../platform/apps/server/src/http-adapter.ts) the whole request.

### The daily check of the action history

A look compares only the newest entries and those it shows, and for months nobody may look, while the backups from before some damage are deleted. So the family `actions.history-check` of the recovery Workers reads and decodes every entry of both records, judges it as a look does, and compares also the instance that the outbox names beside its event, by which the lists find what to read again. One item is one of the two streams. A check is due 24 hours after the one before began, and at once where there was none or the clock was put back behind it.

It reads 1,000 entries at a time and takes at most half of its attempt. `bpmn_platform.action_history_checks` holds how far it has come, what it found, and the result of the last one that ended, which the page Incidents [shows](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#incomplete-histories). `bpmn_platform.action_history_damage` holds the numbers of the damaged and missing entries. Each attempt replaces those of the entries that it read, so one that was repaired is no longer named, and nothing is forgotten of an entry that a check did not reach. Every look counts the named ones, also among the newest entries and in a short history, so that it never calls whole what the page Incidents calls damaged, and reads those again that its page or the newest entries reach. Damage is written to the Worker's log at the end of every check, so it comes again each day, since nothing repairs it. Entries never change, so a check that another Worker carries on tells of the same history. Two Workers never write into one check: the one that took it holds its lease, and stores what it found only in a transaction that proves it still has it. Each stream has a row there from the migration on, as if its first check had begun a day before, so that a check that never begins is late like one that never ends. Nothing is late for a stream without entries. Local mode has no such check.

**A check goes on to the end, whatever it finds,** since what lies behind would otherwise never be compared. It names the first 1,000 damaged or missing entries and counts the others. Where the database refuses to read a part of a record, the check halves it again and again, with at most 100 refusals for 1,000 entries, and counts the entries of what is left as damaged. One page of a table costs about 50 of them. A look [does the same](BPM-PLATFORM-HUMAN-WORK-SPEC.md#marks-and-completeness), so an entry that can be read in no record closes nothing but its own place. The end is the head of the sink: each look judges the entries that wait for their copy by itself, and an entry that the outbox lost with its head counts as damaged. Only where a head is lost or cannot be read, or an entry stands behind one (the key alone tells that, so the last entry need not be readable), nobody knows how far the history goes. The check then ends at once and says that it could not compare.

**In the end it counts the entries through each index by which a look finds them,** eleven in all, and compares that with the key of the table, by which it read each entry before. What an index holds less is missing in every selection that is found by it, and nothing else would ever tell. The counting reads the index from one end to the other, at most 25,000 entries in a statement, and stops and goes on between two of them like the rest of the check. PostgreSQL is made to take the index, since it would rather sort a small table and find everything. An index that the database cannot read, or that is gone or not valid, counts as one that cannot be used, the key as well; the others are then compared with the fullest among them. Where the database refuses to count by an index, its answer does not tell whose fault that is: it names the table too if an index leads behind the end of a sound one, and no file at all for an entry with a damaged header. So the key decides, which leads to every entry. If it was counted to its end, the index is at fault and named. Otherwise only an index that the answer names is, and `result_uncounted_tables` names the table, of which the check has told the damaged entry; building its indexes anew would fail there. `result_index_losses` holds what was found. The counting finds entries that an index lost, and not one that holds them all in a wrong order, as a text index can after the operating system changed its sort order. All columns here but the kind of action are bytes, which no such order concerns, and the kinds are a few words in small and capital letters without accents. PostgreSQL itself warns of such a change.

- **A statement that takes too long is halved.** An index alone tells how many entries it holds only where PostgreSQL has noted that everybody sees a page of the table. After a restore from a backup it has noted nothing until its clean-up ran, and it then reads each entry from the disk. It ends a statement of the counting after half of the time that a statement of the recovery Worker has. The next one then counts half as many entries, in the next attempt if need be, and nothing that was compared or counted is lost. After a quick statement the next one counts twice as many again.
- **A loss is told once two counts in a row have found it.** An entry that somebody puts back during the count stands only in the indexes that are counted after that, which would look like a loss in the others for a day. So where something is lacking, the indexes of that table are counted once more first, and only what both counts found is told.
- **A look counts as concerned by an index as soon as it asks for its first column,** since PostgreSQL can find the entries by it then, and by the key of a table in any case.

### Suffix projection

Ordinary committed-execution and flow-node-occurrence application inserts only the validated suffix and advances the retained head in the same transaction. The [reading of an instance](#the-history-in-a-reading) is their only writer. It must not rebuild an in-memory complete history and delete/reinsert all prior rows. Byte-identical overlap remains idempotent; changed overlap, a page that leaves out revisions, or identity drift fails closed. Revisions that the engine can no longer reach are entered as a gap (`operate_execution_history_gaps`) with the first page after them, in one transaction that reads the stored head again; it also ends the occurrences there for good (status `lost`) and settles the contribution. A step of the execution reads the stored head alone, and that the last stored batch or gap ends there, so that it costs the same however long the instance runs; a step of the occurrences reads the open ones besides, the batches of the execution that come next and the stored contribution. Damage where a history goes on gives it up as `storedCorruption`. Damage before that in the execution is found by whoever reads that part, the page and the export, and by nobody else. Old rows of the occurrences are read only where an instance is counted anew, which finds a damaged text and not a row that is gone. The unique index `operate_flow_node_occurrences_key_idx` refuses what the open steps do not show, a step that starts again after it ended; the steps are then given up as `changedOverlap`. It holds the key as two 64-bit hashes that PostgreSQL computes itself (`hashtextextended` with two seeds), because `md5()` fails where OpenSSL runs in FIPS mode and `sha256()` takes no text. The manual does not describe that function, but PostgreSQL's own hash indexes and hash partitions of texts stand on it. Two different keys of one instance would have to agree in all 128 bits for an instance to be given up although nothing is wrong. No transaction reads a whole history, since PostgreSQL limits how long one may stand idle: what a write needs of it is read before, and the transaction only proves that the stored head is still the same.

An execution that is not whole at the moment, because its producer is ahead, its state is not read yet or it is itself marked as a gap or unavailable, admits no occurrences. A page of occurrences that is ahead of the execution is applied up to the execution's head. Where the stored occurrences reach that head already, the page adds nothing until the execution has gone on. A running instance passes through these states again and again, so they are never read as corruption: nothing is applied, and a later reading goes on, since what is given up is never tried again. The occurrences already stored are judged by their agreement with the execution's stored batches alone, whether the execution is whole or not; stored ones that reach past those batches are corruption, since no writer leaves them.

No full rebuild is built for the shared database. As designed it is an explicit administrative operation for corruption repair or schema migration. It runs outside HTTP requests, requires exclusive ownership of the selected projection, remains bounded by pages and bytes, and atomically swaps or marks the rebuilt image only after the complete replacement validates.

## Projection-backed read contract

Work collection, incidents, flow-node metrics, and per-instance History, Diagram, and export leave their current request-time fleet-wide Temporal Query paths. Recovery workers keep their domain projections current in bounded batches. HTTP reads use only PostgreSQL and retain their existing authorization-first, pagination, response-byte, canonical-export, and unavailable distinctions. Audit reads additionally require exact source-head-to-sink-head coverage as defined above.

Work task detail and every previously unseen claim, release, or completion retain one exact instance-scoped Product 1 task read. This is not fleet-wide fan-out. It preserves the current actor-visible task, current Process-variable, form-compatibility, and structured-form validation contract before any local mutation or completion dispatch. A bounded-age inbox row that is no longer current therefore fails through the existing hidden, conflict, incompatible, or unavailable distinction before claim state changes. Claim and release remain Product 2 repository compare-and-set operations and never become Product 1 commands. Completion and incident action remain the existing content-bound Product 1 commands. Retained exact-action recovery continues to precede a current read exactly where its owning specification already requires it.

This proposal explicitly permits bounded projection age and makes it visible. Every successful projection-backed HTTP response carries these exact decimal headers:

```text
Bpmn-Projection-Observed-After-Epoch-Ms: <non-negative safe integer>
Bpmn-Projection-Now-Epoch-Ms: <non-negative safe integer>
Bpmn-Projection-Max-Age-Ms: <positive safe integer>
```

`observed-after` is the database time at which the state behind that result was confirmed last, the oldest one where it needs several: the time of a reading, or of a later [look at Temporal's list](#readings-of-the-open-instances) that showed the same mark, or of the page of such a look that has the instance. So an instance at rest is as fresh as the last look, however long it rests, and only a silent engine, a list that Temporal does not give or gives late, or a history that is not read to its end lets a page grow old. An instance that the step metrics count as [not read yet](kernel/semantics/PUBLICATION-AND-OBSERVATION-SEMANTICS-SPEC.md#platform-consumption) has no such observation. While it is new it enters with the time of its registration; later it does not enter, since the numbers go on without it and the snapshot says so. Of an instance that is closed without a stored end the reading is deleted, so its time is the noted one of its last reading, which may lie up to ten minutes before that reading. When no Product 1 observation contributes to a result, including a nonempty all-terminal population, it is the database time captured by the same result statement, and from the first registration that such a list [lacks](#instances-registered-after-a-list-was-read) on it is the time of that registration. For the two lists below, that one SQL statement starts from the open registrations, so each of them is either read or [told as missing](#instances-that-could-not-be-read), and it counts the registrations that are gone. The private population head is not returned. **A success may be older than the configured maximum age** (owner, 2027-01-01; before, only the two lists below were): the Work list, the incident list, the page of an instance and the step metrics answer 200 with the last state that was read, however old, and the three headers tell its age. Whoever calls these addresses and needs a present state compares `now` minus `observed-after` with `max-age` and must not take a 200 for one. An export is a success only within the maximum age, since a file is kept without the headers.

`now` is the time of the answer by the same clock of the database. Whoever keeps an answer counts its age on from there and needs no clock that agrees with the server's. The web application does so and [says when what it shows has become too old](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#what-becomes-old-on-an-open-page).

One more header says nothing about a projection: every answer under `/api`, successful or not, carries `Bpmn-Web-Build` where the server serves a web build, so that [an open page can tell that it is older than the server](../platform/apps/server/README.md#a-page-that-is-older-than-the-server).

The Work list and the incident list are never all or nothing, as [PD6](REWRITE-2-PROPOSAL.md#operating-product-2-at-scale-t27t33-t36-t38-t40) demands. Above the maximum age they are answered with their age ([rule](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#how-old-a-list-is)), after an update with what has been read by then, and with damaged rows without the instances these belong to, which are told as unreadable. The three headers stay as they are, so a caller sees by them alone that the age is above the bound. Only where no recovery Worker has read anything yet, neither an instance nor Temporal's list, is such a list unavailable.

For every other endpoint: if one required projection is missing, unavailable or corrupt, the endpoint retains its current fail-closed unavailable result. So does one whose history was never read whole or is not stored whole because a reading broke off, or of whose confirmation no time is known or only one in the future, and an export above the maximum age. The step metrics [leave out](kernel/semantics/PUBLICATION-AND-OBSERVATION-SEMANTICS-SPEC.md#platform-consumption) an instance that was never read whole, has no such time or whose stored steps are not counted, and say so. The page of an instance and the step metrics have no upper limit of their age, since the age is told and hiding a state that is known helps nobody. So the last state of an instance that cannot be read may be shown for days, with its age. Where the statement that was read tells the reason and nothing is damaged, the 503 of the page of an instance, its export and the step metrics says it in one sentence as its `message`, and the web application shows it: for an export how long ago the state was confirmed and how old it may be, that it was not read whole yet, that no instance of a version can be counted, or that a version has more instances than the metrics take. Damage is told to the log alone. The endpoint may enqueue or raise the priority of background work, but the HTTP request never waits for or directly performs a population Query sweep.

### Instances somebody looks at

A look at Temporal's list confirms the page of an instance at rest. Where Temporal does not give that list, or gives it late, only a reading of the instance does, and the turn through all instances can take longer than the maximum age. So a read of the page or its export that finds its instance unavailable, or confirmed longer ago than half of the maximum age, asks the recovery Workers to read it before its turn. This does not change the answer of that read.

- **The wish** is one row for each instance in a table that every server writes and every Worker reads, with the database time of the read. It counts until the instance and its history have been read whole after that time, at most for a minute. Who still looks then wishes anew.
- **The read never waits for it.** Each server writes its wishes beside the answers, one statement at a time, and at most 1,000 instances wait for it. A wish that could not be written is a `serviceFailure` line of the family `readingWish`, and the page asks again.
- **An action needs no wish.** Whoever completed a task, repaired an incident, released a step or cancelled an instance waits for the lists to show it. So the instances of the latest actions that were not read since, about the last hundred of tasks and as many of the others, share the claims of the wishes, in turns with them and the last action first. An older one waits among all that is due.
- **The Workers** look for wishes at each claim that may take one, the oldest wish first and at most 100 at a look. A look that fails is reported and holds up no other claim; the next one follows after a growing pause.
- **An instance whose reading failed** keeps its pause and then waits like the others, so it takes no place from the others that somebody looks at.
- **An instance that one reading does not finish**, as one with a long history, has its next turn after all others that somebody looks at, and never two readings in a row. Where nothing else is due, the Worker pauses before it reads the instance again (250 ms in the shipped setting).
- **No wish** is made for an instance that is closed, released, ended outside the engine or unknown to it, or whose stored history has a gap or is damaged. The page of an instance that has just ended is unavailable until its last steps are read, for which a wish from before its end still counts.
- **Many open pages** share a quarter of the claims. Where they ask for more than that can read, the older wishes are met first and the pages stay old, or unavailable where nothing was read whole yet, for longer.
- The table holds little more than the wishes of the last minute, since each write deletes the ones that count no more, also while no Worker runs.

Local mode needs none of this: there the request itself reads the opened instance from the engine.

### Readings of the open instances

The recovery Workers read an open instance again when something new is told of it, and not in turn with all others. One question to the engine brings its tasks, incidents, held and untaken steps and [what follows the stored part of its history](#the-history-in-a-reading) at once, and one transaction stores them. Each instance therefore has an age of its own, and none waits for another.

| The instance is read | Because |
|---|---|
| as soon as it is registered | nothing is stored of it |
| as soon as the second of its two registrations is there | a start writes them one after the other, and a reading between the two has nothing for one of the lists |
| when Temporal's list shows another [mark](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#the-mark-of-each-step) than the last reading had | it made a step |
| when a whole look at the list does not find it | it may have ended; only the engine's own answer says so, and until then the instance stays |
| after an action that the engine committed for it | [the reading is out of date](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#how-much-a-list-covers) |
| after an action of which nobody knows whether the engine took it | a person waits to learn just that; the lists tell nothing of the action |
| 20 seconds after a reading that found an Activity under way or waiting for its Worker, [later where there are many](#the-turn-through-all-instances) | such a change makes no step |
| at the time that the engine named with the reading, no sooner than the pause above and no later than 60 seconds after the reading | a step begins to wait for the instance's earlier Signals without a step |
| 1 second after an answer of which a part could not be used, the form of a task included, then after twice as long each time, up to 5 minutes | the part may be readable by now; anything else in this table has the instance read without that pause |
| at once while a reading brings the history further, else 5 seconds after it, then after twice as long each time, up to 5 minutes | [the stored history is not yet all that the engine has](#the-history-in-a-reading) |
| in turn, [the longest unread first](#the-turn-through-all-instances) | Temporal's list may lack a step of it without a sign, and nobody would notice an engine without a Worker |
| after another release read it, Temporal was restored from a backup, or the clock of the database was put back | what is stored may be in another form, newer than the engine, or of an unknown age |

**What is due is found by indexes.** A recovery Worker asks for it every quarter of a second in the shipped setting, and an instance at rest costs that question nothing, however many there are; neither does one whose end was read. Nobody has to say that an instance is due. Each reason of the table shows in the row that is written for it anyway, and migration 0056 gives each an index that holds little besides what is due:

| What shows it | Where |
|---|---|
| another mark than was read, no answer yet, a part that could not be used, a time to look again | `due_at_epoch_ms` in `instance_readings`, which PostgreSQL calculates from the row at each write |
| a registration whose part no reading has stored yet | `has_part` in each of the two registrations. A reading marks those alone that it found and locked, so one that comes meanwhile stays due, whoever writes last |
| an action that no reading knew yet | `reading_owed` in the audit event of either module. The first reading that knew the event clears it, however many events came since. The audit itself does not look at it |
| a restored Temporal, a clock that was put back, another release | the time and the schema of the reading |

Statistics of PostgreSQL that are not up to date do not change that: the statement leads it to these indexes whatever it knows of the tables, and the three tables are cleared up and analyzed after 1 % of their rows changed.

What is due by the last row of the table is a list of its own, as after an update it has every open instance. Neither list has the instances that an attempt is under way for or had no result: those wait in their lease, and a third statement finds them there by the index of the leases. Each page of due instances goes on by key where the last one ended, since an instance may stay due for good and must hold up no other.

**The look** at Temporal's list asks no Worker of the engine: 500 instances a page, all pages, then a pause. The pause is four times as long as Temporal took for the pages, so that looks fill a fifth of the time. Where a look and its pause would then take more than 15 seconds, half of the shipped maximum age, the pause ends there, but it is never shorter than the pages took, so that looks fill half of the time at most, nor than `PLATFORM_PROJECTION_REFRESH_AFTER_MS`. An instance whose mark did not change is as fresh as the last look, without a question to the engine. One that the list shows twice with different marks, as in two Runs, is read, since nothing tells which mark is the newer. The list is written after the instance. The longest delay measured for a single step is 871 ms, but Temporal promises no limit. So an instance whose reading the list has not caught up with is not read again at once but after 5 seconds, then after twice as long each time, up to 5 minutes; every other mark has it read at the next poll. Proven is this on Temporal's SQLite visibility store only.

**Each page counts by itself.** It is stored as soon as it is there: an instance with another mark is read at the next poll, and an unchanged one is as fresh as its page. While looks are quick, the one row of the whole look tells that of all, so the row of an instance at rest is written only where it would else count as older than 17 seconds. A page that fails is asked for again. It takes nothing from the pages before it, but those behind it wait, since Temporal tells the place of a page only with the one before. Only a whole look tells that an instance is no longer in the list, and that the list lacks no step any more. An older page never overwrites what a newer one showed, whichever recovery Worker asked for it.

**The pace of the look.** A frontend of Temporal takes 10 questions a second to the lists of one Namespace, with 10 at once at most, unless `frontend.namespaceRPS.visibility` says otherwise (source of Server 1.31.0; the development server takes 100). Searches, counts and the lists of Schedules share that number. A recovery Worker therefore asks at most 3 a second, for its looks and its [instance search](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#instances-without-a-record) together, and the time it waits for its turn does not lengthen the pause. Where Temporal has no room all the same, the Worker asks for the same page again after 1 second, then after 2, then every 4, and such a refusal never has a look begin anew. Otherwise the list is asked by each open Incidents page and by each open page of an instance that is not over, for whoever may read the incidents. A server puts those questions once in ten seconds for all of them, 3 at once, so however many pages are open, it asks at most 3 in ten seconds. The set-up of an engine asks once. So 10 a second are enough for two recovery Workers and several servers (derived). A tool of your own that asks the list counts too.

**A list that is late** would make everything look unchanged. So the platform measures it by the readings that are ahead of it: where the engine told a mark, or an end, and a later look or page still shows the instance as before, the list lacks that step. From the reading that told it first, no instance counts as unchanged any longer, so both lists grow older and say so once the permitted age is over, and one instance after the other is asked. That ends when the list shows the step or a later one of the same instance. A step of another instance proves nothing: Temporal spreads the instances over shards, each with a queue of its own that many tasks leave side by side, and puts a failed write back for up to 3 minutes while others go on (read in the source of Server 1.31.0). After 10 minutes the missing step counts for its own instance alone, since the list may have lost that instance for good.

**What stays unseen** is a step that Temporal's list lacks while no reading is ahead of the list for that instance, as when it goes on by itself, through a Timer or a Message. The instance then counts as unchanged, however fresh the lists say they are. Only [the turn through all instances](#the-turn-through-all-instances) finds that, so it lasts as long as one turn at most: about 2 minutes with 500 open instances, 7.5 with 1,800 and 21 with 5,000. Both lists therefore [tell since when every instance was asked itself](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#how-old-a-list-is). A witness for it would cost the engine's ingress one more Event for each start and each Message, since Temporal's list shows of it nothing that moves.

**The age of a reading** is the time of the last look or page that found it unchanged, or of the reading itself where that is later. In the incident list an instance with an Activity under way, or with a time that its engine named, has the age of its own reading, since no mark tells of either. From a changed mark on the age stands still until the instance is read. A reading of a time to come is from before the clock was put back: nobody knows its age, so its instance counts as not read yet and is read at once. While the engine answers nobody, no reading is younger than the first question that stayed without an answer, however many looks Temporal's list allows. The row `engine_silence` keeps that time, and one instance after the other is asked until one answers. The Work list and the incident list are as old as their oldest reading.

**A reading is stored whole or not at all.** Its transaction locks the two registrations and stores nothing where somebody completed a task or repaired an incident that the answer still has. The instance then stays due. Two Workers never read one instance at the same time, since it is leased, and a reading ends its lease in its own transaction. So the readings come in the order of the leases and not of a clock.

**Nothing has to be cleared.** A reading replaces the one before it, and a look deletes those of the instances that ended and that the list shows no more. It also ends what was owed to an action on an instance that is open no more, as no reading will, for 20,000 events at once; the next look goes on.

**A whole look is stored in parts.** PostgreSQL ends a statement after 5 seconds and a wait for a lock after 2, so no statement and no transaction of a look may grow with the instances, or from some number on no look would ever be stored and every list would grow old. A Worker goes through the stored readings by key, 5,000 at once, compares them with the list itself and writes only what is new, each slice in a transaction of its own. Then it asks, in slices again and holding up nobody, since when the list lacks a step; an index names the instances whose readings are behind, as no other can lack one. What the pages of other Workers learn meanwhile they note in the row of the look; where that look never counts, the note holds for the next one, but for ten minutes only. One short transaction at last says that there was this look. Only then are the readings of ended instances deleted, together, as every server reads its copy of a list anew after that.

**Storing may take several attempts.** With 900,000 open instances it takes 2 seconds at rest and 18 when all have moved on, where no statement took longer than 0.6 seconds and no other Worker waited longer than 0.7 (measured on 2027-01-01). An attempt uses 5. The Worker keeps the pages and goes on with the next part, and a part that fails is stored again; after five failures in a row it begins a new look, whose pages tell at least what is new. Until the look counts, every list is as old as it says, since an unchanged instance is as fresh as the last look that counts. Once the look counts, the next attempts of the same Worker delete and settle what is left before a new look begins. If the Worker ends, or another one stored a look first, what is left of this one is dropped. What its slices told stays, as what its pages told does.

#### The near look at starts and ends

A whole look takes as long as Temporal's list is: with 450,000 open instances about seven and a half minutes (derived from 3 questions a second and 500 instances on a page). Two questions ask in between, each every 5 seconds for the whole platform, only for what is new at the two ends of an instance. Together they take 0.4 of the 3 questions a second that one recovery Worker may send, and a whole look takes so much longer.

- **The ends.** Temporal is asked for the instances that it closed since the last such question or the last whole look began, whichever is later, and for 30 seconds before that, since its list is written behind the instances. Each of them that was not read as ended stands with what is to be read now. The list is believed in nothing else: the engine says itself whether the instance has ended, and only a whole look lets go of it.
- **The starts** that the engine made by itself, which nobody records beforehand, are [looked for](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#instances-the-engine-began-by-itself) as often. Every other start is recorded here before it is sent and read at once.

What the near look misses, and what finds it then:

| Missed | Found by |
|---|---|
| Every step in between, as a step after a Timer, a Message or a service: the instance neither begins nor ends | its page of the next whole look |
| An end that the list shows more than 30 seconds late, as where Temporal repeats a failed entry, after up to 3 minutes | the next whole look, whose list lacks the instance |
| An end where Temporal's clock is more than 30 seconds behind the one of the platform's database | the same |
| An instance that somebody deleted in Temporal: nothing says when it was closed | the same |
| A start of the engine that stands behind the 500 newest of the last two minutes, or that has ended before it was seen | the next round of the search for instances without a record, every ten minutes |

Nothing is missed for a Worker that stood still: the next question begins where the last complete one or the last whole look did, however long ago, and reads as many pages as there are. An instance that somebody reset in Temporal stands there as closed and as running. It is read a few times more while its entry is in the window, each time as running, and nothing else comes of it.

#### The history in a reading

A reading asks for at most 100 batches of the execution and of the occurrences each, after the stored revision. An instance at rest has none, and then nothing of its history is written. What is left of a longer one is read page by page in readings of its own, which hold up neither the lists nor another instance, and the page of the instance is not available until all is there. The steps are read once the execution is whole.

- **An instance that ended** is asked about until its history is stored to the end and then never again. Its page and its export depend on no look, no engine and no clock from then on. Since the lists let go of an ended instance at once, the rest of its history is found by what is stored of it, also after an update or a restore.
- **A history that cannot be continued** stops nothing else. A changed overlap, an answer that contradicts what is stored, or damage in the stored rows is noted for the execution or the steps of that instance (`operate_history_faults`), with the reason and the evidence, and the history is read no further. The tasks and incidents of the same answer are stored all the same and stay current. The Incidents page [counts and names](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#incomplete-histories) these instances.
- **A history that does not get on for now**, as one whose engine tells a part of it as unavailable, is asked for again after pauses that grow from 5 seconds to 5 minutes, and at once when an outage of more than 30 seconds is over.
- **Its age** is that of the reading, unless a reading told more than is stored: then it is the time until which the stored history was all there was, and it stands still until the rest is read.

#### The turn through all instances

While nothing else is due, the recovery Workers read the instances one after the other, the longest unread first, and each 30 seconds after its last reading at the earliest. All Workers together make 4 such readings a second. The row of the looks, `instance_look`, keeps until when the turn has gone, so more Workers make it no faster. Where one reading takes more than 50 ms in the mean, the pace falls, so that the turn never fills more than a fifth of the time. The turn needs no look, so it goes on where Temporal never gives its list. While the engine is silent, or the look or Temporal's list is more than 30 seconds late, the 30 seconds do not count.

| Open instances | One turn takes at 4 readings a second (derived) |
|---|---|
| 500 | about 2 minutes |
| 1,800 | 7.5 minutes |
| 5,000 | about 21 minutes |

Everything else that is due comes first. While it leaves the Workers no pause, each of them still makes one reading of the turn every 2 seconds, and a turn through 5,000 instances then takes about 2.8 hours with one Worker.

Instances with an Activity under way, and those for which their engine named a time, are read every 20 seconds besides. From 1,667 such instances on the pause grows with their number, to a minute with 5,000, so that up to there they take no more than about 83 questions a second. Beyond 5,000 the pause grows no further, and their questions grow with their number again. A limit: the pause does not grow for an instance whose answer stays the same, so 1,000 instances that wait for the Signals of a standing ingress are read 50 times a second for as long as it stands. From about 2,500 on the pause is longer than the 30 seconds of the shipped setting, and the incident list says that a part of it is older than permitted.

#### Limits with many open instances

No number of open instances takes a list away. What grows with it is the time until something shows, and each list says when it is older than permitted.

| What | Limit | What a person notices beyond it |
|---|---|---|
| Open instances | how many one look confirms within the shipped maximum age of 30 seconds (derived): about 21,000 on Temporal's SQLite store at rest, 10,000 on PostgreSQL, and [fewer with a second recovery Worker](#how-many-instances-a-look-confirms). From about 10,000 and 5,000 on, the lists of a healthy platform already say on and off that they are old | every step shows later, since the looks grow with the number, and then the next row |
| A look at Temporal's list | 30 seconds for it, the pause behind it and one page more, the shipped maximum age | instances at rest grow older than permitted before their page comes again, so the lists, pages and step metrics say that they are old, and exports are refused now and then; the recovery Worker [writes a line](../platform/apps/recovery-worker/README.md#what-the-worker-writes) |
| Questions to Temporal's lists | 10 a second for each Namespace and frontend, unless `frontend.namespaceRPS.visibility` says otherwise; [3 of them for each recovery Worker](#readings-of-the-open-instances) | the recovery Worker waits and writes a line; the lists grow older until Temporal has room, and the Incidents page cannot tell meanwhile which steps fail again and again |
| Steps among 5,000 open instances | about 20 a second (measured on 2026-12-31 with four cores): a step then shows after 12 seconds in the median and 26 at the longest on Temporal's SQLite store, 13 and 28 on PostgreSQL. With 10 a second it is 9 and 18, 10 and 20 | the oldest reading was 28 seconds old at 20 a second, so above that the lists begin to say that they are old |
| The first reading of all instances, as after the update that sets the readings aside, or where thousands start at once | none; for 5,000 instances that started within about four minutes (measured on 2026-12-31 with four cores) an instance showed after 38 seconds in the median and 127 at the longest on Temporal's SQLite store, 19 and 48 on PostgreSQL | until then the lists count the instances that they lack, and often say that they are old |
| Steps of many instances at once | what [four readings at a time](../platform/apps/recovery-worker/README.md) and the engine's Workers bring | the lists and pages grow older and say so; an export is refused until its instance is read |
| Instances with an Activity under way | about 2,500, from where each is read less often than every 30 seconds (derived) | the incident list says that a part of it is older than permitted; an incident shows after up to a minute |
| The first reading of a long history | 100 batches at a time | the lists have the instance at once, its page only when all is read |
| A step that Temporal's list lacks without a sign | [one turn through all instances](#the-turn-through-all-instances) | a new task or incident is missing for so long; only the quiet line since when every instance was asked itself says that this can be |
| Open instances of one definition version | 1,000 | the [step metrics](#stored-sums-of-the-step-metrics) of the version are unavailable and say why |
| An open page of a running instance, and open step metrics | not read again by themselves, except a page that got a state older than permitted | with 5,000 open instances they say 8 to 30 seconds after they were opened since when what they show may have changed, with a button that reads them again (derived) |
| Open Incidents pages | none; with 5,000 open instances each reads the list about every 6 to 11 seconds and not every 30, 5 at the soonest, so that it is new before the last answer becomes too old (derived) | nothing: one server reads the list from the database once in about two seconds at most, however many pages ask it |
| Two recovery Workers with one Worker of the engine | [no gain: the second is for failure](../platform/apps/recovery-worker/README.md), and one look confirms fewer instances in time | the lists are no newer, and the engine has more to answer |
| The list itself | Temporal's SQLite visibility store | another store is unproven: its delay may be longer, and then the lists grow old and say so |

##### How many instances a look confirms

How long Temporal takes for a page of 500 decides it. The times of a page are measured on one machine with four cores (2026-12-31): 0.25 seconds on SQLite at rest, 0.46 with 20 steps a second, 0.6 on PostgreSQL at rest. A second run on such a machine needed about half: 0.13 and 0.21 on SQLite, 0.28 and 0.4 on PostgreSQL; its oldest reading at rest was 16 to 18 seconds old. Everything else here is derived, by running the look's own code against a made-up list with these times, 3 questions a second, 0.4 to 0.6 seconds between two attempts, 0.02 to 0.15 for storing a page, and clocks that agree; each number is the worst of these. No installation of more than 5,000 was measured.

| Time of a page | One recovery Worker: at 5,000, a look every | the oldest instance at rest | the list is read | One: within 30 seconds up to about | Two: within 30 seconds up to about |
|---|---|---|---|---|---|
| 0.25 s | 13 s | 18 s | 20 % of the time | 21,000, on and off from 10,000 | 12,000, on and off from 6,000 |
| 0.46 s | 15 s | 22 s | 32 % | 13,000, on and off from 6,000 | 9,000, on and off from 5,000 |
| 0.6 s | 15 s | 23 s | 41 % | 10,000, on and off from 5,000 | 7,000, on and off from 5,000 |

Up to the second number of the last two columns no list says that it is old while everything works. An open page reads a list every 5 seconds at the soonest, so one whose oldest instance is older than about 24 seconds passes the permitted 30 before the next answer. Near the first number that is so for more than half of the time, and the line comes and goes.

The look plans for 30 seconds, whatever `PLATFORM_PROJECTION_MAX_AGE_MS` permits. With 5,000 open instances a permitted age below about 20 seconds therefore has both lists say most of the time that they are old, and pages of instances often.

One lease lets one Worker look at a time, so a second one adds nothing, and each further one makes it worse: at 0.6 seconds three carry about 6,000 instances, and four fewer than 5,000. From about 7,500 instances on, or 4,500 at 0.6 seconds, a look takes more than one attempt, and the two Workers then take turns with looks of their own. Each instance is confirmed by both, but the looks end later, and the list is read for up to 60 % of the time instead of half. What the steps of the engine pay for the reading is not measured.

The maintained test `test:lists:hosted:built` measures the way of a step into the lists with 495 open instances and prints its times. On 2026-12-31 a step showed after 4.7 seconds in the median and 8.8 at the longest, with 20 steps a second too.

### Instances that could not be read

One instance that cannot be read fails neither the Work nor the incident list. Each list delivers it as missing, with a cause and the time of the first failed reading, never as an instance without tasks or incidents.

| What the engine does | The lists | Asked again |
|---|---|---|
| It gives no answer | keep what was read before, with its age; an instance that was never read is `unanswered` | after pauses that double up to 5 minutes; at once when the engine answers for another instance after an outage of more than 30 seconds |
| It does not know the instance | `unknown`, until an operator [releases it](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#instances-temporal-does-not-know) or the engine answers for it | after pauses that double up to 5 minutes |
| The answer for one list cannot be read or stored under its rules | `unreadable` in that list; the other one has its part | as above |
| Its answer ends the recovery Worker or makes its work on the answer fail, twice in a row, or PostgreSQL refuses the values that come of it | `unreadable` in both lists | as above; after a Worker that ended, once its lease ran out |

What is stored can be damaged as well. Such an instance is `unreadable` too, from the moment the damage is there, and its other list goes on. The next reading heals damage in the entries. Damage in the registration stays until somebody [repairs the row](BACKUP-AND-RESTORE-GUIDE.md#if-a-single-record-cannot-be-read), and the log of the recovery Worker names the instance once after each start of the Worker.

A Worker that ended says nothing of what it was at. The next Worker that takes the instance up finds a lease that ran out, and notes one attempt that settled nothing before it asks the engine itself. One such attempt may only have met a Worker that was stopped. From the second in a row on, the next Worker asks nothing at first but leaves the instance alone for a pause that grows, so that such an instance does not end one Worker after the other. The second also makes the instance `unreadable` and writes [one line with its id](../platform/apps/recovery-worker/README.md#what-the-worker-writes). Any answer or silence of the engine that can be stored ends the count. Values that PostgreSQL refused are proof at the first attempt, and the log has the refusal already.

An attempt that failed inside the Worker's own work on the answer counts in the same way: the first can be chance, the second in a row makes the instance `unreadable` and writes [one line with its id](../platform/apps/recovery-worker/README.md#what-the-worker-writes). A database that fails is told apart from it: an error that a statement, the beginning or the end of the transaction threw counts for no instance, so an outage of the database marks nobody. Where such an outage also keeps the Worker from settling its attempt, the lease runs out and counts as that of a Worker that ended: two in a row show the instance as `unreadable` until its next answer.

### Instances registered after a list was read

An instance that is registered by a start, an accepted Message or a [taking up](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#taking-an-instance-up) does not take the lists away. Until its first reading they tell it as missing, with the cause `notReadYet` and the time the list is from. So they do with every open instance after an update that sets the readings aside, and an instance that ended meanwhile is not told.

An instance that somebody acted on after its reading is told as `notReadYet` or `taskCompleted` as well, [beside what is left of that reading](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#how-much-a-list-covers). Each reading keeps the audit heads of both modules from before the engine was asked. The view `committed_instance_actions` of the recovery runtime has the committed actions of both, and a reader compares the two in its own statement, so an action writes nothing into either list for it. It asks for the later actions of each open instance over an index, so neither the actions of the past nor those of other instances cost anything, also where one reading is very old. The reader also marks [each entry that is left of such an instance](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#how-much-a-list-covers).

A task or an incident that is not in a list which lacks somebody may belong to the missing instance, so looking for it is answered with 503 and not with 404. The answer says to try again in a moment. What the list holds can be claimed, released, completed and opened as ever. Local mode asks the engine itself, and nothing here concerns it.

The age budget is a correctness configuration, not a measured service level. Shared mode refuses to start without an explicit value. An implementation may not silently omit the headers, return an older generation, or convert unavailability into a success: the two lists, the page of an instance and the step metrics return an older state and say so, an export returns none.

Work and incident snapshots are replaceable per-Process current images, while committed execution and occurrences are append-only suffix projections. Metrics aggregate only a complete exact-definition population: the stored sums of its finished instances and the retained projections of the others ([contract](#stored-sums-of-the-step-metrics)). Work claim and release remain local Product 2 compare-and-set operations after the exact current-task check. Completion and incident action still use content-bound commands against Product 1, so a Process change after a valid projection snapshot can produce the existing semantic rejection or conflict rather than a false commit.

### Stored sums of the step metrics

An answer of the metrics must not read the history of every instance that ever ran. So the store keeps what each instance adds to its definition version, its contribution, and the sums over the contributions that are final.

| Table (migration 0032) | Holds |
|---|---|
| `operate_step_contributions` | for each instance the revision it was counted at, whether it is final, the reason of a stop, and for each step the open, completed and cancelled runs |
| `operate_step_population_totals` | for each definition version how many final instances it has, how many of them stopped for each reason, and how many have no steps |
| `operate_step_totals` | for each step of a definition version the sums of the three counts over the final instances |
| `operate_process_instances.counted` | whether the sums hold the instance, with an index of those they do not. Since migration 0064 `ended_at_epoch_ms` stands beside it, [the end from which its days count](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#deletion-of-ended-instances) |
| `operate_history_deletion_held_back` | why an ended instance past its days could not be deleted, how often that was found and when it is looked at again. `operate_process_instances.deletion_held` says the same, so that the index of those that are due holds none of them |

A contribution comes from the two stored projections of the instance and from nothing else. It is counted at the revision its steps stand at. The execution may be ahead of them; the instance then counts as still running, as it was at that revision. It is final when the instance has ended or stopped, and all of its steps are stored, or when it was ended outside the engine and can be read no more. An instance with a gap contributes no steps and is counted as such (`with_gap`), final once it has ended or stopped. The transaction that writes a projection replaces the contribution and changes the sums by the difference between the old one and the new one. A page of steps is added to the stored contribution, so whoever changes what is counted deletes the contributions that are not final in a migration, and the family below counts them again. A page that is read twice, a rebuilt history, a reason that arrives after the last step and a gap that is found later therefore need no rules of their own.

One statement reads the sums and every instance that is not final, so an instance that ends meanwhile is in one of the two. At most 1,000 such instances are read; with more, the metrics of the version are unavailable. The steps of each must have been confirmed at the revision of its contribution, by a reading or a later look at Temporal's list, so they also hold for instances at rest. The age of the answer is that of the oldest of them, and where it is above the configured maximum age the answer also [says how many are so old](kernel/semantics/PUBLICATION-AND-OBSERVATION-SEMANTICS-SPEC.md#platform-consumption). An instance whose steps were not read in full, cannot be dated or are stored without a count is one of the 1,000 too. It adds nothing, and the metrics [say how many such instances they leave out](kernel/semantics/PUBLICATION-AND-OBSERVATION-SEMANTICS-SPEC.md#platform-consumption). Where that is so of all, they are unavailable, unless each was registered within the maximum age (`operate_process_instances.registered_at_epoch_ms`, migration 0033). How many finished instances there are is not limited. Damage in the stored history of an instance that is counted already does not show in the metrics.

Instances of one version that end at the same time wait for each other, since they change the same sums. The sums are therefore written last, those of the version before those of its steps, so that the instances wait in one line and two never block each other. A write that waits longer than the lock timeout, or that PostgreSQL ends as a deadlock, is rolled back whole; the recovery loop reports it and tries the instance again, and the Worker goes on. Measurements of the wait, of an answer over 100,000 finished instances and of the time from a start until an instance is counted are printed by the [test of the stored sums](../platform/apps/recovery-worker/test/postgresql/postgresql-step-statistics.test.ts).

The migration creates empty tables. The family `operate.step-statistics` counts the instances without a count, one in each transaction and by one statement of the database, under the lock of the instance. No answer counts an instance itself: the metrics of its version leave out one that is not counted and say so. An instance whose stored steps are damaged fails alone, and the log names it.

Local mode keeps the same three tables in SQLite. There an answer counts at most 100 instances from before the tables. It asks the engine for each instance that is not final, so its limit is 100. An instance that was ended outside the engine and can be read no more is asked for with every answer too, and counts toward that limit.

## Schema and migration contract

The first shared implementation creates one PostgreSQL schema epoch from empty state. Current SQLite and filesystem data are pre-release local data and have no automatic import, dual-write, or compatibility promise. Local mode remains available for demonstrations and focused tests but is not a replica of shared mode.

After the first shared epoch exists, schema changes are forward-only, named, ordered, and checksum-bound. An explicit migration command uses one dedicated database session, acquires one fixed session-level advisory lock before reading the applied prefix, retains that lock across every independently transactional pending migration, and releases it only after the complete command succeeds or the session closes on failure. It verifies the complete applied prefix and checksums, runs one pending transactional migration at a time, and records each migration before beginning the next. API and recovery-worker processes never apply migrations automatically; they fail readiness when the database epoch differs from the exact application-supported epoch. Migration credentials are separate from runtime DML credentials.

Every shared server and recovery worker of an earlier epoch must stop before a migration, because a server checks the epoch only at its start, and a worker otherwise only after something failed ([procedure](../platform/apps/postgresql-migrate/README.md#before-a-migration)).

### Snapshot items an earlier worker failed

Workers before epoch 22 failed the snapshot item of an instance for good over one task or incident Product 2 cannot show, and workers before epoch 26 over an answer they could not read; the list then never completed again. Migrations 0022 and 0026 set the failed rows of `work.snapshot` and `operate.incident-snapshot` aside, so that each of these instances is read again under the present rules. No other family and no other state is touched, and this is no restart command for an administrator. An item fails for good only when its own stored rows are damaged.

The earlier diagnoses stay in `bpmn_platform.recovery_leases` under the two family names with the suffix `.before-epoch-22` or `.before-epoch-26`, as failure code and evidence for each instance. No page shows them and no worker reads or deletes them.

Migration 0052 removes the two families with all their rows but those of the earlier diagnoses, and those of the executions and the steps as well. What these had given up it keeps in `operate_history_faults`. Migration 0026 fails, and the epoch stays 25, while a worker still holds an item of the two families. The command prints only that the migration failed; the reason is in the PostgreSQL server log. Stop the worker, wait until its leases have expired, by default 30 seconds, and run the command again. An earlier worker that holds no item at that moment is not noticed. If it goes on running, it can fail an item by its earlier rules after the migration, and that item stays failed. The operator sees this by a list that stays unavailable, by `permanentlyFailed` in the run reports of the earlier worker, and by a row in state `failed` under `work.snapshot` or `operate.incident-snapshot` itself. Such a row does not tell which worker wrote it. Migration 0052 deletes it with its family, and the instance is then read like every other one.

The implementation may select a maintained MIT-compatible PostgreSQL driver and migration runner only after the repository's ordinary dependency and licence approval. No ORM or generated domain model is needed for this decision.

## Correctness evidence before implementation closure

No load test is required for this increment. Correctness evidence must nevertheless use a real PostgreSQL 18 service and prove:

- two API replicas deploy, list, start, schedule, publish Message Start, retrieve source, retrieve generated presentation, and join Human Task catalogs through the same exact bytes;
- concurrent same-Process version allocation produces a unique order, without gaps but over numbers that only the engine still has, and without blocking unrelated Process IDs;
- two recovery workers claim disjoint bounded work, survive one worker's death after lease acquisition, and complete through lease loss without duplicate facts or lost outcomes;
- response loss after an external Temporal call recovers the current exact result and changed content conflicts;
- Work and incident audit delivery remains idempotent and separately ordered under duplicate delivery;
- audit reads wait up to two seconds for each captured source head to be covered by its sink head, fail unavailable where it is not, and otherwise return every source-local event through that head without request-time delivery;
- execution and occurrence suffixes accept exact overlap, reject changed overlap and undeclared gaps, and never delete an accepted prefix during ordinary reconciliation;
- a new confirmed registration inserted before the aggregate statement snapshot is told by it as not read yet, while insertion after that snapshot belongs to the next read; probes place insertion between every attempted internal read so a multi-statement implementation cannot pass;
- a nonempty all-terminal population that needs no Product 1 observation returns the statement's database time as `observed-after`;
- a list with readings older than the maximum age is answered with that age, a page and step metrics with such a state as well, an export is refused, and none of them triggers request-time Query fan-out;
- a stale Work inbox row cannot create a claim, release, or completion without the retained exact instance-scoped current-task check;
- corruption of artifact bytes, length, canonical JSON, projection identity, cursor, or lease state fails closed;
- API and recovery-worker startup remain bounded with a large retained population because readiness performs no population scan;
- local mode retains its current focused behavioral contract without being presented as horizontal evidence.

The gate records database version, schema epoch, replica counts, worker counts, batch and lease settings, and total wall time. These facts establish distributed correctness only. Throughput, percentile latency, saturation, failover time, and cost remain unclaimed until Horizon 3.

## Feasibility risks and reopen conditions

The largest implementation cost is the synchronous-to-asynchronous repository replacement across every Product 2 service and test fake. Keeping one shared Promise-based port avoids a permanent two-mode service architecture.

The largest operational risk is moving the bottleneck into PostgreSQL. Connection pools, query plans, indexes, lock wait, table growth, projection lag, lease age, and retry rate must be observable from the first shared implementation. Read replicas, partitioning, a pooler, or domain extraction remain measurement-driven follow-ups, not assumptions that this proposal already closes.

The recovery Workers ask the engine in proportion to the steps that the instances make, and besides at most 4 readings a second for all of them in turn. What grows with the number of open instances is each look at Temporal's list. Reopen the ingestion design if measured load or lag prevents the declared freshness bound: that list and its marks only tell which instance to ask, and no fact of an instance is derived from them. The [rewrite proposal](REWRITE-2-PROPOSAL.md) keeps the alternative, a feed of changes in the population ingress.

Reopen this proposal before storing attachments or another unbounded payload in the artifact table, moving artifacts to another durable system, splitting Product 2 across databases, making a read replica authoritative, changing the projection-freshness headers or success rule, exposing a private lease or cursor, merging audit order, or treating PostgreSQL state as semantic authority.

## Source basis

The design is bound to the current repository owners and the approved scalability assessment. PostgreSQL 18 is the current stable major release; its documentation defines [`bytea`](https://www.postgresql.org/docs/18/datatype-binary.html), [transaction isolation](https://www.postgresql.org/docs/18/transaction-iso.html), [`SKIP LOCKED`](https://www.postgresql.org/docs/18/sql-select.html), and [advisory locks](https://www.postgresql.org/docs/18/functions-admin.html). The project uses those standard database mechanisms only at the boundaries described above.

## Owner impact

Implementation changes [ARCHITECTURE.md](ARCHITECTURE.md), the server composition, public projection response contracts, every repository port and adapter named above, and these direct owner boundaries:

- [Human Work task detail and typed form](BPM-PLATFORM-HUMAN-WORK-SPEC.md#task-detail-and-typed-form), [current actor and authorization](BPM-PLATFORM-HUMAN-WORK-SPEC.md#current-actor-and-authorization), [platform audit](BPM-PLATFORM-HUMAN-WORK-SPEC.md#platform-audit), and [persistence and concurrency](BPM-PLATFORM-HUMAN-WORK-SPEC.md#persistence-and-concurrency);
- [structured Human Work ownership](BPM-PLATFORM-STRUCTURED-HUMAN-WORK-SPEC.md#ownership-boundary) and [public contracts](BPM-PLATFORM-STRUCTURED-HUMAN-WORK-SPEC.md#public-contracts);
- [incident current aggregation](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#confirmed-registration-and-current-aggregation), [durable actions](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#durable-action-lifecycle-and-concurrency), and [incident audit](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#platform-audit);
- [committed-execution public contract](kernel/semantics/PUBLICATION-AND-OBSERVATION-SEMANTICS-SPEC.md) and [stable rules](kernel/semantics/PUBLICATION-AND-OBSERVATION-SEMANTICS-SPEC.md);
- [flow-node metrics public contract](kernel/semantics/PUBLICATION-AND-OBSERVATION-SEMANTICS-SPEC.md) and [stable rules](kernel/semantics/PUBLICATION-AND-OBSERVATION-SEMANTICS-SPEC.md);
- [operator-audit snapshot and completeness](BPM-PLATFORM-OPERATOR-HISTORY-AUDIT-EXPORT-SPEC.md#snapshot-completeness-and-resource-contract) and [versioning consequences](BPM-PLATFORM-OPERATOR-HISTORY-AUDIT-EXPORT-SPEC.md#versioning-and-dependency-consequences);
- [diagram sidecar contract](BPMN-DIAGRAM-PRESENTATION-DECISION.md#sidecar-contract) and [generation lifecycle](BPMN-DIAGRAM-PRESENTATION-DECISION.md#generation-lifecycle);
- [Schedule persistence](BPM-PLATFORM-DEFINITION-SCHEDULING-SPEC.md#persistent-lifecycle) and [recovery](BPM-PLATFORM-DEFINITION-SCHEDULING-SPEC.md#creation-retry-and-recovery-algorithm);
- [Message Start persistence](BPM-PLATFORM-MESSAGE-INGRESS-SPEC.md#persistent-lifecycle) and [recovery](BPM-PLATFORM-MESSAGE-INGRESS-SPEC.md#reservation-retry-and-recovery-algorithm); and
- [Process search durable index](BPM-PLATFORM-PROCESS-INSTANCE-SEARCH-SPEC.md#durable-index-and-integrity) and [producer integration](BPM-PLATFORM-PROCESS-INSTANCE-SEARCH-SPEC.md#producer-integration-and-failure-boundary).

[TESTING-SPEC.md](kernel/ENGINEERING-POLICY.md#verification) must own the real-PostgreSQL multi-replica gate, no-startup-scan guard, and no-request-time-fan-out guard. [CONTRIBUTOR-SETUP-GUIDE.md](CONTRIBUTOR-SETUP-GUIDE.md) and [SOURCES.md](SOURCES.md) must own local and CI PostgreSQL provisioning without adding PostgreSQL to Product 1 verification.

No Lean, BPMN source, semantic-core, CIB, differential, or Product 1 Temporal implementation owner changes unless later work selects another way in which the engine tells of its changes. The [mark of each step](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#the-mark-of-each-step) is such a change of Product 1.

## Independent cold-review receipt

| Stage | Review target | Isolation | Verdict | Correction audit |
|---|---|---|---|---|
| Proposal | `c9cf16e` | `fork-turns-none` | `approve-with-required-edits` | `e03240c` |
| Semantic checkpoint | `not-applicable` | `not-applicable` | `not-required` | `not-applicable` |
| Closure | `36c3c75` | `fork-turns-none` | `approve-with-required-edits` | `07c68d5` |

The proposal review used one correction round. It closed coherent projection snapshots and zero-observation freshness, preserved exact Work task and unseen-mutation reads, added exact audit source-to-sink head coverage, separated admitted-source artifacts from Definitions-owned catalog and DI records, and completed direct owner routing. The closure review also used one correction round; its audit closed future and missing nonterminal Work observation-time acceptance without changing the selected contract. The semantic-checkpoint stage was not required because this proposal changes no BPMN meaning, semantic profile, checked graph, Semantic Process program, runtime or public semantic observation, admission capability, transition family, Lean proof boundary, or Product 1 Temporal refinement claim.
