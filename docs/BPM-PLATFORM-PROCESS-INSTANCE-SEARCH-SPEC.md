# BPM platform Process-instance search specification

## Status

**Implemented, closure-reviewed, evidence-closed, and graduated.** Closure target `8a87cf4` passed the complete repository gate and guarded warm-continuity review; correction `326dde5` closed the sole cost-accounting finding. The strict public route, production server composition, HTTP-only global panel, three-producer live witness, restart and paging evidence, and browser acceptance retain the independently approved first-green contract at `5bd9d13`. This is the final closed M2 Product 2 increment. It adds no BPMN meaning, semantic profile, checked graph, Semantic Process IL, runtime state, command, Workflow behavior, Lean theorem, CIB relationship, or Temporal discovery mechanism.

The implemented [shared-persistence addendum](BPM-PLATFORM-SHARED-PERSISTENCE-AND-PROJECTION-PROPOSAL.md) preserves the identity index and stable cursor order in PostgreSQL; an entry is removed only when its ended instance is [deleted](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#deletion-of-ended-instances). Confirmed registration delivery is lease-fenced and bounded, shared API replicas read the same index, and readiness performs no bootstrap sweep. The SQLite repository, close lifecycle, and startup passages below describe local mode only.

The [BPM platform proposal](BPM-PLATFORM-PROPOSAL.md) owns the product boundary and states that cross-instance discovery is a platform problem. [PROJECT-DESIGN.md](PROJECT-DESIGN.md#what-the-platform-may-consume) forbids reconstructing semantic facts from Temporal Event History, state differences, or platform guesses. [ARCHITECTURE.md](ARCHITECTURE.md#business-modules) assigns instance operations and monitoring to the `operate` module. [PLAN.md](PLAN.md) owns sequencing.

## Product question

What is the smallest truthful Process-instance search surface Product 2 can provide from facts it already receives, without pretending it knows current semantic state?

The engine currently publishes an exact semantic Process-instance identity and deployed definition after a confirmed start. It does not publish a trustworthy current running/completed status, start timestamp, completion timestamp, transition record, token position, or cross-instance feed. M2 search therefore indexes only confirmed start facts and omits every absent fact.

## Selected account

A search item means exactly this:

> The platform durably accepted one exact engine-confirmed public Process-instance identity from an admitted producer.

The current producer set is exactly:

1. exact-version definition start with its strict canonical command returning `started`;
2. one-shot definition Schedule reaching `started`;
3. Message Start publication reaching `accepted`.

Later the [search of the engine](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#taking-an-instance-up) became a fourth producer: after a restored database it records the instances that the engine has and Product 2 lost.

Pending, scheduled, missed, cancelled, rejected, indeterminate, integrity-failed, and host-only executions create no search item. Search absence is not proof that no Temporal Workflow exists. This M2 specification records the boundary implemented at its closure target: the then-current non-idempotent direct-start route could lose its response after host acceptance but before Product 2 recorded success. The later [M3 human-work specification](BPM-PLATFORM-HUMAN-WORK-SPEC.md#selected-account) supersedes that producer failure boundary with a reviewed durable direct-start reservation, private intent Memo, describe-only recovery, and one shared confirmed-start publication lifecycle. The M2 evidence claim remains historical to its immutable target.

Instances started through the engine runner, a Temporal client, or another adopter outside the Product 2 public API are absent under the first three producers; the search of the engine takes up one that names a version of this platform. Adding an engine publication feed is a separate public-observation change and requires its own reviewed contract; the identity-only search result does not prevent that later producer addition.

## Public contract

The public contract reuses the existing immutable public Process-instance identity and adds only one request and one page:

```ts
type ProcessInstanceSearchRequest = Readonly<{
  processInstanceId?: string;
  processId?: string;
  version?: number;
  sourceSha256?: string;
  businessKey?: string;
  cursor?: string;
  limit?: number;
}>;

type ProcessInstanceSearchPage = Readonly<{
  instances: ReadonlyArray<PublicProcessInstanceIdentity>;
  /** The IDs of those on this page that the platform found in the engine and did not start itself, each once. */
  takenUp: ReadonlyArray<string>;
  /** Those on this page that an operator released, each once; `lastReadAt` is `null` where that is not known. */
  released: ReadonlyArray<Readonly<{ processInstanceId: string; releasedAt: string; lastReadAt: string | null }>>;
  /** Only for the operations group: the keys of those on this page that have one, each instance once. */
  businessKeys?: ReadonlyArray<Readonly<{ processInstanceId: string; businessKey?: string; called?: PublicInstanceBusinessKey }>>;
  /** Only for the operations group: who started those on this page of which that is known; `null` where nobody asked for the start. */
  startedBy?: ReadonlyArray<Readonly<{ processInstanceId: string; person: string | null }>>;
  /** How many instances belong on this page whose own record cannot be read; present exactly when there are any. */
  unnamed?: number;
  nextCursor: string | null;
}>;
```

`PublicProcessInstanceIdentity` remains the single owner of semantic instance plus exact deployed-definition identity. Search adds no lifecycle status, of the origin only `takenUp` and, for the operations group, [who started it](#who-started-an-instance), and the times of a [release](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#releasing-them).

All nested fields are compile-time immutable. Strict unknown decoders reject missing, extra, empty, malformed, unsafe-number, wrong-union, and private host fields. The response decoder reuses the existing exact public Process-instance decoder, so source identity, semantic profile, Process ID, version, and both start-capability collections remain complete.

### Instances whose record is damaged

One instance whose stored record cannot be read keeps nobody from the others. Added on 2026-12-31. A sound record at which the program makes a mistake is counted in the same way, and the server's log [tells it apart](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#instances-a-list-could-not-read).

- **The page counts it in `unnamed`**, as the [lists of tasks and incidents](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#instances-a-list-could-not-read) do, and the browser says above the list how many are missing. Nobody can say which they are, since that is what the record tells; the server's log names each once by the key it is stored under.
- **It counts this page alone.** A damaged record takes the place of an instance on the page it belongs to, by its insertion ordinal, and is counted there and on no other. So a page can hold fewer instances than `limit`, or none, and still have a `nextCursor`; the browser adds the numbers of the pages it has loaded.
- **A filter counts it too,** by process, version or file, where any copy of the record matches or its identity cannot be read, since nobody can say then that it does not belong there. The browser says that it “may be missing here”. Shared mode counts it only where the columns that the filter asks are whole: to read the identity of every instance that ever ran for each search would take too long there. The search without a filter always counts it.
- **A record that can be read but says something else than the confirmed start of its instance** is damaged as well. The local server compares the two when it starts (a shared one does not), and shows and uses such a record nowhere in the lists, the search and the commands until it is repaired and the server started again. That holds for the unknown, the released and the stopped instances and for the incomplete histories too, and a release that names the instance is refused with 409. The step metrics of each version that it may belong to, by its start or by one of its records, are unavailable instead of too low; only where all of them name the same version and it was counted before do they stay. Where the records for the operations and for the tasks agree with each other against the start, the start is the damaged one: the log reports it, and the instance stays shown and usable. Where the start itself cannot be read, the log tells that, as damage or as a mistake, and the two records are compared with each other: if they agree or only one can be read, the instance stays shown and usable, and if they differ, neither is used. Where a mistake in the program keeps one record from being compared, the start goes on: the log tells it as a mistake and not as damage, and the record stays out in the same way until a later start has compared it, since nobody knows whether it contradicts its start. A file that cannot be read at all, such as one that another program has locked, is no damage: the server then does not start and says why.
- **A look for exactly this instance**, by `processInstanceId`, gets 500 `internalFailure` and not an empty page, which would say that there is none.

## Search and cursor semantics

`GET /api/v1/process-instances` is the only new route. It accepts each of `processInstanceId`, `processId`, `version`, `sourceSha256`, `businessKey`, `cursor`, and `limit` at most once and rejects every unknown query key.

The first five filters are optional exact matches; the one for the business key has [rules of its own](#searching-by-a-business-key). `sourceSha256` is exactly 64 lowercase hexadecimal characters. There is no substring, fuzzy, normalized, case-insensitive, variable, task, status, timestamp, payload, origin, or full-text search. `version` is a positive safe integer. `limit` defaults to 50 and is bounded to 1 through 100.

Results use one private positive safe insertion ordinal, newest first. The public cursor is an opaque versioned encoding of the last returned ordinal. A later request returns only records with smaller ordinals. New insertions therefore do not duplicate or skip older rows already behind a cursor. Rows are append-only, and one is removed only when its ended instance is [deleted](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#deletion-of-ended-instances); then it is missing from the later pages, and no other is told twice or passed over. The response exposes neither the ordinal nor a total count.

A cursor may be combined with any filter because it means one global insertion boundary, not a digest of the prior request. The client preserves filters while paging, but the server contract remains well-defined if an external client changes them.

### Searching by a business key

Added on 2026-12-31, after the closure target above. `businessKey` finds every started instance that has exactly this [business key](BPM-PLATFORM-HUMAN-WORK-SPEC.md#business-keys) or holds a called instance that has it, at any depth. A task names the key of its own instance, so a person who searches by it finds the instance that the platform lists.

- **Who may.** Everybody can search the instances, but the keys lie in the steps, which only the operations group sees. For that group every page has the member `businessKeys`, with or without a key in it: the instance's own key, and with the filter the `called` instance it was found by, the first of several. For everybody else the member is missing in every answer, and a request with the filter gets 403 `forbidden` before anything is read, the same for a key that exists and for one that does not.
- **What is compared.** The key as it was sent, spaces and capital letters included. The page leaves out the spaces before and after what was typed, as the start form does, because one that came along with a copied text would find nothing. A key that a caller of the API or a Call Activity gave with such a space is therefore found through the API only.
- **How long.** 1,024 bytes in UTF-8, the longest key an instance can have. A longer one is refused in words before anything is sent, and by the API with 400.
- **Why an instance was found.** Where the key is that of a called instance, the row says "Matched in called process · CreditCheck · K-88", by the ID of that process.
- **Nothing found.** The page says so and, where a Process ID is filled in, that this one is that of the started process. Below, under "Why a match might be missing", it says that the key of a called process is found once [the steps are read](BPM-PLATFORM-HUMAN-WORK-SPEC.md#business-keys), that instances started before the update have no key to be found by, and that the inbox cuts a long key and ends it with "…"; the answer holds only the cut key, so the list cannot offer the whole one. In local mode an instance that was open at the update may be found all the same, if the engine still keeps the steps that tell its keys.
- **The field.** Only the platform knows who belongs to the group, so the page asks for one instance when it opens and shows the field once an answer has the member. Beside it stands that the full key is needed and that uppercase and lowercase letters matter. Where that request fails, the field comes with the next search.
- **Logs.** The platform's own logs name the path of a request without its query, so no key gets into them. A proxy in front of it may log the whole address, as with every other filter.
- **Keys that cannot be read.** The list goes on without them, and the server's log says so.

PostgreSQL finds the instances by an index over the key's SHA-256 digest and then compares the key itself. A local database has no index for it.

### Who started an instance

Added on 2027-01-01, after the closure target above. The platform stores with each instance who started it, and the operations group reads it in the list and on the page of the instance. Three things are told apart:

| It says | `startedBy` has | When |
|---|---|---|
| "Started by · anna" | an entry with the name | A person or a program asked for the start, by hand or by a [published Message start](BPM-PLATFORM-MESSAGE-INGRESS-SPEC.md) |
| "Begun by a date, a Timer, a Signal or a Message" | an entry with `null` | Nobody asked for this very instance: a planned date, a Timer start, a Signal, or a Message sent by its name began it. The same stands for one that the engine began by itself and the platform took up |
| "Who started it is not known" | no entry | It was started before migration 0058, or the platform found it in the engine after [its database was restored](BPM-PLATFORM-HUMAN-WORK-SPEC.md#a-start-repeated-after-the-database-was-restored) |

- **Who may.** Names of other people are for the operations group alone. For everybody else the member is missing in every answer, and the page shows no line, not even for an instance of one's own. The answer to a start never tells it either.
- **An instance without a record is not one that nobody started.** Whoever repeats a start that the engine holds already is not stored as its starter, because the one who began it may be somebody else. Only where the model asks for the name itself, as below, does the engine tell that it was the same person, who is then stored.
- **A model can ask for the name itself,** with [`camunda:initiator`](CIB-BPMN-RELATION-REGISTER.md#cib-ext-0062--a-processs-camundainitiator-variable-holds-the-starting-user). Then it is a variable of the instance, and everybody who may read its variables reads it, in the operations group or not. Any later step can change it, so the record here is the one that counts.
- **Called instances** are no entries of the list, so nothing is told of their start. The instance that called them tells its own.
- **The other lists and exports tell no starter.** The lists of instances that were released, stopped or are failing name what happened to an instance and link its page. The [export of the action history](BPM-PLATFORM-OPERATOR-HISTORY-AUDIT-EXPORT-SPEC.md) holds what people did with tasks and incidents, and a start is neither. The exported steps of an instance come from the engine, which knows no person.
- **Planned dates** do not say who planned them, since the platform does not keep that. Whoever last started a version by hand that a Timer begins also stands [on the tab Timers](BPM-PLATFORM-DEFINITION-SCHEDULING-SPEC.md#starts-by-hand), from that start's own record.
- **Names that cannot be read.** The list goes on without them, it then says that they are not known, and the server's log names the cause.

## Durable index and integrity

The first implemented `operate` module owns one separate `process-instances.sqlite` database under the configured platform data directory. Keeping the read index in its owning module avoids coupling its schema to the definitions module's `definitions.sqlite` lifecycle. The database has its own pre-release epoch and strict schema check.

Each row stores:

- one private insertion ordinal;
- one globally unique semantic `processInstanceId`;
- the exact public deployed-definition snapshot;
- indexed copies of Process ID, version, and source digest for exact filtering.

The repository enforces one Process-instance identity globally. Re-recording the byte-equivalent public fact is idempotent. Reusing the same Process-instance identity with a changed definition, source, profile, or capabilities is an integrity failure. The full definition snapshot is decoded and compared on every read rather than trusting filter columns independently.

The current [database test boundary](kernel/ENGINEERING-POLICY.md#verification) assigns sequential exact retries and changed-identity refusal to local SQLite, and same-identity races to shared PostgreSQL. Concurrent byte-equivalent PostgreSQL records resolve idempotently to one row and one ordinal. Concurrent conflicting PostgreSQL records against an initially absent identity produce one winner and one classified integrity failure, leaving the winner byte-identical and unchanged. The original M2 SQLite race evidence belongs to its historical closure target; it no longer selects a concurrent local deployment or test contract.

The index is not an engine source of truth and is not a transition-record projection. It is an append-only Product 2 registry of confirmed starts, from which an entry is removed only when its ended instance is [deleted](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#deletion-of-ended-instances). Deleting or corrupting its database loses or blocks search but does not alter an engine Process. It is not rebuilt from Temporal's Event History. Instances that it lacks are taken up through the engine's own answers about each start, never by what Temporal's list alone says.

## Producer integration and failure boundary

The definitions module owns one output port accepting a `PublicProcessInstanceIdentity`. The server composition injects the `operate` service into the existing direct-start, Schedule, and Message-publication services without creating a module-to-module import.

Each service records only after its existing host or durable lifecycle has produced the confirmed state, and before it returns the public success containing that instance:

- direct start records after engine result `started` and before HTTP `201`;
- Schedule projection records only state `started` and before a successful response exposing the instance;
- Message publication projection records only state `accepted` and before a successful response exposing the instance.

Schedule and publication retries re-project the same confirmed fact and therefore repair a previous index-write failure idempotently. Their existing durable resource identities remain authoritative for retry. At this M2 closure target, direct start has no caller-owned idempotency identity, retained receipt, or describe reconciliation, so an index-write failure after host acceptance remains the explicit ambiguity named above and returns no successful public start response. The M3 human-work specification supersedes the current implementation boundary with its durable shared producer lifecycle; it does not retroactively change the evidence claimed by this specification.

A recorder failure never yields a public success that exposes the unrecorded instance. Direct start leaves no index row and returns `500` with the canonical `internalFailure` body rather than `201`. A Schedule or Message-publication response that would first expose its durable `started` or `accepted` instance leaves no index row and returns its existing route-specific `500`/`internalFailure` response; retrying that exact durable resource records one byte-equivalent identity and then succeeds.

No database transaction spans a host call or crosses the `definitions` and `operate` databases. The index write is synchronous and atomic within its own database.

## HTTP and UI

The `operate` module owns the search service, SQLite repository, and Fetch-compatible route contribution. The server composes it before the generic not-found path and closes it with the other repositories.

The HTTP-only React client owns strict route construction, decoding, filter-to-response checks, duplicate Process-instance refusal across pages, and cursor-preserving pagination. The global Process-instance panel exposes exact Process-instance, Process ID, version, source ID and digest, and semantic profile. It labels the list as confirmed starts and does not display a running/completed badge or inferred time.

The UI provides exact filters for Process-instance ID, Process ID, version, source digest and, for the operations group, the business key, plus search and load-more actions. Definition links may use existing public routes, but instance detail, diagram overlay, task state, and history remain absent.

## Temporal hosting and refinement preflight

This increment adds no Temporal client, Workflow, Worker, Query, Update, Signal, Schedule, Search Attribute, Visibility, Memo, Event History, or replay mechanism at its immutable M2 closure target. The later M3 human-work specification adds a private direct-start Memo and handle-free describe contract as a separately governed replacement of the producer failure boundary; those facts remain excluded from the public search item and do not broaden this M2 evidence claim.

The smallest live witness starts one instance through each admitted producer path using the production HTTP server and real existing Temporal hosting, then searches only through the new public API. Worker absence or replacement remains owned by the existing scheduling and Message ingress specifications and is not re-proved here.

The nearest realistic wrong account is a search implementation backed by Temporal Visibility or Event History. The product-boundary guard must reject those imports, and the witness must recursively reject Workflow IDs, Run IDs, task queues, Memo, history, and insertion ordinals from every public response and browser surface.

## Rules and evidence

| Rule | Required evidence | Separating failure |
|---|---|---|
| `PSEARCH-FACT-01` | Direct start, started Schedule, and accepted Message publication each record one exact public identity before success returns | Omitting any one producer makes the three-receipt identity set fail |
| `PSEARCH-RECORD-01` | Throwing recorder faults on direct start, Schedule, and Message publication leave no row and suppress public success; retry of each durable Schedule/publication resource repairs to one record | Catching recorder failure and returning `201` or an instance-bearing `200`, or duplicating the repaired row, fails |
| `PSEARCH-EXACT-01` | Repository reopen and public decoder preserve full definition/source/profile/capability identity | Same Process-instance ID with changed version, source digest, or capability is rejected |
| `PSEARCH-RACE-01` | Independent PostgreSQL connections race equivalent records and fresh conflicting same-ID records; local SQLite checks the sequential retry/conflict outcomes | Duplicate rows or ordinals, an unclassified database error, or replacement of the winning bytes |
| `PSEARCH-STATE-01` | Pending, scheduled, missed, cancelled, rejected, indeterminate, and integrity-failed inputs create no item | Treating resource existence as a started Process fails focused service tests |
| `PSEARCH-PAGE-01` | Newest-first limit-plus-one paging remains stable when a newer row is inserted between pages | Offset pagination duplicates or skips an older row |
| `PSEARCH-BOUNDARY-01` | Product and Temporal boundary guards plus recursive public-value scan | Any Workflow/Run/task-queue/Memo/history/private-ordinal field fails |
| `PSEARCH-UI-01` | Browser search and exact filters render three distinct Process instances and their exact definitions | Aliasing Process ID, semantic instance ID, source digest, or definition version fails field-specific assertions |

The live witness uses production public routes to create all three records, restarts the server over the same index, checks stable pagination and each exact filter, and proves a direct engine start outside Product 2 creates no search row. The browser witness uses the production web panel against the same public contract and never calls a private support endpoint.

## Required, optional, and excluded functionality

Required:

- exact immutable public contract, strict decoders, and safe route builder;
- append-only SQLite index with strict schema, idempotency, collision refusal, exact snapshots, and cursor paging;
- all three confirmed Product 2 start producers;
- global exact-filter HTTP route and HTTP-only React panel;
- restart, concurrency, pagination, exact-definition, private-field, live, and browser evidence;
- platform product, Temporal, architecture, source-hygiene, package, registry, and documentation guards.

Optional only if it does not expand the contract:

- links from results to existing definition routes;
- a UI empty-state explanation that search covers confirmed Product 2 starts only.

Excluded:

- current running/completed/failed/cancelled status, start or completion timestamps, duration, variables, waits, tasks, incidents, tokens, transition history, diagram position, or audit actor;
- Event History, Temporal Visibility, Search Attributes, Workflow Query fanout, state differencing, polling every Workflow, or a new engine observation;
- instance detail, command submission, cancellation, task interaction, forms, identity, authorization, retention, deletion, export, aggregation, mining, full-text search, or fuzzy matching;
- starts outside Product 2, historical backfill, and, at this M2 closure target, retry-transparent recovery for the then body-free direct-start ambiguity; the later M3 specification owns the reviewed replacement of that failure boundary;
- new BPMN semantics, profile, checked graph, IL, semantic-core transition, Workflow behavior, Lean proof, CIB relationship, Schedule policy, Message routing, broker, or fanout.

## Acceptance evidence

The maintained acceptance boundary is the focused package gates, both platform harness type gates, Product 1/Product 2 and Temporal boundary guards, source hygiene, the real three-producer live witness, headless Chromium acceptance, and the complete repository and M2 showcase gates. The live and browser witnesses are registered under `showcase/m2-process-instance-search/`; [TESTING-SPEC.md](kernel/ENGINEERING-POLICY.md#verification) owns their execution procedure, the [`implementation-status-owner:BPM-PLATFORM`](BPM-PLATFORM-IMPLEMENTATION-MAP.md) owns the exact current evidence boundary, and [PLAN.md](PLAN.md) owns the latest measured result.

## Common-mode risks and nearest unsupported claim

The three producer paths and the search index are all Product 2 code, so their agreement is not independent evidence that a Temporal Workflow exists or remains live. The live witness uses each existing production start path to separate wiring omissions, but the search claim remains exactly the persisted public confirmation, not host discovery.

The strongest supported claim at this M2 closure target is stable cross-instance search over confirmed Product 2 starts with exact immutable definition identity. The nearest unsupported claim at that target is complete discovery of every engine Process instance, including a direct start whose successful host RPC lost its Product 2 response. The later M3 human-work specification implements the separately reviewed durable reservation, private intent Memo, describe-only recovery, and publication lifecycle that closes that specific Product 2 producer gap without a Temporal history scan.

## Independent cold-review receipt

| Stage | Review target | Isolation | Verdict | Correction audit |
|---|---|---|---|---|
| Proposal | `3fbaf27` | `fork-turns-none` | `approve-with-required-edits` | `e1d037f` |
| Semantic checkpoint | `5bd9d13` | `fork-turns-none` | `approve` | `not-required` |
| Closure | `8a87cf4` | `checkpoint-reviewer-warm` | `approve-with-required-edits` | `326dde5` |
