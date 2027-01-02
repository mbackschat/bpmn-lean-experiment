# BPM platform definition scheduling specification

## Status

**Implemented, closure-reviewed, evidence-closed, and graduated.** This specification owns the smallest Product 2 definition-scheduling increment for the registered Timer Start profile: the engine capability, strict platform wire contract, exact persisted lifecycle, handle-free Schedule gateway, public HTTP routes, HTTP-only UI, live Schedule race and recovery evidence, M2 showcase, and headless-browser acceptance. Closure target `2b5cc40` passed the complete repository gate and an approved warm-continuity review. The increment changes no BPMN meaning, semantic profile, checked graph, Semantic Process IL, runtime state, command, observation, or Lean theorem.

The implemented [shared-persistence addendum](BPM-PLATFORM-SHARED-PERSISTENCE-AND-PROJECTION-PROPOSAL.md) preserves the same lifecycle and compare-and-set rules in PostgreSQL and moves autonomous reconciliation into one bounded lease-fenced Schedule family. API replicas share the exact retained target and never reconcile it during readiness or request-wide startup. The SQLite transaction and startup passages below describe local mode only.

Occurrence revision (2026-11-11, track M8): a schedule now names one occurrence of the version's root Timer start by its due instant, which the engine lists counting from the version's registration with the engine's population; the Schedule's action fires that occurrence through the population ingress ([kernel architecture](kernel/ARCHITECTURE-SPEC.md#population-ingress)), and the started instance takes the engine's occurrence identity. A later version of the same process supersedes the earlier version's Timer start, as CIB Seven deletes a redeployed key's Timer-start jobs ([CIB-INT-0029](CIB-BPMN-RELATION-REGISTER.md#cib-int-0029--a-timer-start-counts-from-its-deployment-and-fires-each-occurrence-once-while-the-deployment-is-current)), so its schedule ends `refused`. The sections below state the revised contract; the cold-review receipt covers the original increment only.

Since 2026-12-28 a version's Timer start also begins instances by itself at every date of its model (owner decision OD5 in the [rewrite-2 proposal](REWRITE-2-PROPOSAL.md)). [Timers that start instances by themselves](#timers-that-start-instances-by-themselves) owns that contract. Everything else here is about the one-shot schedule that a user plans, and so are its exclusions.

The [BPM platform proposal](BPM-PLATFORM-PROPOSAL.md) owns the product boundary, [ARCHITECTURE.md](ARCHITECTURE.md) owns package direction, the [Timer Start Event specification](kernel/semantics/SUBSCRIPTIONS-SEMANTICS-SPEC.md) owns semantic and host-refinement meaning, and [PLAN.md](PLAN.md) owns sequencing.

## Product boundary

This specification defines the smallest public definition-scheduling surface that lets an operator activate the registered one-shot Timer Start profile without inspecting private engine representations, retargeting a deployed version, or treating Temporal identifiers as BPMN identity.

## Selected increment

Product 2 adds one exact-version, one-shot Timer Start schedule. A caller selects a deployed Process definition version, a public schedule ID, and one occurrence of the version's Timer Start that the engine lists. The platform persists the immutable intent under the engine's identity of the instance the occurrence starts and creates one Temporal Schedule action that fires that occurrence through the engine's population, whose kernel decides whether it starts the exact registered version.

This increment is schedule management for a host-resolved start occurrence. It is not a fifth semantic consumption operation. The engine still owns compile and start meaning; the platform owns definition-version selection, host lifecycle, persistence, API, idempotency, operator visibility, and pre-start cancellation.

## Public engine capability

Product 2 must not inspect the checked graph or Semantic Process IL to discover whether a definition is schedulable. Accepted compilation therefore publishes one additive Product 1 capability projection from `@bpmn-lean/engine-api`:

```ts
type EngineTimerStartCapability = DeepReadonly<{
  startEventId: string;
  durationMs: number;
}>;

type EngineDefinitionStartCapabilities = DeepReadonly<{
  timerStarts: readonly EngineTimerStartCapability[];
}>;
```

A Timer Start of any form the engine admits publishes one entry; `durationMs` is the resolved delay of a duration form and `null` for a date, cycle or Cron form, and no schedule derives anything from it. The collection shape preserves future multiple-start admission without reinterpreting any already published definition. Later Message Start publication receives a separate capability rather than overloading this one.

The projection contains only resolved start identity and normalized duration needed by a scheduling client. It contains no checked node, IL operation, token place, scope, stimulus, Temporal Schedule ID, Workflow ID, Run ID, task queue, retry policy, or private host instruction.

The platform engine gateway maps that Product 1 value into a distinct platform-owned definition capability with the same public fields. `platform/contracts` never imports `@bpmn-lean/engine-api`; the platform definitions module consumes only the gateway mapping and maps its own stored value into the HTTP contract.

`DeployedDefinitionVersion`, the definitions module's `DefinitionMetadata` and `NewDefinitionMetadata`, and the SQLite definition-version row all gain the platform-owned start-capability value atomically. The pre-release storage schema is replaced in place under the existing no-compatibility policy: an older database without the required non-null capability column fails with an actionable reset error rather than defaulting existing Timer Start rows to an empty capability or adding a compatibility reader. Schedule creation recompiles the stored bytes and requires the same Process ID, profile, digest, byte length, Start Event ID, and duration before any Temporal Schedule is created. Stored metadata is an index, not an alternative admission authority.

## Public contract

The public identity of a definition schedule is the tuple `(processId, version, scheduleId)`. `scheduleId` is caller-owned, nonempty, well-formed Unicode encoded as one URI segment. The web client generates a UUID by default and displays it; the API permits another conforming value.

The creation body is deliberately closed:

```ts
type PutDefinitionScheduleRequest = Readonly<{
  dueAt: string;
}>;
```

`dueAt` must equal its canonical UTC RFC 3339 millisecond rendering (`Date.prototype.toISOString`), for example `2026-08-11T12:00:01.250Z`, lie in the future, and be one of the occurrences the occurrence route lists; another instant is `422/invalidRequest` (`timer-occurrence-unknown`). Occurrences count from the registration time, so they carry milliseconds; the Temporal Schedule fires at the first whole UTC second not before `dueAt`, and the kernel checks only that the firing is not before it.

```ts
type DefinitionScheduleOccurrence = Readonly<{ dueAt: string }>;

type DefinitionScheduleOccurrenceListResponse = Readonly<{
  definition: DeployedDefinitionVersion;
  timerStart: PublicTimerStartCapability;
  occurrences: readonly DefinitionScheduleOccurrence[];
}>;
```

The occurrence list is the engine's, in strictly ascending due order, from the query's `from` instant (default: now) and at most `limit` entries (1 to 100, default 10).

One returned schedule is a closed union:

```ts
type PublicTimerStartCapability = Readonly<{
  startEventId: string;
  durationMs: number;
}>;

type DefinitionScheduleBase = Readonly<{
  scheduleId: string;
  definition: DeployedDefinitionVersion;
  timerStart: PublicTimerStartCapability;
  dueAt: string;
}>;

type DefinitionSchedule =
  | (DefinitionScheduleBase & Readonly<{ status: "scheduled"; instance: null }>)
  | (DefinitionScheduleBase & Readonly<{
      status: "started";
      instance: PublicProcessInstanceIdentity;
    }>)
  | (DefinitionScheduleBase & Readonly<{ status: "refused"; instance: null; refusal: string; refusalReason?: EngineRefusalReason }>)
  | (DefinitionScheduleBase & Readonly<{ status: "missed"; instance: null }>)
  | (DefinitionScheduleBase & Readonly<{ status: "cancelled"; instance: null }>)
  | (DefinitionScheduleBase & Readonly<{ status: "outcomeUnknown"; instance: null }>)
  | (DefinitionScheduleBase & Readonly<{ status: "idTaken" | "unserved" | "unconfirmed"; instance: null; cancelling: boolean }>);

type DefinitionScheduleListResponse = Readonly<{
  definition: DeployedDefinitionVersion;
  schedules: readonly DefinitionSchedule[];
  /** How many schedules are missing because their record is damaged; absent without any. */
  unnamed?: number;
}>;
```

Every referenced nested platform contract is independently readonly, so the union is deeply immutable without importing Product 1's `DeepReadonly` utility into `platform/contracts`. `DeployedDefinitionVersion` gains `startCapabilities: Readonly<{ timerStarts: readonly PublicTimerStartCapability[] }>`, which is the exact-version response consumed by the UI. No response contains a Temporal Schedule ID, configured Workflow-ID base, execution Workflow ID, first Run ID, action timestamp, Schedule description, or raw Temporal failure.

## HTTP surface

The definition module adds these exact routes:

| Method | Route | Meaning |
|---|---|---|
| `PUT` | `/api/v1/definitions/{processId}/versions/{version}/schedules/{scheduleId}` | Create the exact immutable schedule, or return the existing identical schedule after a retry. |
| `GET` | `/api/v1/definitions/{processId}/versions/{version}/schedules` | List schedules for exactly one stored definition version in stable schedule-ID order. |
| `GET` | `/api/v1/definitions/{processId}/versions/{version}/schedule-occurrences` | List the engine's occurrences of the version's Timer Start from `from` (default now), at most `limit`. |
| `GET` | `/api/v1/definitions/{processId}/versions/{version}/schedules/{scheduleId}` | Reconcile and return one exact schedule. |
| `DELETE` | `/api/v1/definitions/{processId}/versions/{version}/schedules/{scheduleId}` | Cancel a still-pending schedule and return its terminal `cancelled` representation, or remove one [of unknown outcome](#unknown-outcome). |

`PUT` and `DELETE` are for the operations group; everybody signed in reads (owner, 1 January 2027). Anybody else gets `403/forbidden` before anything of the request is looked at, so the answer does not tell whether the version or the schedule exists. The right is looked at when somebody plans and not at the date: what is planned already still starts when whoever planned it has left the group, and somebody of the group can cancel it.

`PUT` accepts exactly `application/json`, applies a 1024-byte body ceiling, and returns the schedule item as `201` for the first creation that reaches `scheduled`, `started`, or `missed`, or `200` for an identical retry. If a concurrent `DELETE` wins before host dispatch or creation reconciliation ends in durable `cancelled`, the in-flight `PUT` returns that cancelled item as `200`; it does not claim that a schedule was created. `GET` item and a successful or repeated `DELETE` of a pending or cancelled item return the item as `200`; `GET` collection returns `DefinitionScheduleListResponse` as `200`. Every JSON response uses the existing canonical response media type.

The public error-code union adds `forbidden`, `conflict`, `operatorNeeded`, `scheduleIdTaken`, `scheduleNotInForce`, `engineUnanswered` and `startUndecided`. Reusing the same schedule identity with a different occurrence, definition version or capability, or scheduling an occurrence that another schedule identity [holds](#planning-a-date-again), returns `409` with `{ error: { code: "conflict", message } }` and changes nothing. The message names the schedule in the way and tells what to do instead, for each of: the date is taken, its holder's cancellation is not confirmed yet, the ID has another date, the schedule is past cancelling, it cannot be removed yet, or another request removed it meanwhile. A missing definition or schedule returns the existing `404/notFound` body. A `PUT` asks the engine before it stores the schedule, so a `DELETE` meanwhile finds none, and the schedule is stored and starts its instance all the same. The message of that 404 therefore says to ask again before anybody relies on it. A malformed route identity, malformed JSON, non-string `dueAt`, missing or extra body field, or malformed occurrence query returns `400/invalidRequest`. A syntactically formed but noncanonical or no-longer-future `dueAt`, an instant that is no listed occurrence, a version the engine has not registered (`definition-not-deployed`) or now compiles to another program than the registered one (`host.deployment.programChanged`), and a definition without exactly one Timer Start capability return `422/invalidRequest` before any host resource is created. Oversized bodies use the existing `413/payloadTooLarge` body, unsupported media uses `415/unsupportedMediaType`, and unexpected integrity or service failures use the existing `500/internalFailure` body. A new schedule for which the engine cannot be asked, since it has no population or lost the record that names the version's deployment, is `503/operatorNeeded` without `Retry-After`, unless another request stored the schedule meanwhile, which then answers. The message says that this request stored and started nothing and that an earlier one with the same ID may have: a restored database may lack a schedule whose Temporal Schedule stands, and only the engine's occurrence would lead there. The same request is right once whoever runs the platform has acted. `PUT` and `DELETE` answer `409/scheduleIdTaken` where the engine holds [another installation's Schedule](#taken-schedule-id) under the ID, and `409/scheduleNotInForce` where it does not have the schedule or its cancellation [as stored](#not-as-stored) for another reason. The message names no host identity; the operator log has the reason. Where the engine gives no answer within [24 seconds](../platform/apps/server/README.md#running-the-server), or its call fails in a way that waiting can end, as while Temporal is away, answers too late or has no room for it, the answer is a 503 with `Retry-After`. Any other failure of a call, as a fault of the program or credentials that Temporal refuses, ends by no waiting. It is `500/internalFailure`, but not for a `PUT` or `DELETE` whose wish is stored: that wish can still start or cancel an instance, so the same 503 says that it is stored, and the log has the reason. It is `engineUnanswered` for a reading, for the occurrences and for a `PUT` that had stored nothing: that request stores nothing later either. It is `startUndecided` for a `PUT` whose schedule and for a `DELETE` whose cancellation is stored: the same request again tells how the schedule stands, takes it further and does nothing twice, and the message says that the start may still happen. Where the answer is only late, the request goes on in the server. Where its call failed, the recovery Worker takes the schedule further; local mode has none, so nobody does before the same request, a reading of the schedule or a start of the server at which the engine answers. Somebody else may cancel or remove the schedule while such a request waits. It is told as it stands by then: its cancellation as stored, or its outcome, and a removed one with `409/conflict`, or with `404/notFound` for a `GET` or `DELETE`. Strict decoders accept no unlisted item, list, capability, or error field.

Replacement is deliberately absent. An operator cancels a pending schedule and creates another public schedule identity, for another date or for the same one. A started, refused, missed, or cancelled schedule is immutable. `DELETE` against `started`, `refused` or `missed`, or against a schedule whose action fired and awaits the engine's verdict, returns the selected `409/conflict` error body; a caller obtains the current representation through item `GET`. Repeated deletion of `cancelled` returns that representation idempotently.

### Planning a date again

A date of a version takes one schedule at a time, since the schedule holds the engine's identity of the one instance that the date can start. A schedule stored as `cancelled` holds none: the same date can be planned again, by a new schedule with an ID of its own. Nobody has to choose a later date or be there to start the process by hand because of a cancellation made by mistake.

- Only a confirmed cancellation frees the date. `cancelled` is stored once the engine has the Schedule stopped, or where none was ever asked for. Until then the schedule can still start the instance, so the date stays taken, whatever `GET` tells of the schedule meanwhile.
- The cancelled schedule stays as it is, and its ID with it. A repeated `PUT` of it answers `200` with `cancelled` and plans nothing, and a repeated `DELETE` leaves the new one alone. A program that gives each date one ID of its own therefore never brings back what somebody cancelled.
- Both stores enforce it by a unique index on the instance's identity over the schedules that are not `cancelled`, so of two requests at once one gets the date and the other the `409` that names it.
- The date still starts at most one instance, whatever became of its schedules and whether an [active timer](#timers-that-start-instances-by-themselves) has it as well: every firing of it sends the engine the same identity, and the engine takes each once. A create call of the cancelled schedule that arrives late finds its host Schedule ID [taken by the stopped one](#exact-temporal-schedule-policy).
- A cancellation stops the schedule alone. Where the timer of the process is active, it starts the instance of that date by itself.

The web definition workspace shows the stored Timer Start capability only on the exact version that published it. Its schedule panel lists the engine's occurrences as a choice of due instants (never a free date), marks each that a schedule of the version holds already, and creates, lists, refreshes, and cancels schedules through these HTTP routes. It never imports the platform module, engine gateway, engine API, or Temporal client.

## Identity and version binding

Schedule creation snapshots the exact deployed definition metadata and artifact identity. Deploying a later version of the same Process ID cannot change an existing schedule, its public representation, or its host action. No code path asks for the latest definition after the schedule intent is reserved.

The platform reads the semantic `processInstanceId` from the engine's occurrence listing when it first reserves the schedule intent (the kernel's `timer:<len>:<deploymentId>:<len>:<startEvent>:<dueMs>`) and persists it before calling Temporal; it never constructs one. One occurrence therefore binds at most one schedule that is not `cancelled`, and a started schedule requires the engine's started instance to carry exactly that identity.

The host Schedule ID is a deterministic private address derived from the public tuple; the firing Workflow's ID is derived inside Product 1 from the occurrence. Neither is a public Process fact. After the firing commits, the opaque Process locator the engine reports is persisted privately and used for later engine routing; it is never returned by the public schedule API.

## Persistent lifecycle

The schedule repository stores one immutable intent and a closed internal lifecycle:

```text
creating -> creatingHost -> scheduled -> started | refused | missed
    \-> cancelled         \-> cancelling -> cancelled
                                        \-> started | refused
```

`creating`, `creatingHost`, and `cancelling` are internal and never returned as successful public results, and the public `outcomeUnknown`, `idTaken`, `unserved` and `unconfirmed` are [no](#unknown-outcome) [stored](#taken-schedule-id) [states](#not-as-stored). `creating` records the exact request, definition capability, semantic instance identity, private host Schedule ID, and configured Workflow-ID base before any network call. A compare-and-set transition to `creatingHost` commits before Schedule creation, proving that a concurrent cancellation cannot both finalize locally and permit a later undisclosed create call. `cancelling` is durable cancellation intent and commits before pause. `scheduled`, `started`, `refused`, `missed`, and `cancelled` are durable public states; `refused` records the engine's refusal code. A separate cleanup flag records whether the terminal Temporal Schedule resource has been deleted, which for a `cancelled` row is only after its instant ([cleanup](#exact-temporal-schedule-policy)); cleanup progress is not public lifecycle state.

The repository uses one SQLite table (PostgreSQL in shared mode, migrations 0015 and 0055) with the complete public tuple as its primary key, a unique constraint for the private host Schedule ID and a unique index on the semantic Process-instance identity over the rows that are not `cancelled`. Definition metadata is copied into the row rather than joined to a mutable latest-version pointer. The artifact remains content-addressed in the existing store. The tuple is stored and read back exactly, a U+FEFF at the beginning of an identity included, and a row the store returns under another tuple than the one asked for is an integrity failure that neither moves the row nor answers from it. An open row whose tuple cannot be read, or in shared mode exceeds the 4,096-byte recovery key as JSON, is reported by itself and holds up no other.

## Creation, retry, and recovery algorithm

The exact creation algorithm is:

1. Decode the route and body, load the exact deployed version, and read its exact artifact bytes.
2. Recompile those bytes through the engine gateway and require identity plus Timer Start capability equality.
3. Ask the engine for the occurrence at `dueAt` and require it to be listed. Begin an immediate SQLite transaction. If the public identity exists, require complete immutable request equality and return to reconciliation. If a row of another identity that is not `cancelled` holds the occurrence's semantic instance identity, conflict. Otherwise reserve the engine's instance identity plus the private host Schedule ID in `creating`, then commit.
4. Compare-and-set `creating -> creatingHost`, commit, and only then ask the engine gateway to create the one exact Temporal Schedule from the version's definition identity, start event, due instant, reserved semantic instance identity, and stored host Schedule ID. The gateway recompiles nothing here: it takes the program digest from the version's registration and requires the reserved instance identity to be the one that registration gives the start event and due instant, as it does before it describes or pauses a Schedule. A missing Schedule is created only while the deployment serves what the registered program requires, read from the registration; one refused for that is tried again later, in shared mode after ever longer pauses of up to five minutes, since the deployment may serve it again; an existing one is described and stopped whatever the deployment serves. A concurrent `DELETE` that wins while the row is still `creating` moves it directly to `cancelled`, causing this compare-and-set to fail before any host call.
5. If creation reports that the host Schedule already exists, describe it through the same gateway. Compare every immutable normalized spec, action, argument, configured Workflow-ID base, task queue, Workflow retry policy, Schedule overlap policy, catch-up window, and pause-on-failure value. This is the accepted-but-response-lost and concurrent-retry path, not success by ID alone. The description does not expose an immutable initial action bound, so one-action integrity is proved by the legal current-state invariants below.
6. Classify mutable service state separately as `pending`, `started`, or `missed`; from the moment Temporal takes the action up, the firing Workflow's answer decides between `firing` (no answer yet: the row stays as it is), `started` (the occurrence committed; its instance identity must equal the reserved one) and `refused` (the kernel's code, such as `timer-start-superseded` or `timer-start-occurrence-consumed`). A refusal speaks of one command, and another one can have begun the date's instance, such as that of an active timer, which asks again under another command after `timer-not-due`; so wherever a firing's answer is a refusal the instance of the date is asked first, and with it the schedule is `started`. `pending` has zero actions taken, no recent or running action, one remaining action, zero missed or overlap-skipped actions, and the exact future occurrence. `started` has one action taken, zero remaining and future actions, zero missed or overlap-skipped actions, and an exact recent or running start result carrying the service-returned Workflow and first Run identities; when both result collections carry the action, their identities agree. A running result is already `started` and does not wait for Process completion. `missed` has zero actions taken, no recent, running, or future action, one still-unused remaining action, one service-reported missed-catch-up count, and zero overlap-skipped actions. A Schedule created after its action instant keeps the same counters with a missed-catch-up count of zero: Temporal looks for actions only after the creation, so the action stays unspent, is not counted as missed, and never fires. That is `missed` too, read from the absent future action and not from a clock. Counted or not, it is `missed` only where neither the date's firing Workflow nor its instance tells otherwise, read as for a second Schedule of one date below: another Schedule of it may still fire, and that one or the timer of the version may have begun the instance, and then the schedule is `firing` or `started` with it. An active timer whose command comes only after that reading can still begin the instance, so the page says at `missed`, and at a refusal with `timer-not-due`, to look in the list of Process instances before somebody starts the process by hand. The same counters on a paused Schedule mean that it was paused across the instant; for a cancellation it is as stopped as a pending one. Both conclusions need a Schedule that Temporal created less than seven days after the action instant: seven days after its last event Temporal forgets a Schedule that has nothing left to do and lets its identifier be used again, so a later one proves nothing about an earlier one that may have fired. Then, and when the Schedule is no longer retained, the date's firing Workflow is asked first, as for a second Schedule of one date below. Where that one tells nothing, and when the firing Workflow that a Schedule names is no longer retained, the instance the occurrence starts is asked by its kernel identity: a retained chain the population started is `started`, or `firing` until its start is answered. Without one nothing is concluded, neither `missed` nor `cancelled`: the outcome is [unknown](#unknown-outcome), the shared worker records a failure, and the row stays as it is. The same holds for a firing Workflow that failed before the population answered it. Temporal pauses the Schedule of such a firing (`pauseOnFailure`) and keeps it for good, so the paused state is compared only while the action is not taken. A Schedule read in the middle of its action has zero remaining, taken, missed, overlap-skipped and future actions and no recent or running one, because Temporal spends the remaining action before it starts the Workflow and counts it as taken only after; that is `firing` too, and a later read decides. An action whose start Temporal gave up leaves the same counters for good, and so does that of a second Schedule of one date, because Temporal gives the ID of the date's firing Workflow once while that Workflow runs. So two catch-up windows after the action instant these counters decide nothing any more. The platform then reads what became of the date itself, and starts and changes nothing by that: first its firing Workflow, whose ID follows from the installation, the version, the start event and the date. While that one runs the schedule is `firing`, however long that takes, and its answer is `started` or `refused`. One that failed, was ended, has no readable answer or is no longer retained is no answer; then the instance of the date is asked as above. Where neither tells anything, the combination is integrity failure. A read that Temporal does not answer is no finding: the row stays as it is and is asked for again. Persist the corresponding legal public state; a mixed or out-of-domain combination is integrity failure.
7. Read the row again after every host answer. If another request or process moved it on meanwhile, such as to `cancelling` or `cancelled`, or if any other field of it differs, the answer is not applied and says nothing against the row, which is reconciled as it is stored now; every compare-and-set of the lifecycle compares the whole row again. Otherwise persist `scheduled` only for the legal pending phase, then return the public schedule.

Every `PUT`, item `GET`, `DELETE`, and server startup reconciles nonterminal rows; in shared mode the recovery worker does so instead of a startup, and leaves a `scheduled` row alone until ten seconds before its `dueAt`. Startup resumes `creating`, describes or exactly recreates `creatingHost` after an ambiguous response, and repeats pause-describe resolution for `cancelling`. A host resource that is divergent after durable `scheduled` state, or missing before the due instant, is an integrity failure, told as [`unconfirmed`](#not-as-stored); one missing after that instant leaves the outcome [unknown](#unknown-outcome). It is never silently recreated, silently retargeted, or treated as cancellation. Startup lists the open rows by identity alone and decodes and recovers each by itself, so a row that does not decode, or whose recovery fails, is reported as an internal failure and keeps neither the other rows nor the server from starting; it stays in the last state its recovery committed, which may be `creatingHost` or `cancelling` rather than the one it had before. A store that cannot be read at all still fails the startup with its own diagnosis. In the public list of a version a schedule of unknown outcome, one whose ID is taken and one that the engine does not have as stored are entries like every other, and a row that does not decode is [counted](#entries-whose-record-is-damaged).

A reserved row belongs to the program its version registered, whatever the engine compiles the document to after an update. Steps 2 and 3 compare the compiled program with the registered one before a reservation; an identical `PUT`, an item `GET`, `DELETE`, and every recovery of an existing row go by the registration instead, so the Schedule is created, compared, and cancelled as if the engine had not changed. If the registration is missing, or does not give the row its reserved instance identity, nothing is created or paused, the row stays as it is, and the failure says that an earlier Schedule can still fire.

A crash after host creation but before `scheduled` persistence is recovered by the exact describe-and-compare path. A crash after terminal state persistence but before host deletion is recovered by the cleanup flag. No database transaction remains open across a Temporal call.

After the page of a version has created a schedule, its button [takes no further press](BPM-PLATFORM-UI-DESIGN-SPEC.md#requests-without-an-answer-and-second-presses) until another date is chosen or the list shows that it was cancelled, so the second click of a double click sends nothing. It takes none either for a date that a schedule in the list holds already, and names that schedule beside the button. Where the date has only cancelled ones, the page says that it can be planned again.

The list stands by date. Of the entries of one date the one that holds it comes first, and the cancelled ones stand indented beneath it as earlier plans, so that nobody takes the date for cancelled. Without one that holds it, each of them says until the date has passed that no start is planned for it now. “Cancel” asks first, in a dialog that names the version and the date and says that the timer of the process, where it is active, still starts an instance then.

### Unknown outcome

A schedule is told as `outcomeUnknown` when its due instant has passed by the platform's clock and nothing that Temporal still holds tells whether it fired (step 6). It may have started an instance that has ended and was removed since, or none. Local mode reaches this in ordinary use, because between two starts of the server it asks the engine about a schedule only when somebody reads it: Temporal forgets the Schedule seven days after its last event, and the instance after the retention period. In shared mode the recovery worker takes the outcome in time.

`outcomeUnknown` is an answer and not a stored state. Item `GET`, the list and an identical `PUT` return it as `200`, the row stays as it is, and the next reading asks the engine anew. The operator log says at the first reading, and at a later one at most once in five minutes, whether the firing Workflow failed or nothing of the firing is left; the recovery worker says it once, when it gives the row up.

`DELETE` removes such a schedule: it first deletes the Schedule that the cancellation may have left at the engine, then the row, in shared mode together with the recovery worker's lease of it, so that a later schedule under the same identity is recovered like every other, and returns the schedule once more as `outcomeUnknown` with `200`, never as `cancelled`. After that the schedule is `404/notFound`. The past occurrence cannot be scheduled again, and an instance of it that shows up later is recorded like every other that the platform finds at the engine. Whoever sent a create for the row reads it again after the call and deletes the Schedule if the row is gone.

The web page shows “Outcome no longer known” with the button “Remove from the list”, and says after the removal that it is not known whether an instance was started, also where somebody pressed “Cancel” on an entry that was read earlier.

### Taken Schedule ID

A host Schedule ID names only the process, its version number and the public schedule identity, and no installation. So two installations in one Temporal Namespace can meet at it: two that run [side by side](../platform/apps/postgresql-migrate/README.md#two-versions-side-by-side), or the present one and an earlier one of its own, since an update starts with an empty database and a new Task Queue. A stored Schedule that starts Workflows on another Task Queue is told as another installation's, and is never paused or deleted.

Such a schedule is stored here and stands in no engine, so it starts nothing. Item `GET` and the list tell it as `idTaken`, with `cancelling` for whether its cancellation is stored; like `outcomeUnknown` this is an answer and no stored state, and it hides no other schedule of the version. `PUT` and `DELETE` answer `409/scheduleIdTaken`, although the first has stored the schedule and the second its cancellation.

Nobody can say when the ID becomes free. An installation that still runs deletes its Schedule after the date or a cancellation. Without it Temporal keeps the Schedule for seven days after its last event, and a paused one for good, until somebody deletes it there. The platform asks again at each reading of the schedule or its list and each repeat of its `PUT` or `DELETE`; the recovery worker does so after ever longer pauses of up to five minutes, and local mode otherwise only at the start of the server. Once the ID is free:

- A schedule that was never in the engine is made, or becomes `missed` if its date has passed by then. More than seven days after its date its outcome is [unknown](#unknown-outcome).
- One that was in the engine before is not made again: before its date that is an integrity failure, and after it the outcome is `started` where the engine still has the instance, and otherwise unknown.
- A stored cancellation ends a schedule that was never in the engine as `cancelled`, or as unknown more than seven days after its date. For one that was there before, the same holds as without the cancellation. An unknown one can be [removed](#unknown-outcome).

The page shows “ID already in use” with the reason, what to do instead and the button “Cancel”, and after that “Cancelled, but its ID is in use” without it. The operator log names the reason, the same one at most once in five minutes.

### Not as stored

Two more answers tell a schedule that the engine does not have as it is stored here. Like `idTaken` they are no stored states, carry `cancelling`, concern this one schedule and hide no other of its version; each reading asks anew.

- `unserved`: the Schedule is not made, because the deployment does not serve what the version's registered program requires (step 4). It starts nothing. The first reading after the deployment serves it makes the Schedule, in shared mode the recovery worker within five minutes, and ten seconds before the date at the latest. If its date has passed by then it becomes `missed`. A cancellation needs nothing from the deployment and ends it as `cancelled`.
- `unconfirmed`: an integrity failure of this row, so nobody can say whether it starts its instance. The Schedule was changed, paused or deleted before its instant, Temporal took its action up and neither a firing nor an instance of the date is found, the version's registration is gone or gives the row another instance, or the version's stored file is damaged. The next reading tells it as `scheduled` again once what was changed or paused is as before. A cancellation of a paused one is confirmed at once; every other stays stored and `unconfirmed` with `cancelling` until the two fit. One whose Schedule is gone becomes [unknown](#unknown-outcome) once its date has passed and can then be removed. The recovery worker gives such a row up after telling it, so in shared mode, too, only a reading asks again.

`PUT` and `DELETE` answer `409/scheduleNotInForce` for both, although the first has stored the schedule and the second its cancellation. A schedule that has its outcome keeps it, whatever fails while its Schedule is cleaned up. The operator log names the reason, the same one at most once in five minutes.

The page shows “Not taken by the engine” or “Not confirmed”, and after a cancellation “Cancelled, but not confirmed”, each with what is so and whom to tell.

### Entries whose record is damaged

One stored entry that cannot be read keeps nobody from the others. The list of a version's schedules, that of the processes with their current versions, that of a process's versions, that of the [timers](#timers-that-start-instances-by-themselves) and both lists of callers leave it out and count it in `unnamed`, which is present exactly when there are any. The page says how many are missing and never that there are none.

- The operator log names it once after each start of the server, by its kind, process, version and planned start as far as these can be read, and by nothing else of the record. [The backup guide](BACKUP-AND-RESTORE-GUIDE.md#if-a-single-record-cannot-be-read) says what to do for each kind.
- Only a stored value that this release cannot read counts as such an entry. Any other failure fails the whole list as before, so that a mistake in a program does not look like as many damaged records as there are.
- A version that the engine has not taken yet holds back its own process and the callers of it. Every other process goes on. No later version overtakes it and none gets its number. If the list of its file's processes is what cannot be read, a caller of another process of that file is refused as if that one were not deployed.
- A timer that cannot be read holds back the orders for the timers of its process. A deployment of that process is answered, and the timer of the new version waits.
- The page of a called process also says where it cannot tell what to deploy, because a version on the way cannot be read. Its totals and `callersBehind` of a deployment count every caller.
- Two answers stay whole or none: the decision files of a version, since a version with one file too few would look complete, and the numbers of each step, since a sum without one instance is wrong.
- What the engine was told before stays. A planned start that is already made can still start its instance on its date, and a timer goes on.
- A process whose current version is damaged is missing as a whole from the list of the processes; its earlier versions are not shown in its place, since nobody would see then that a newer one runs.
- A question about exactly this entry, and a command on it, is still refused with `500/internalFailure`.

## Exact Temporal Schedule policy

The engine gateway is Product 2's only route to both the engine API and `@bpmn-lean/temporal-client`. A narrow handle-free scheduling client owns Schedule create, describe, pause, and delete calls. Workflow, Worker, and semantic-core packages remain unreachable from the platform tree.

The one stored Schedule has:

- one UTC Calendar occurrence at the first whole second not before `dueAt`;
- `startAt` and `endAt` at that second;
- one `startWorkflow` action of type `runTimerStartFiring` carrying the occurrence `{population, config, deploymentId, startEvent, dueMs}`, whose only work is to submit the population command `timerStart` and return the population's answer;
- the deployment's Task Queue;
- the firing Workflow-ID base derived from the occurrence (`bpmn-timer-firing-sha256:…`);
- Workflow retry `maximumAttempts: 1`;
- Schedule overlap policy `SKIP`;
- Schedule catch-up window `60 seconds`, selected explicitly rather than inheriting an SDK default;
- `pauseOnFailure: true`;
- `remainingActions: 1`.

The 60-second catch-up window is host policy, not BPMN time. It permits a bounded service interruption without silently starting an arbitrarily stale definition. The first description whose taken action's firing Workflow answered moves the public state to `started` with the engine-reported locator, or to `refused`. When the service reports no action taken, no running action and no future action, with a missed catch-up after the bounded window or without one because the Schedule was created after its instant, the platform records `missed`, unless the date's firing Workflow or its instance tells otherwise (step 6). Wall-clock passage alone does not establish a miss.

After `started`, `refused` or `missed` is durable, the reconciler deletes the exhausted Temporal Schedule. The Schedule of a `cancelled` row stays, paused, until its instant has passed: a create call sent before the cancellation, by any request or process, may still arrive, and only the identifier the paused Schedule holds keeps it from making one that fires. Two catch-up windows after the action instant the reconciler pauses it once more, because Temporal processes the time a Schedule spent paused only when something wakes it, and deletes it when the service itself lists no future action. A create that arrives after that makes a Schedule whose instant has passed and which never fires. Temporal removes an unpaused one after its own retention but keeps a paused one for good, so whoever sent a create reads the row again after the call, answered or not, and deletes the Schedule if the row was cleaned up meanwhile. Only a sender that stops in between, whose deletion fails, or whose create lands after it gave up on the reply leaves a paused Schedule behind; it holds nothing but its own identifier. In shared mode the recovery worker asks for the deletion only once it can succeed; a local platform does so at its next start or reading of the schedule.

The Process Workflow continues under its returned execution identity after Schedule cleanup.

## Cancellation and races

Cancellation is permitted only before the Schedule action wins. `DELETE` first performs one atomic state transition:

- `creating -> cancelled`, after which the creator's `creating -> creatingHost` compare-and-set cannot succeed and no host call occurs;
- `creatingHost -> cancelling` or `scheduled -> cancelling`, after which every creator, request, and startup path runs the same cancellation reconciler;
- terminal state remains terminal and immutable.

From `cancelling`, the gateway compares the Schedule's immutable values with the row, pauses it only if they match, and then describes it; a Schedule that is not the row's is left running and reported, and a matching one that is already paused is the result of an earlier pause whose answer was lost. If the row was `creatingHost`, the Schedule may be absent or its create still under way, so reconciliation first creates it paused, which leaves an existing one as it is, rather than assuming the request failed; a Schedule that never fires needs nothing from the deployment. The post-pause description decides:

- if one action was taken or is running, the action won: the platform persists the firing's verdict (`started` or `refused`) once the engine answers it, keeps `cancelling` until then, and `DELETE` returns the selected `409/conflict` error body; the conflict changes nothing public, so until the verdict item `GET` and the list report the schedule as `scheduled`;
- if no action was taken or is running and no future action can fire while paused, the platform persists `cancelled`, and keeps the paused Schedule until [its instant has passed](#exact-temporal-schedule-policy);
- if nothing can establish either fact any more after the due instant, the schedule is removed as one [of unknown outcome](#unknown-outcome);
- if service state cannot establish either fact otherwise, cancellation fails without changing public state.

This specification relies on the pinned Temporal Schedule service to serialize pause and action state so the post-pause description decides the race. The retained live witness proves that boundary. Crash tests cover intent persistence, create-dispatch persistence, pause, description, terminal persistence, and deletion. A future pinned stack that cannot provide this decision without reconstructing server internals is a stop condition and requires a corrected specification rather than a local best-effort policy.

## Temporal hosting and refinement preflight

The durable ingress is the population ingress: the Schedule action starts the firing Workflow, which submits `timerStart {deploymentId, startEvent, dueMs}` by Update through one Activity; the ingress applies the kernel's currency and occurrence-ledger verdicts and starts the instance's chain under the kernel-derived identity. No Signal, Workflow Timer or Child Workflow is in the path.

The preserved relation is the Timer Start specification's existing one: direct core execution and hosted execution receive the same exact program and resolved stimulus and reach the same public semantic state. Product 2 schedule state is not part of that relation. Schedule description proves host delivery and supplies private execution addressing; it is not a BPMN observation.

Delivery is at most one action per public schedule because `remainingActions` is one, overlap skips, and the stored action is immutable. Host retries or accepted-but-response-lost client calls are reconciled by exact Schedule description. Semantic command identity remains content-bound to the resolved stimulus. Worker absence before and after the due occurrence must not change the committed result. Replay remains owned by the existing Process Workflow.

The smallest executable refinement witness deploys Timer Start version 1, creates a public schedule, deploys a distinct version 2 of the same Process before the due occurrence, keeps the Worker absent through the due occurrence, discovers the action through Schedule description, starts a replacement Worker, and proves the exact version-1 downstream wait and public schedule identity. It then proves replay and private execution-ID non-disclosure. A direct Workflow-start mutation must produce no corresponding Schedule action and fail the host evidence.

## Timers that start instances by themselves

A deployed version with a Timer start begins an instance at each of its dates, without a schedule and without a request. The engine keeps the dates and makes the starts ([the timer of a version](../packages/engine-api/src/definition-timer-driver.ts)); the platform keeps what is wanted of each timer, who decided it and what the engine last told of it. The one-shot schedules above stay as they are. A model has at most one such timer, because the engine refuses a process with two root Timer starts.

### Active and held

Every version's timer is wanted `active` or `held`. A held timer makes no start by itself; starts by hand go on, and the dates that pass meanwhile are not made up after a release. `setBy` tells who decided:

| `setBy.by` | When |
|---|---|
| `deployment` | the deployment said so, in the part `timerStart` of its multipart body with the value `active` or `held`; a body that is the BPMN file alone cannot choose |
| `inherited` | the deployment said nothing, and the version before it has the state; `setBy.fromVersion` names that version |
| `default` | the process is new and the deployment said nothing, so [`PLATFORM_TIMER_START_DEFAULT`](#the-setting-of-the-installation) decided |
| `operator` | somebody of the operations group changed it; `setBy.actorId` names who and `setBy.at` when |
| `engine` | the engine had another state than the platform's records, as after a restored database, and the platform took it over; or the engine held the version before this one, which `setBy.fromVersion` names then, without the records knowing it |
| `recovered` | the platform's database had lost this version, or the one before it: the engine's state, and `held` where the engine had no timer for it; or it had lost the version that took this one's place, and this timer, which has ended, is wanted `held` for the next version to take over |
| `update` | the version was deployed before timers started instances by themselves, and is held |

The timer of the newest version that the engine registered runs, and the engine is told to end those of the versions before it. A version that waits for its registration, or that the engine refused, leaves the running timer alone.

A version that inherits `active` is not begun before the engine told the timer it was taken over from, since an operator may have held that one without the platform's records knowing it. While the engine does not answer, the new timer stays `pending` and the question is asked again. Where the version before has ended meanwhile and the platform learned that it was held, the new one is held. The new one is also held, as `recovered`, where the engine tells that the platform had replaced the version before and no stored version did: the platform lost that version, as with a restored database, and nobody can tell what was wanted of it. A reading mostly finds this before anybody deploys. The running version's timer is then told as `replaced`, is wanted `held` by `recovered` from then on and cannot be released, and the new version inherits the hold. A version is held so without a loss in one case: where the answer to a release of the timer before it was lost, and that timer ended before it was read again. An explicit choice in the deployment asks nothing. One exception is a version that comes back after the platform lost it: an explicit `held` is kept, an explicit `active` is not, because a date long past would start an instance at once.

### Changing a timer

| Request | Answer |
|---|---|
| `GET /api/v1/timer-starts` | the timers of the running and the waiting versions, at most 100, first those that are not confirmed and then those with a date without an instance that nobody is done with; `more` says that there are others, and `unnamed` how many are missing because their [record is damaged](#entries-whose-record-is-damaged) |
| `GET /api/v1/definitions/{processId}/versions/{version}/timer-start` | the timer of one version, also one that the list has no room for |
| `PUT /api/v1/definitions/{processId}/versions/{version}/timer-start` with `{"state": "active" or "held", "revision": n}` | the timer as it stands now, and in `alsoHeld` the later versions that were held with it |
| `POST /api/v1/definitions/{processId}/versions/{version}/timer-start/done` with `{"reason": …, "refusal": code or null, "count": n}` | the timer with the mark ([dates without an instance](#dates-without-an-instance)) |

All are for the operations group only. `revision` is the one the caller read, so a change made on an older state is refused with 409 `conflict`, whose header `location` names the path that tells the present one; the same change sent again is answered as before.

`pending` means that the engine has not confirmed the state yet, so a held timer may still start an instance. The change is stored first and ordered from the engine then, at once and again until it answers. Whoever changes a timer, or deploys a version with one, waits [at most 24 seconds](../platform/apps/server/README.md#running-the-server) for the engine and is then told the timer as it is stored, with `pending`; the order goes on. The state that is wanted already, sent on the present revision, is no change of its own: it asks the engine at once, without the pause after a failure, and leaves every other version as it is. A hold on the running version also holds the later versions that wait for the engine then, also one deployed with an explicit `active`, because the hold is the later word. A timer is released only once its hold is confirmed; before that the answer is 409 and says what to wait for: the engine's answer, or the registration of the version. A change of a timer that is told as ended asks the engine first, since one that was put back may run it again. Where the engine gives no answer, nobody can say whether it does: nothing is changed, and the answer is 503 `engineUnanswered` with `Retry-After`, because the same request can succeed as soon as the engine answers. Where the timer has ended, it is 409 `conflict`.

`readAt` is when the engine last told the timer, and everything told of it is that old. A question that fails moves neither `readAt` nor `pending`; from ten minutes on the page says how old the state is. The answer to a deployment, which only the operations group gets, tells the timer in the same way.

`startingDueAt` is the date whose start the engine is asked for now, and `lastStart` the last one that began its instance.

### Dates without an instance

`notMade` counts the dates for which no instance is known, by reason: `refused` by the engine with its code and, where the platform has words for it, the `refusalReason` of [a refused start](BPM-PLATFORM-HUMAN-WORK-SPEC.md#a-start-that-the-engine-refused), `skipped`, or `answerLost`, where an instance may have begun. Dates that pass during a hold are not counted.

Somebody of the operations group can mark the first `count` dates of a reason as done, which starts nothing. `done` of the entry then tells the count, who marked it and when. The entry is open again once the engine counts one date more, and a timer with an open entry comes first in the list. A mark on more dates than the engine told is refused with 409 `conflict`; one on fewer than are done already changes nothing.

The marks have a table of their own beside the timer's row, and both are written in one transaction. They end when the engine counts from the beginning again, which shows as a timer that it lost or as a lower count: every date of the new beginning is open. A mark that a restored platform database lost brings its entry back.

The log of the server or of the recovery Worker gets a line at the first date of a reason, at the first date after each mark, and when the engine stops a timer, and none for the dates between. The line names no process, because the log quotes no stored value; the page Operations, Timers, does.

### Starts by hand

A version that only a timer starts can be started by hand as every other one, also one that a later version replaced: the platform names its Timer start to the engine ([CIB-EXT-0080](CIB-BPMN-RELATION-REGISTER.md)). Such a start takes no date's place, so both can run, and it works while the timer is held.

`lastStartByHand` tells the last one with its instance, who asked and when. It is `requested` until the engine confirmed the instance and `started` then. Who asked is stored before the engine is asked; a start that never became an instance is not told. Starts from before this record are not told either.

### The page

Operations has the tab Timers. It shows of each timer the state, who decided it, the next date in UTC and in the reader's zone, the last starts, and the open dates without an instance with their mark. A state that was older than ten minutes when the page read it is told with its date, and a next date that had passed by more than a minute as one that was due. Hold and release ask before they do anything and say what follows. A change that the engine has not confirmed is told as not done yet, and of the timer of a new version the page says that until then a version before it goes on starting instances if its timer is active. So does the page of a version that the engine has not taken yet, with a timer or without. A hold that is not confirmed has the button “Ask the engine again”, which sends the same hold of this version once more. While a timer shown is unconfirmed, the page reads the timers again every 20 seconds for as long as it is visible, and tells when the engine has confirmed the change. The answer to something that somebody did takes the focus; a reading by itself does not, and it leaves the rows and an open question where they are. The deployment form offers the choice for every file, because nobody has read the model yet, and says beside it that without a choice a held timer stays held and the timer of a new process is active unless the installation holds new ones, and that an active timer whose date has passed starts one instance at once. Where `active` was chosen and the timer is held after a loss, the answer says that the choice was not followed, and why. The start of a version with a Timer start says before the click that both can run.

### After a restored database

The platform and the engine each count the changes of a timer, and either can be put back to an older state. A higher count in the engine means that the platform is the older one, which then takes the engine's state over; a lower one never decides, and the platform orders its own state again. A hold that the engine was not told is never given up, so a timer that was released later can be held after such a restore, which its page shows. A timer that the engine lost is begun held and released then, so that no date of the time between is made up.

Only a reading shows that Temporal was put back, so every timer is read again five minutes after the last reading, an active one 30 seconds after a date of it passed. One that ended is read on as well while its version is the running one: found alive, it follows what is wanted of it. Where the running version has no Timer start, the latest timer before it that the engine knows is read in its place and ended again. In local mode this holds for up to 1,500 timers where the engine answers in a tenth of a second: one round takes up at most 100 processes, first those with an unconfirmed timer and then those read longest ago, for at most ten seconds, and the next one follows ten seconds after it. Above that number the time between two readings grows with it. A process that the engine gave no answer for rests a minute, twice as long after each further failure and five minutes at most. Each round begins with the one of them that rested longest and takes up further ones only after all the others, so none is left out, and each round grows by one such answer at most, which can take ten seconds. While many processes fail that slowly, 1,500 other timers are therefore read again within seven and a half minutes and not within five. In shared mode the family `definitions.timer-start` of the recovery Workers takes the processes in turn; one Worker makes one reading at a time, and tries a process that failed again after a pause that grows to five minutes at most. Where the engine answers in a tenth of a second, one Worker therefore keeps the five minutes for about 3,000 timers; this number is calculated and not measured. The times of the readings are the servers' and the Workers' own, so their clocks must agree to within seconds. For as long as a Temporal that was put back is not read, a timer that was held since runs there.

The look for [the engine of this environment](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#the-engine-of-this-environment) comes only every ten minutes and therefore brings no reading forward.

### A version that the engine lost

Temporal can be put back to a state from before the running version was registered. The engine then has an earlier one for the current version and would go on with that one's timer, although it was held or replaced since. The reading of the running version shows it, within the five minutes above. The platform then goes to the newest earlier version that the engine still has, whatever its own records say of that timer, and holds it on the engine's revision. It does so at every further reading, since Temporal can be put back once more, and also where the timer was active: nothing starts by itself until the process is deployed again.

`engineLacks` tells it: `version` at the running version, whose timer is unconfirmed from then on, and `laterVersion` at the one the engine runs in its place, which is in the list for as long as it does. Neither can be released, and the 409 says to deploy the process again. What was wanted of both stays stored, so a new version takes over the state of the lost one and not the hold that stood in for it. The log gets one failure when the loss is found, and none for the readings that find it again.

### Limits

- A version that the platform lost and that nobody deployed again keeps its timer, which goes on as it was and is in no list. Once a newer version is deployed, the engine refuses its next start and ends it.
- A one-shot schedule and an active timer may be meant for the same date. Both send the engine the same command, so one instance starts, whichever comes first, and the schedule ends `started` with it. A version whose dates somebody chooses by schedules is better held, since the timer starts at all the others.
- Two schedules of one date can both be live only where a restored database lacks one of them. They begin one instance, and each ends `started` with it. Their firings have one Workflow ID, which Temporal gives once, so Temporal can record nothing for the schedule whose firing comes second. That one is told by the other's firing (step 6), and stays `scheduled` for the two minutes until then.
- A Temporal that was put back can start instances of an earlier version until the first reading after it, so for up to five minutes, or longer above the number of timers stated there.
- A date whose start was under way when its timer was held may still begin its instance.

### The setting of the installation

`PLATFORM_TIMER_START_DEFAULT` is `active` or `held` and `active` when absent. It decides only for a process that is deployed for the first time by a deployment that does not say; a later change of the setting changes no stored version.

## Required evidence

The implementation retains these separating facts:

| Rule | Required evidence |
|---|---|
| `DSCHED-CAPABILITY-01` | Accepted compilation publishes exact Timer Start identity and duration; other profiles publish an empty collection; a changed Start Event or duration cannot pass stored capability equality. |
| `DSCHED-VERSION-01` | A schedule bound to version 1 fires version 1's occurrence; once version 2 is deployed it ends `refused` with `timer-start-superseded` and starts nothing; latest-version lookup and changed artifact mutations fail. |
| `DSCHED-IDEMPOTENCY-01` | An identical `PUT` and accepted-but-response-lost retry before and after action exhaustion return one schedule and one semantic instance; changed request reuse returns conflict and creates nothing. Every Schedule policy has an independent drift mutation. |
| `DSCHED-ZERO-CREATE-01` | Wrong Process, version, digest, profile, start identity, capability, body, an instant that is no occurrence, an occurrence another schedule holds, or a past due instant creates neither Schedule nor Workflow. |
| `DSCHED-HOST-01` | Exact one-action policy, Worker absence, service-returned opaque execution identity, version-1 semantic result, action exhaustion, cleanup, and replay are observed on the pinned Temporal stack. |
| `DSCHED-CANCEL-01` | Durable cancellation intent precedes pause; cancellation before create dispatch yields no host resource; cancellation during create recovers by creating the Schedule paused; a create that arrives after the cancellation, before or after the cleanup, leaves nothing that fires, and a paused one that arrives after the cleanup, recorded or not, answered or not, is deleted by its sender, who finds the row with its outcome; action winning the race yields `started` and cannot be rewritten to `cancelled`; repeated cancellation is idempotent. Only a confirmed cancellation frees the date; a date planned again starts one instance beside a late create of the cancelled schedule, a repeated request for it, a second planner and the process's own timer. |
| `DSCHED-PUBLIC-01` | Strict HTTP decoders reject extra, missing, empty, malformed, and private fields; every public response excludes all Temporal identities and checked/IL values. |
| `DSCHED-RECOVERY-01` | Crashes after intent persistence, create-dispatch persistence, host acceptance, pause, description, terminal persistence, and deletion, and a create first sent after its instant, reconcile without duplicate action; a firing whose Schedule Temporal forgot is found by its instance and is never `missed` or `cancelled` for want of it; without the instance it is `outcomeUnknown`, leaves the list readable, and can be removed; all without silent recreation, retargeting, or a database transaction spanning a network call. |

Meaningful mutations are: resolve latest at fire time; omit capability equality; reuse an ID by host Schedule ID alone; call direct Workflow start; reconstruct the execution ID from the configured base where the Schedule names it; conclude from a Schedule that recorded no Workflow that its date began nothing; publish a Run ID; mark missed from wall clock alone; delete a cancelled Schedule before its instant; cancel without pause-and-describe; and recreate a missing `scheduled` host resource.

The registered Product 2 showcase uses the public HTTP API and browser UI to deploy two exact versions, pick an occurrence from the engine's list, observe version 1's schedule refused as superseded once version 2 is deployed, and observe a version-2 schedule `started`. Test infrastructure may inspect Temporal history and replay as evidence; the product UI may not.

## Package ownership

The implementation remains inside existing architectural boundaries and uses cohesive new owners where schedule lifecycle would otherwise crowd M1 files:

| Boundary | Owner |
|---|---|
| Product 1 Timer Start capability projection | New capability owner under `packages/engine-api/src/` |
| Public platform schedule and mapped capability shapes, strict decoders, route helpers | New files under `platform/contracts/src/` |
| Platform metadata and gateway capability mapping | Existing `platform/modules/definitions/src/contracts.ts`, definition values/deployment owners, and a new engine-gateway schedule collaborator |
| Immutable schedule workflow, repository contract, reconciliation, and HTTP routes | New files under `platform/modules/definitions/src/` |
| Definition capability schema replacement and schedule persistence | Existing `sqlite-definition-repository.ts` plus new `sqlite-definition-schedule-repository.ts` under the definitions module |
| Product-facing compile/schedule gateway | New schedule collaborator under `platform/foundation/engine-gateway/src/` |
| Exact-version Schedule preparation | New cohesive owner under `packages/engine-api/src/` |
| Handle-free Schedule create/describe/pause/delete | New cohesive owner under the deleted `packages/temporal-adapter/client/src/`; today [`schedule-client.ts`](../packages/temporal-host/src/schedule-client.ts) |
| Server assembly | Existing composition root only |
| HTTP-only schedule UI | New panel and API collaborator under `platform/apps/web/src/` |
| Runnable M2 acceptance | New `showcase/m2-definition-scheduling/` package |
| Product/Temporal dependency policy | Existing `scripts/temporal-package-boundary.ts`, `scripts/temporal-package-boundary.test.ts`, and `scripts/platform-product-boundary.test.ts`, with planted rejections for any scheduling import outside the exact gateway/client subpath |

The existing definition route, definition metadata/deployment/value owners, SQLite definition repository, start service, engine-gateway index, engine-api index, Temporal-client index, boundary-policy guards, and composition root receive only bounded wiring, schema replacement, mappings, or exports. No production Workflow, Worker, semantic core, BPMN source, Lean, CIB runner, or differential owner changes.

## Required, optional, and excluded functionality

Required in this increment:

- exact Timer Start capability publication and persistence;
- one-shot exact-version creation, listing, lookup, reconciliation, pre-start cancellation, and terminal cleanup;
- strict public API and HTTP-only React client;
- accepted-but-response-lost and concurrent idempotency;
- explicit bounded missed-run policy;
- private service-returned execution addressing;
- one registered M2 showcase and live Temporal evidence.

Optional only after the required contract is green:

- display formatting beyond the canonical instants;
- manual refresh convenience in addition to ordinary query refetch;
- an operator-readable opaque integrity incident message that adds no private identifier.

Excluded from the one-shot schedule:

- recurrence, cron, calendar forms, backfill, jitter, overlap selection, pause/resume controls, mutable schedule updates, or silent replacement;
- scheduling the latest version, retargeting after deployment, or changing a stored action;
- Message Start routing, broker delivery, correlation, fanout, payload, or retries;
- instance search, task list, forms, authorization provider, tenancy, or platform read-model expansion;
- public Temporal Schedule, Workflow, Run, task-queue, history, or retry data;
- Process cancellation after start, incidents, migration, or Continue-As-New;
- new BPMN source admission, profile semantics, IL operation, runtime state, command, observation, Lean proof, CIB claim, or A12 surface.

Only the operations group plans a start for a date or cancels it, as the [human work specification](BPM-PLATFORM-HUMAN-WORK-SPEC.md#current-actor-and-authorization) has it. This increment selects no authentication or authorization provider.

## Acceptance and stop conditions

The increment is accepted when the public API, web client, exact SQLite recovery path, engine gateway, live Temporal witness, and M2 showcase pass their focused gates; every planted mutation reaches its declared discriminator; the platform tree still consumes the engine only through the gateway; the engine gate passes with the platform tree absent; and the complete repository gate is green.

Stop and correct this specification if:

- Product 2 must inspect a checked node, IL operation, Process Workflow Query, or Event History to decide schedule meaning;
- an existing schedule can observe a newer definition version;
- accepted-but-response-lost recovery cannot distinguish the exact stored action from an ID collision;
- the service does not expose enough state to decide cancellation versus a winning action;
- an execution identity must be reconstructed rather than returned by the service;
- a missed run can be decided only from local wall clock;
- a public response must expose a Temporal identifier;
- implementation requires a new semantic transition, Workflow, Worker, dependency, or CIB relationship.

## Owner decisions

The approval set is:

1. one exact-version, one-shot Timer Start schedule, not general cron;
2. an additive engine-published Timer Start capability collection;
3. public identity `(processId, version, scheduleId)`, a complete strict item/list/error wire contract, and `PUT` idempotency;
4. an immutable engine-listed occurrence, fired at the first whole second not before it, and explicit 60-second catch-up (revised 2026-11-11 from whole-second activation plus duration);
5. private intent-first creation and cancellation persistence plus phase-aware exact describe-and-compare recovery;
6. service-returned execution identity retained privately and never reconstructed or published;
7. pre-start pause-describe-delete cancellation, with started winning every race;
8. terminal host Schedule cleanup after durable state;
9. no latest-version lookup, replacement, recurrence, message ingress, instance search, or semantic change.

## Independent cold-review receipt

| Stage | Review target | Isolation | Verdict | Correction audit |
|---|---|---|---|---|
| Proposal | `a4fd274` | `fork-turns-none` | `approve-with-required-edits` | `e2814a5` |
| Semantic checkpoint | `5a0f087` | `fork-turns-none` | `approve-with-required-edits` | `6c52442` |
| Closure | `2b5cc40` | `checkpoint-reviewer-warm` | `approve` | `not-required` |

The cold review of `a4fd274` returned `approve-with-required-edits` across five bounded findings. First correction `5e5c89e` closed the root mechanisms but left three phase and response contradictions. Second correction `e2814a5` closed those residuals, and the same reviewer approved it without another finding. The semantic checkpoint review of `5a0f087` found four bounded lifecycle and ownership defects. Correction `6c52442` closed them, and the same reviewer approved the correction without another finding. The same reviewer approved closure target `2b5cc40` after the continuity manifest reproduced selected-account, contract, exclusion, and evidence bytes at SHA-256 `7bb974e465579dd9fc0e3eda6fcb6eee30b69e3f269dc0cae5b256257657cd0f`; the closure review reported no findings.
