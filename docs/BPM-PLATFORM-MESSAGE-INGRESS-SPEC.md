# BPM platform Message Start ingress specification

## Status

**Implemented, closure-reviewed, evidence-closed, and graduated.** The exact public PUT/GET routes, production server composition, HTTP-only exact-version UI, live response-loss and Worker-replacement witness, and browser acceptance implement the approved contract without changing BPMN meaning. Closure target `f13b01f` passed the complete repository and M2 showcase gates; the checkpoint reviewer approved correction targets `9e9a3a3` and `875b1e5`. The increment changes no semantic profile, checked graph, Semantic Process IL, runtime state, command, observation, Workflow definition, or Lean theorem.

The implemented [shared-persistence addendum](BPM-PLATFORM-SHARED-PERSISTENCE-AND-PROJECTION-PROPOSAL.md) preserves the exact publication state machine and no-redispatch boundary in PostgreSQL and moves autonomous reconciliation into one bounded lease-fenced Message Start family. An `accepted` retained row republishes its exact confirmed identity without definition, artifact, or Product 1 work. API replicas share the row and never reconcile it during readiness or request-wide startup. The SQLite epoch and startup passages below describe local mode only.

The [BPM platform proposal](BPM-PLATFORM-PROPOSAL.md) owns the product boundary, [ARCHITECTURE.md](ARCHITECTURE.md) owns package direction, the [Message Start Event specification](kernel/semantics/SUBSCRIPTIONS-SEMANTICS-SPEC.md) owns semantic and direct-host meaning, and [PLAN.md](PLAN.md) owns sequencing.

## Product question

What is the smallest public Product 2 contract that publishes one payload-free Message Start against one exact deployed definition version, retries without creating a second semantic Process instance, reports the truthful outcome after ambiguous host delivery, and exposes no Temporal identity or new BPMN behavior?

## Selected increment

Product 2 adds one global publication resource identified by a caller-owned `publicationId`. The request selects exactly one deployed definition version and one complete registered Message Start capability. The platform validates the exact stored artifact and capability, reserves one semantic Process-instance identity, and asks Product 1 to start the existing semantic-lifetime Workflow with the existing `TriggerMessageStart` stimulus.

One publication has exactly one target and at most one accepted Process instance. There is no fanout, subscription registry, broker selection, tenant routing, payload, correlation, running-instance delivery, recurrence, cancellation, deletion, or list operation. A later fanout feature requires its own target-set authority, parent and child receipts, partial-failure semantics, and deduplication policy rather than widening this resource implicitly.

## Public engine capability

Product 2 must not inspect a checked Message Start node or `initiateMessage` operation. Accepted compilation therefore widens the existing Product 1 capability projection:

```ts
type EngineOperationMessageChannel = DeepReadonly<{
  kind: "operationMessage";
  interfaceId: string;
  interfaceOperationId: string;
  messageId: string;
}>;

type EngineDirectMessageChannel = DeepReadonly<{ kind: "directMessage"; messageId: string }>;

type EngineMessageStartCapability = DeepReadonly<{
  startEventId: string;
  channel: EngineOperationMessageChannel | EngineDirectMessageChannel;
}>;

type EngineDefinitionStartCapabilities = DeepReadonly<{
  messageStarts: readonly EngineMessageStartCapability[];
  timerStarts: readonly EngineTimerStartCapability[];
}>;
```

A definition publishes each Message start with its exact Start Event and its complete channel, and an empty `messageStarts` collection where it has none. A Message start that names an Operation has the operation-addressed channel. One that names only its Message, as nearly every model made for CIB Seven does, has the direct channel, which holds the `id` of the Message and not its name. Product 2 requires exactly one capability equal to the request before reservation, so the channel of another version, of another Start Event or with an Operation that the model does not name is refused with `422` and starts nothing. Several Message starts of one definition are several capabilities. Under `bpmn-2.0.2` two of them can have the same channel, and the Start Event in the request then decides; a CIB profile refuses two starts whose Messages have the same name (`message.duplicateName`), as CIB Seven does.

A start that names no Message at all is refused at deployment (`message.unspecified`), and so is one whose Message has no name under a CIB profile (`message.unnamed`). Each of these refusals says what to change in the model.

A Message start that stores what its Message brings (`dataOutput`) deploys, and every publication to it is refused with `message-payload-required`, since a publication carries no content yet. That is no reason to refuse the version, whose other Start Events work. Its deployment, and later `GET …/versions/{version}/notices`, answer with the notice `platform.messageStartNeedsContent` for each such Start Event, whose `detail` says so in a sentence and what to change.

People know a Message by its name, and the channel identifies it. `GET /api/v1/definitions/{processId}/versions/{version}/notices` therefore tells the names of the Messages that start a process, as `messageNames: [{ messageId, name }]`, also of versions deployed long ago. The field is absent where no such Message has a name that the engine reads as a fixed text, an empty or blank one included. The page shows the name beside the `id`, and offers the choice where there are several starts. Where the names cannot be read it says so and offers to read them again. After a publication it opens the started instance, and a further publication begins in an empty form with a new `publicationId`; one whose outcome is not known yet stays named above that form until an answer decides it.

The platform engine gateway maps this Product 1 value into a platform-owned capability with the same public fields. `platform/contracts` never imports Product 1. `DeployedDefinitionVersion`, definition-module metadata, SQLite definition rows, and embedded definition snapshots widen atomically from exact `{ timerStarts }` to exact `{ messageStarts, timerStarts }`.

The repository remains pre-release. A new shared `database-schema-epoch.ts` owner sets one SQLite `user_version` epoch only for an empty definitions database and requires that epoch before any definitions, schedule, or publication repository creates or reads a table. A database with existing Product 2 tables and the prior epoch fails at construction with `DefinitionSchemaResetRequiredError`. Construction-time fixtures retain both an old definition row and an old terminal schedule row containing `{ timerStarts }` and require the actionable reset error. No compatibility decoder infers `messageStarts: []`, and no old Timer Start schedule row survives construction for later failure.

## Public contract

The global public identity is `publicationId`, a caller-owned nonempty well-formed Unicode value encoded as one URI segment, of at most 1,024 UTF-8 bytes in a `PUT`. The body is closed and repeats the complete immutable target so retry comparison does not depend on a mutable route context:

```ts
type PublicOperationMessageChannel = Readonly<{
  kind: "operationMessage";
  interfaceId: string;
  interfaceOperationId: string;
  messageId: string;
}>;

type PublicDirectMessageChannel = Readonly<{ kind: "directMessage"; messageId: string }>;

type PublicMessageStartCapability = Readonly<{
  startEventId: string;
  channel: PublicOperationMessageChannel | PublicDirectMessageChannel;
}>;

type PutMessageStartPublicationRequest = Readonly<{
  definition: Readonly<{
    processId: string;
    version: number;
  }>;
  messageStart: PublicMessageStartCapability;
  businessKey?: string;
}>;

type MessageStartPublicationBase = Readonly<{
  publicationId: string;
  definition: DeployedDefinitionVersion;
  messageStart: PublicMessageStartCapability;
}>;

type MessageStartPublication =
  | (MessageStartPublicationBase & Readonly<{
      status: "pending";
      instance: null;
    }>)
  | (MessageStartPublicationBase & Readonly<{
      status: "accepted";
      instance: PublicProcessInstanceIdentity;
    }>)
  | (MessageStartPublicationBase & Readonly<{
      status: "indeterminate";
      instance: null;
    }>)
  | (MessageStartPublicationBase & Readonly<{
      status: "refused";
      instance: null;
      refusal: EngineRefusal | null;
    }>);
```

`accepted` means that the start at the reserved private address committed and was answered for, its waits registered and its Signals answered by the population, and that Product 2 persisted that result. Immediate acceptance comes from the start's own answer. Recovery acceptance comes from a retained Workflow with the expected type, task queue, address, and private intent marker whose own snapshot says the same of its start, plus the production-constructor invariant. The retained description does not independently prove the transmitted Workflow arguments or policies. A Worker therefore polled before anything is `accepted`, and the Process took its first step; `accepted` does not mean that the Process completed. `pending` means that the durable intent has not yet reached a truthful terminal delivery classification. `indeterminate` means that a start call may have reached Temporal but no retained execution is available to establish acceptance. It is a non-success result and exposes no Process-instance identity. `refused` means that the engine took the start and refused it, so that nothing runs and the `publicationId` is used up; `refusal` says why, as for [a direct start](BPM-PLATFORM-HUMAN-WORK-SPEC.md#a-start-that-the-engine-refused).

The platform privately reserves a semantic Process-instance identity before host dispatch. It exposes that identity only after `accepted`; a reservation or ambiguous call is not a public Process instance. No response contains a Workflow ID, Run ID, task queue, Memo, command ID, checked graph, Semantic Process program, SDK handle, or Event History fact.

## HTTP surface

The definitions module adds exactly two routes:

| Method | Route | Meaning |
|---|---|---|
| `PUT` | `/api/v1/message-start-publications/{publicationId}` | Reserve and deliver one immutable exact-target publication, or return the same resource after an identical retry. |
| `GET` | `/api/v1/message-start-publications/{publicationId}` | Reconcile and return the durable publication resource. |

`PUT` accepts exactly `application/json`, applies a 7168-byte body ceiling, which holds the longest business key also where every character of it is written as an escape, and uses the existing canonical JSON response media type. The first confirmed acceptance returns `201`; an identical retry of an accepted item returns `200`; pending or indeterminate delivery returns `202`; a refused start returns `422` with the publication as its body, whereas every other `422` has an error body and stored nothing. `GET` returns every public state as `200`, a corrupt row as `500/internalFailure`, and an unknown publication, or one whose address the engine holds for another start, as the existing `404/notFound` body.

A `PUT` asks the engine before it stores the publication. A `GET` meanwhile is answered with `503/startUndecided` and `Retry-After`, not with `404`, for as long as the server works on that request, also after its caller got no answer in time. Each server knows only its own requests, so with several behind one address, after a restart, or before the whole request arrived, the `GET` can still answer `404`. Its message therefore says that the request may still be under way, and to send the same `PUT` again, which tells what became of it. A direct start has no `GET`.

A request can name a [business key](BPM-PLATFORM-HUMAN-WORK-SPEC.md#business-keys) of 1 to 255 characters for the instance, as a direct start can; any other is answered with `422/invalidRequest` and a sentence that says so. The key belongs to the engine's intent of the start and is stored with the publication, so a repeat and a recovery send the same one. A start without a key has the intent it had before there were keys. No answer about the publication contains the key, since everybody who has the `publicationId` can read one.

Reusing a `publicationId` with any changed public definition version, Start Event, channel member, or business key, one added or left out included, returns `409` with the existing `{ error: { code: "conflict", message } }` shape. The message says that nothing was started, that a retry needs the original details, and that a new `publicationId` starts another instance. Where the engine refused the stored start, it says that instead, and that corrected details need a new `publicationId`. The same `publicationId` sent by another person is a `409` too, also with the same details: the message says that another person used it, names nobody, and sends whoever made the start under another name to the operations group with the ID. While the stored publication is not accepted, the engine is asked first whether it retained the intent of this request, since the row may be the wrong one [after a restored database](BPM-PLATFORM-HUMAN-WORK-SPEC.md#a-start-repeated-after-the-database-was-restored); then the request takes the row's place and is answered with `200`. Otherwise it changes nothing. A publication whose address the engine holds for another start is answered with `409` too, with a message that says where it is known that the definition version had another file, semantic profile or overlay then. A stored row whose semantic identity or command is not the one its publication derives, whose capability its own stored definition does not publish, or, before acceptance, whose stored definition is not the catalog's is corrupt: an integrity failure that returns `500/internalFailure`, never a public conflict. So is fingerprint protocol or fingerprint drift, but only while the row is `reserved`: afterwards the start may have been sent, and what the engine compiles later says nothing about it. A host address derived for another engine population also returns `500/internalFailure`, but may be the reading platform's own configuration and leaves the row unchanged. An unknown exact definition returns `404/notFound`. Malformed route identity, JSON, or exact keys return `400/invalidRequest`. A definition that does not publish exactly the selected complete capability returns `422/invalidRequest` before reservation and before any Workflow call, and so does a definition version the engine has not registered, with a message that says so: the same publication succeeds once the version is registered. Oversized input returns `413/payloadTooLarge`, unsupported media returns `415/unsupportedMediaType`, and unexpected persistence/service failure returns `500/internalFailure` without exposing private evidence.

Once the instance of a publication has ended and its data was [deleted](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#deletion-of-ended-instances), `PUT` and `GET` answer 410 `instanceDeleted`, also where the publication itself is deleted: the instance's identity follows from the `publicationId`, and a note of it stays [for 400 days at least](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#how-long-the-note-of-a-deleted-instance-stays). So a repeat begins no second instance, which the engine, having forgotten the first, would not prevent. Once the note is gone, `GET` answers 404 and a repeat begins a second instance, so a sender must use a new `publicationId` by then. Each `PUT` and `GET` therefore reads that note by its key, after the publication. No release can delete an instance yet.

There is no `DELETE`, collection route, replacement, retry-reset, or operator override. Accepted and indeterminate rows are durable tombstones. A caller who wants another legitimate Process instance uses another publication ID and creates another resource. The web page [keeps the publication ID of a publication without an answer over a reload](BPM-PLATFORM-UI-DESIGN-SPEC.md#requests-without-an-answer-and-second-presses), and tells of a dropped connection that the same ID asks what became of it and another ID can start a second instance.

A start that the engine tells nothing of, after it may have been sent, or that gets no answer [within 24 seconds](../platform/apps/server/README.md#running-the-server), is answered with `503/startUndecided` and `Retry-After`, by `PUT` and `GET`, as a [direct start](BPM-PLATFORM-HUMAN-WORK-SPEC.md) in that state is. The same request again cannot start a second instance. `503/operatorNeeded`, without `Retry-After`, tells by `PUT` and `GET` that the engine cannot take the start before whoever runs the platform acts, as of a direct start. The message says what is known after the failure, as there: that the publication is stored and unsent, so that it is sent once the engine takes it and another `publicationId` would start a second instance; that neither the platform nor the engine knows a start with this ID; or only that this request stored and started nothing. The limit for an engine that stands for another reason holds here too.

## Messages sent by their names

This is the way for a program that sent its Messages to CIB Seven's `/message`: it names the Message as the model does, and no version, Event or `id`. It reaches every wait and every Message start of a model under a CIB profile. A model under `bpmn-2.0.2` addresses its Messages by the channel, which the two other routes of this document serve.

| Method | Route | Meaning |
|---|---|---|
| `PUT` | `/api/v1/messages/{commandId}` | Sends the Message, or answers what became of it where it was sent before |
| `GET` | `/api/v1/messages/{commandId}` | Tells what became of it, and sends nothing |
| `GET` | `/api/v1/messages` | Lists the Messages sent last, for the operations group |

`commandId` is an identifier of 1 to 255 characters that the sender chooses, one for each Message, such as the payment's own number. The body is one JSON object of at most 64 KiB:

```ts
type SendMessageRequest = Readonly<{
  name: string;
  receivers: "waitingOrStart" | "waiting" | "start";
  businessKey?: string;
  processInstanceId?: string;
  match?: readonly VariableBinding[];
  matchLocal?: readonly VariableBinding[];
  variables?: readonly VariableBinding[];
}>;
```

- `receivers` says whom the Message may reach: an instance that waits (`waiting`), a process that begins with it (`start`), or first the one and, where none waits, the other (`waitingOrStart`), which is what CIB Seven does. There is no default, since one would begin a process for a sender who meant an instance, or begin none.
- An instance receives the Message only where everything given agrees: its business key, its identifier, the values of its variables (`match`) and those of the waiting step itself (`matchLocal`). `processInstanceId` goes with `waiting` alone, so that no process begins in place of an instance that no longer waits. A list of texts cannot be matched.
- `variables` go to the receiver. A process that begins has the `businessKey` as its own.
- The names in each list ascend strictly, as in a start. A member that the platform does not know is refused with a sentence that says what to write instead, for each of CIB's names too. One ignored in silence could bring a payment to the wrong order.

The answer to the first two requests is the whole Message, `{ commandId, sentAt, name, receivers, result }`, under the status of its `result.kind`:

| Status | `result.kind` | What it means | What a sender does |
|---|---|---|---|
| `200` | `delivered`, `started` | Done. `instance` tells which one. With `signalsUnderWay` the Signals that this step threw are still on their way; the engine brings them to their end by itself | Nothing |
| `409` | `noReceiver`, `severalReceivers` | Nobody waits for it, or several do and nobody received it | Look for the cause. Only a new identifier can end otherwise |
| `409` | `noLongerWaiting` | The one that matched went on before the Message reached it | The same |
| `409` | `instanceFull`, `instanceSilent` | The instance had done as much as it may at one stretch, or does not answer | Look at the instance, which can [very rarely have received it all the same](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#a-refused-sending-that-arrives-late), before a payment is sent under a new identifier |
| `409` | `engineUnable` | Nobody received it for a reason that lies in the engine, and its content is right. `code` says which: under `host.population.historyBudget` the search for its receiver was more than the engine holds at once, and under `host.population.deploymentLost` [a process that it may begin has lost its deployed version](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#lost-deployments) | Send the same content under a new identifier: in the first case with `receivers` as narrow as possible, in the second once whoever runs the platform has deployed that process again |
| `422` | `refused` | The engine does not take this content; `refusal` says why | Change it, and take a new identifier |
| `503` with `Retry-After` | `undecided`, `notTaken` | Nobody knows yet, or the engine had no room. The platform asks the engine for the answer, and never sends the Message again by itself | Send the same request again, which cannot deliver it twice |
| `503` | `operatorNeeded` | The engine cannot decide before whoever runs it acts | Tell them, and send the same request again after that |
| `503` | `mayHaveBeenDelivered` | Nobody will find out any more, and it is never sent again | Look at the instance, then decide about a new identifier |

Only a Message that did something is answered with a status of success, so that a program that reads the status alone takes no other for it. An error without a Message has the usual body: `400` for a request that cannot be read, `403`, `404`, `405`, `413`, `415`, `500`, and `409/conflict` for an identifier that belongs to another Message. Under each of them nothing was sent by that request, but for one: a `500` with the sentence "The request got no answer in time. It may still take effect." Send the same again after it, as after `undecided`.

**An answer stands.** The first answer of the first three statuses is kept with the identifier and is given to every repeat, also once somebody waits: yesterday's Message that is repeated late never reaches today's order. Two requests are the same where the members they give are equal; the order and the spaces of the JSON do not count, and a member left out differs from an empty one. Another content, or another person, under a known identifier is `409/conflict`, also while the first sending is open. So whoever may only begin processes can learn that an identifier is taken, and nothing else of its Message.

**Who may.** Everybody who is signed in may begin a process (`start`). Reaching an instance that waits takes the operations group, and so do the list and asking for a Message that another person sent; anybody else is told `403` and `404`. The person is stored with the Message and is not told to the engine.

**The list** answers `{ messages, next }` with at most 50 Messages, the one sent last first, each as above and with `sentBy`, its person, and `businessKey`. One without an answer is `undecided`, also where its sender was told `notTaken` or `operatorNeeded`: it may never have reached the engine, and then only its sender can send it again. `next` is the place at which the page ends, `null` where no older ones are, and `GET /api/v1/messages?before={sentAt},{commandId}` goes on from there, each part encoded for an address; what is sent meanwhile moves nothing. Of a name that is longer than 200 characters the list gives these and `…`. `unnamed` counts the records of this page that cannot be read. Each page is read through an index, however many Messages there are.

**The web page** sends and lists them under [Operations → Messages and Signals](BPM-PLATFORM-UI-DESIGN-SPEC.md#messages-preflight), with an identifier that it makes for each Message and keeps in the tab until an answer stands.

### How a sent Message is kept

Before the engine is asked, one row is written with the identifier, the person, the name, `receivers`, the business key, the names of the variables, a digest of the whole request and the one by which the engine tells its content from another, never a value. The first answer completes it. `undecided`, `notTaken` and `operatorNeeded` are no answers and leave it open.

- **A request waits at most 24 of its 30 seconds** for the engine, and is answered with `undecided` then. Its sending goes on and stores what comes of it. Where a receiver's step throws a Signal, the answer comes ten seconds after that step at the latest, with `signalsUnderWay`, or as `undecided` at the end of the request if that is sooner.
- **A server that ends** before or during the sending loses nothing that is sent again: the next one sends the same under the same identifier, and the engine acts on that once. Where nobody sends again, the recovery Workers, or the local server itself, ask the engine for every open row when it is 30 seconds old, and again each time it has become twice as old, at least every hour. They cannot send it, since no value is kept.
- **An open row that is as old as Temporal keeps ended Workflows, less one hour,** is not sent again. Whoever comes first, its sender or the recovery, asks the engine a last time and stores what it says; where it knows nothing of the Message, the row becomes `mayHaveBeenDelivered`. Where that question fails, the row stays open and is asked for again. The engine could act a second time from then on. This also ends a Message that never reached the engine, since the platform does not tell the two apart.
- **A row goes once ended instances are [deleted](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#deletion-of-ended-instances):** with the instance that its answer names, and where it names none, after the default days of that setting. The row of a Signal goes after these days too, whoever it reached. None goes before Temporal has forgotten the answer, and without default days both stay. From then on `GET` answers 404, the list leaves it out, and the same Message or Signal under the same identifier is sent again. So whoever repeats one must do it within these days, or under a new identifier on purpose.
- **After Product 2's database was put back** from a backup, a Message sent since has no row. The same request gets the engine's own answer, for as long as Temporal keeps it, and is delivered a second time after that. Another content under the same identifier is `409/conflict`, as before, and never takes over the first one's answer. The engine does not know the person, so somebody else who sends the same content gets the first answer too. [The guide](BACKUP-AND-RESTORE-GUIDE.md#what-programs-send-again) says what to send again when Temporal was put back as well.

**What it costs.** A Message that is answered within 30 seconds takes two statements on one row, and no question of the recovery; an open one takes one more for each question. The recovery asks for up to 50 open rows in one step, five at a time, and takes each only when it asks for it, the one due longest first, through an index of the open ones alone. So questions that hang or fail each time keep no other row from its turn: of 50 rows with five that hang and five that fail, each is asked for within three steps, in whatever order they stand. In general a step ends after five failures in a row, so failing rows that stand together before a good one cost it one step for about every five of them, with pauses of up to five minutes between the steps. The rows are not deleted yet; 300 Messages a minute would be about 430,000 rows a day.

**How many a minute the engine delivers is less than that today.** It delivers one Message after another, and looks for the receiver of each among the instances that wait for the name. Measured once, on 2026-12-27 on a development server with Messages that have a correlation key ([figures](kernel/ARCHITECTURE-SPEC.md#population-ingress)), one took 0.45 s where one instance waited, 2 s where 300 did and 6.8 s where 3,000 did: about 130, 30 and 9 a minute. Messages sent by their name were not measured. Above the rate nothing is lost: a sender reads `undecided` or `notTaken` and sends the same again. The owner decided on 2027-01-01 that the engine must grow with more Workers ([owner intents](OWNER-INTENTS-REGISTER.md)).

CIB Seven answers `204`, or `200` with the result where it is asked for, and `400` for none and for several, and keeps no identifier: a program that is cut off there does not know whether its Message arrived. It looks for a start also where `processInstanceId` is given, which it ignores then.

## Signals sent by their names

This is the way for a program that sent its Signals to CIB Seven's `/signal`. A Signal goes to everybody at once: every instance that waits for its name, in every version and whoever started it, and every process whose newest version begins with it. CIB Seven checks the sender's rights for each receiver before it notifies the first one. Here the operations group may send to all of them, and nobody else may send a Signal at all. A program that sends Signals therefore signs in as a member of that group.

**A name never reaches a model under `bpmn-2.0.2`,** whose Signals are told apart by their namespace and `id`. The platform has no other route for those. Nothing in the answer tells that such a model waits for a Signal of the same name; the page says so before each Signal.

| Method | Route | Meaning |
|---|---|---|
| `PUT` | `/api/v1/signals/{commandId}` | Sends the Signal, or answers what became of it where it was sent before |
| `GET` | `/api/v1/signals/{commandId}` | Tells what became of it, and sends nothing |
| `GET` | `/api/v1/signals` | Lists the Signals sent last |

All three take the operations group, at every request anew, and anybody else gets `403`, which does not say whether there is such a Signal. That holds for a sender who has left the group too, since the answer names instances of everybody. The body is one JSON object of at most 64 KiB, and `variables` go to every receiver:

```ts
type SendSignalRequest = Readonly<{ name: string; variables?: readonly VariableBinding[] }>;
```

CIB's `executionId`, `tenantId` and `withoutTenantId` are refused by their names with `400`, as is every other member that would narrow the receivers. Ignored in silence, each would turn a Signal for one receiver into one for all. To reach one instance, send a Message, for which its model has to wait.

The answer is `{ commandId, sentAt, name, result }`:

| Status | `result.kind` | What it means | What a sender does |
|---|---|---|---|
| `200` | `broadcast` | Done and stored by the engine, also where some did not take it or nobody was there. The numbers below say who did | Read the numbers, and do not send it again for those who failed: it would reach all others once more. With `cutShort`, first [correct or end those who failed](#who-did-not-take-a-signal), and then send a new one for those left out |
| `422` | `tooManyReceivers` | More than 1,000 would have received it, so nobody did | Nothing helps but fewer who wait for one name |
| `422` | `refused` | The engine does not take this content, and nobody received it; `refusal` says why | Change it, and take a new identifier |
| `409` | `instanceSilent` | An instance that may be waiting did not answer, so nobody received it | Look at the Incidents page, and send it under a new identifier after that |
| `409` | `engineUnable` | Nobody received it for a reason that lies in the engine; `code` says which | Tell whoever runs the platform, and send it under a new identifier after that, since the old one keeps this answer |
| `503` with `Retry-After` | `undecided`, `notTaken` | As for a Message | Send the same request again, which reaches nobody twice |
| `503` | `operatorNeeded`, `mayHaveBeenDelivered` | As for a Message | As for a Message. Under a new identifier a Signal reaches everybody anew |

`broadcast` counts one for each waiting step: `delivered` went on, `started` began, `noLongerWaiting` went on or ended before the Signal came to them, and `failed` stayed as they were, whom `failedReceivers` [names](#who-did-not-take-a-signal), each by its `instance` or by the `startEventId` of the process that did not begin, with the `refusal`. Each of the others moved all the same. Those whom the receivers reached with Signals of their own are counted with them, since the engine does not tell them apart. `cutShort` says that these, or many that failed, took the Signal past what one can reach, so that others were left out, whom nobody names. The one at which it ended is counted and named with those who failed. `startsNotAsked` counts the processes whose deployed version the engine [has lost](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#lost-deployments), so that nobody knows whether a Signal that a receiver sent should have begun them. Where it met such a version for the sent Signal itself, nobody was reached, and the answer is `engineUnable`.

**Nobody reached is a finished Signal.** It is kept for nobody who comes to wait later, and the identifier keeps that answer. It is also no proof that nobody waited: the engine asks the instances one after another, and can miss one that comes to the step at that moment ([CIB-LIM-0205](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0205--the-temporal-host-reads-a-populations-receivers-at-different-instants)).

**At more than 1,000 receivers** a Signal from outside reaches nobody ([CIB-LIM-0144](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0144--one-population-command-reaches-at-most-1000-receivers-its-cascades-included-and-a-scan-past-them-is-refused-for-the-cap-first)), and nobody can then send it at all until fewer wait. With long instance identifiers it is fewer, about 620 at 200 bytes each. Models whose instances wait for Signals with names of their own, one for each region for example, can be reached one group after another. Nobody is told beforehand how many wait: the platform cannot count them today, and a wrong number would mislead more than none.

Everything else is as for a Message: an [answer that stands](#messages-sent-by-their-names), the errors without a result, the list with its pages, [one row for each](#how-a-sent-message-is-kept) in the same table with the same recovery, where neither kind waits for the other, unlike in the [sending](#what-waits-while-a-signal-goes-to-many), and the 24 seconds after which a request is answered with `undecided`. A Signal for hundreds of instances can take longer than that. It goes on all the same, and the same request again tells its end. A server that ends in the middle leaves the engine at its work, or leaves the sending to whoever repeats it: nobody receives the Signal twice under one identifier, and nobody is passed over whom the engine had found. An instance that the Signal began stands in the lists about [half a minute later](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#instances-the-engine-began-by-itself).

### Who did not take a Signal

They make no incident, no list of instances tells them apart, and Temporal forgets the engine's own answer. So the platform stores them with the Signal.

- **The answer to the Signal names everybody whom the engine names as failed.** That holds for the `PUT`, its repeat and the `GET`, for everybody in the operations group, for as long as [the platform keeps the Signal](#how-a-sent-message-is-kept). Whoever still has to correct those instances copies the names before. They may take 384 KiB of JSON, which is twice what the engine's whole answer may, so the engine's own limit always comes first, whatever the length of the identifiers.
- **Where hundreds fail, the engine ends the Signal before all are reached.** A receiver that failed takes more room in its answer of 192 KiB than one that went on. Those after that wait on and are `cutShort`: nobody counts or names them, and they are found only by looking for instances that still wait at the step. Measured on 2027-01-02 with the engine in memory and receivers that all fail, with a code of 16 letters: it ended after 870 of 1,000 with UUIDs, 496 of 620 with identifiers of 200 bytes and 157 of 160 with the longest ones, of 1,024. Of 1,000 with UUIDs 500 failed beside 500 that went on, and all were reached; with 700 that fail it ended before all were.
- **After such an end, first correct or end the instances that failed, and then send a new Signal.** The engine goes to the receivers in the order of their instance identifiers each time, and to the processes that begin last. Those who failed wait on, so a new Signal comes to them first, and where they are many it ends at the same place: of 160 failing instances with the longest identifiers and two healthy ones behind them, three Signals in a row moved nobody, and the first one after 20 of the 160 were ended reached both (measured on 2027-01-02 with the engine in memory). Where a missing value is the reason, a new Signal that carries it can help too, since every receiver gets its values. Where the Signal ended for another reason and few failed, a new one gets further by itself, since those who went on no longer wait, unless a step waits for it anew each time.
- **The list of Signals names the first 20 of each,** or a page of it could have 20 MB. The web page reads the others with the one Signal when somebody presses "Show all".
- **A called instance is named with the one that has a page,** `hostingProcessInstanceId`. The platform asks Temporal for it, ten at once and for five seconds at most, so that the numbers do not wait for it. Beyond that it is `null`, and the page says how to look for it.

### What waits while a Signal goes to many

The engine hands over one Message or Signal after another, and a Signal goes from one receiver to the next. So until it is through, everything else that takes this way waits: every Message, every other Signal, also those that instances send, and every process that a Message or a Timer begins. Starts by hand, tasks, service calls, Timers inside running instances and deployments go on. At the moment in which the engine begins a new section of its history they can be turned away, and the platform sends them again.

- **About 0.1 seconds for each receiver.** Measured on 2027-01-02 on a GitHub runner with a development server of Temporal and one Worker, a Signal to 100 took 9.8 s, one to 300 took 30.5 s and one to 1,000 took 116.0 s. One to 1,001 was refused after 2.9 s, and the others waited for that time too.
- **A Message waits for as long as the Signal still needs, and for those before it.** In the same runs one Message a second was sent meanwhile. Each was carried out once. The longest waited 12.8, 32.3 and 109.1 s, and the last one was through 6.8, 16.5 and 40.3 s after the Signal. Where several come in a second, more stand in line and it takes longer; nobody measured how long.
- **A start by hand does not wait.** One a second in the same runs took 0.1 s at the median and 0.5 s at most.
- **Nothing is lost that is sent again.** Whoever sends a Message meanwhile, or the Signal itself, reads `503` with `undecided` after 24 seconds, and with `notTaken` once 256 wait, and sends the same again under the same identifier until another answer comes. In the run with 1,000 the sender of the Signal got that answer four times before its `200`. Afterwards those that waited need their own time, at [the rate of Messages](#how-a-sent-message-is-kept).
- **With very long instance identifiers** the engine can take nothing at all until the Signal has come far enough, and a start by hand is then answered with `startUndecided`.
- **A smaller limit than 1,000 would not help:** five Signals to 200 hold up the others as long as one to 1,000, and whoever has more receivers could reach nobody. The same is true of a Signal that an instance sends.

CIB Seven answers `204` and says neither how many it reached nor whom, and all receivers succeed or fail together there.

## Correlated Messages of a version

**This works only for a wait with a modeled correlation key, and so never under a CIB profile.** An Intermediate Catch Message Event or an arm of an Event-Based Gateway may have one under `bpmn-2.0.2`, with an Operation. A CIB profile refuses a modeled key at deployment (`message.correlation.modeled`, [CIB-LIM-0002](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0002-modeled-bpmn-key-and-context-correlation-is-not-executed)). Every wait without a key deploys and is left out of `GET …/correlated-messages`: `messages` is empty, the page shows no form, and a `PUT` is answered with `404`. The same is true of a Receive Task, a boundary Event and an Event Sub-Process under every profile. A waiting instance of a model made for CIB Seven gets its Message [by the name](#messages-sent-by-their-names) instead.

`PUT /api/v1/definitions/{processId}/versions/{version}/correlated-messages/publications/{commandId}` delivers a Message to the one instance of the version that waits for it with the same correlation key. Only the operations group sends one (owner, 1 January 2027): anybody else gets `403/forbidden` before anything of the request is looked at, and that answer says nothing of an earlier sending of the same command. Everybody signed in reads which Messages the version waits for. The answer is the publication under every status in this table, and `resolution` tells what became of the Message. Only a delivered one has a status of success.

| `resolution` | Status | What the caller does |
|---|---|---|
| `semantic` with `committed` | `200` | Nothing; the Message was delivered |
| `semantic` with `rejectedNoMatch`, `rejectedAmbiguous`, `rejectedNoLongerWaiting`, `rejectedInstanceFull` or `rejectedKeyUnreadable` | `409` | No instance changed. It may be otherwise later, under a new `commandId` |
| `semantic` with `refused` | `422` | No instance changed. `refusal` gives the engine's reason, as for a refused start |
| `notTaken` | `503` with `Retry-After` | Send the same request again; nothing changed |
| `indeterminate` | `503` with `Retry-After` | Send the same request again. The Message may have been delivered, and it is not delivered twice |
| `notAccepted` | `503` | Tell whoever runs the platform; this sending changed nothing and waiting alone does not help |
| `held` | `503` | Tell whoever runs the platform. The engine took the Message and stands still; it decides once when it goes on, and the same request then tells how. Under the `code` `host.population.receiverUnanswered` one step of the engine takes more than 15 minutes, which may end by itself, so send the same request again after some minutes first |

`rejectedInstanceFull` means that the instance in `target` still waits for the Message, but had done as much as the engine lets it do at one stretch, by the number of its inputs, by their size or by the work that a restart would repeat ([capacity](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#workflow-chain-capacity)). Where it waits for a service too, it takes the Message once that service has answered, and where it waits for none, a moment later, in both cases under a new `commandId`; the same one gets this answer again. A Message that ends the instance or its wait for a service is taken all the same. Very rarely the engine still takes the refused sending later ([limit](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#a-refused-sending-that-arrives-late)).

`rejectedKeyUnreadable` means that an instance of the version waits for this Message with a correlation key that has no text, and that no instance gets it meanwhile. Its `target` names that instance, or one of them where there are several, and the page opens it. It is `null` where the engine does not tell the instance within two seconds, which changes nothing else in the answer. Since the engine refuses the step that would leave an instance waiting so, this answer is a safeguard.

### A wait needs its key

A step after which an instance would wait for a correlated Message is refused as a whole while the value of the correlation key is missing, empty or no text ([semantics](kernel/semantics/POPULATION-SEMANTICS-SPEC.md#message-key-correlation)). Otherwise that one instance would keep the Message from every other one. This concerns a wait that the step opens, also in a called process, and one whose value the step takes away.

- **A model whose key is filled only while the wait is already open can no longer be started without it.** The cure is in the model: assign the number first, then wait.
- **Whoever starts, completes or publishes** is told why, with `keyMissing`, `keyEmpty` or `keyNotText`: nothing is started, the task stays open, or the instance waits on. The texts name no variable, since the engine names none and not everybody may read them.
- **A Timer or a service step** has nobody to tell, so [the step is held](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#held-steps) with `keyUnusable`, which does not say which of the three it is. What helps depends on who brings the value. Mostly it is the step itself: its handler answered with an empty number, or with none. The refused answer was not kept, so once the handler is corrected, one more attempt asks it again, and a usable answer lets the step go on, with no variable set by anybody. A handler that stores its answers needs [the stored one corrected too](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#held-steps). Where another open task of the instance sets the value, that task is completed first, and then the attempt is allowed. Only where neither can bring it is **Cancel Process** left, since Product 2 has no page that sets a variable. The engine's own interface has the command (`setEngineProcessVariables`).

The engine keeps its `semantic` answer for the `commandId`, so a repeat gets the same status and the same body. A request without an answer within the server's time limit is `503/engineUnanswered` with `Retry-After` and an error body, and the same request again is as safe as after `indeterminate`. An error body also comes with `409/conflict` for a `commandId` used with other details, and with `503/correlationUnavailable` for an installation that delivers no Messages, or where the engine has no population and the version calls processes of other files: only the engine knows which Messages those wait for. Nothing was sent then, waiting does not help, and the message says so. A program tells the two bodies apart by `resolution` and `error`. The web page [keeps the `commandId` of a Message that no answer has decided over a reload](BPM-PLATFORM-UI-DESIGN-SPEC.md#requests-without-an-answer-and-second-presses) and sends the same Message and value under it again, unless the person asks for a new command or writes another ID.

The status carries the outcome because CIB Seven's does: it answers a Message that reached no instance with `400` (`MessageRestServiceImpl.java:75-76` of the [pinned source](SOURCES.md)), so a program that comes from there reads the status alone and would take a `200` for a delivery. It is `409` here and not `400`, since the request itself is right.

## Exact targeting and no fanout

The selected target is the request's exact `(processId, version, startEventId, channel)` tuple. The platform loads only that definition version, retrieves its exact artifact bytes, recompiles through Product 1, and requires equality of source ID, source SHA-256, byte length, semantic profile, Process ID, and the complete capability collection before reservation.

Deploying a later version cannot retarget a reserved or completed publication. Matching only `messageId`, only Message plus Interface, the latest version, every matching version, or every registered capability is invalid. The decisive fixture uses two versions of one Process with the same Message and Interface but different Interface Operations and different first User Tasks; a version-1 publication after version 2 exists must start only version 1.

No current definition activation policy, tenant policy, or subscription registry owns a legitimate multi-target set. Fanout is therefore exactly one target, not a hidden loop over catalog matches. This bounded contract can later coexist with a separate fanout resource without reinterpreting publications accepted here.

## Persistent lifecycle

The publication repository stores the complete immutable request and definition snapshot, one generated semantic Process-instance identity, one private semantic command ID, one private host Workflow address, one private intent-marker protocol version and digest, and a closed internal lifecycle:

```text
reserved -> starting -> accepted
                    \-> indeterminate
reserved | starting | accepted | indeterminate -> integrityFailure
starting | indeterminate | integrityFailure -> addressTaken
every state but accepted -> accepted, as the publication whose intent the engine retained
```

`reserved` proves that no host call has been attempted. A compare-and-set to `starting` commits before any possibly transmitted start RPC. `accepted` and `indeterminate` are durable no-dispatch public terminal states, except that a later matching retained description may promote `indeterminate` to `accepted`, another start at the address ends `starting` and `indeterminate` as `addressTaken`, a retained start that did not commit ends `indeterminate`, as does the refusal of the one dispatch, known only to the process that sent it, and a proven corruption of the stored row ends either as internal `integrityFailure`. Nothing else revokes an acceptance: not a changed compiler, a changed or absent catalog entry, lost Workflow evidence, or a finding another process made before the row was accepted. A failed read or absent evidence never ends a row in any state. `integrityFailure` is a durable tombstone. The engine is asked what it holds at the address: where it refused the start, or holds nothing any more, the publication is told as `refused`, in the second case without a reason. Only a row that is corrupt itself, or whose definition is not the catalog's, returns `500/internalFailure`, except that a `PUT` whose start the engine holds is still answered by it. `addressTaken` is no publication: `GET` returns `404`, and a `PUT` is answered by what the engine retained there and sends nothing, also after the engine forgot the other start. No state transitions back to `reserved` or otherwise becomes dispatchable after `starting`.

The repository uses a new cohesive SQLite owner and table. `publication_id` is the primary key; semantic Process-instance identity and private Workflow address are independently unique. Definition and capability values are copied into the row. The implementation uses immediate transactions and compare-and-set transitions, but no database transaction remains open across a Product 1 or Temporal call.

## Reservation, retry, and recovery algorithm

The exact algorithm is:

1. Decode the route and body. An existing publication continues at step 3 by its stored state; only a new one goes through this step and the next. Load the exact deployed version and artifact bytes, recompile through Product 1, require exact stored identity and capability equality, and require the selected capability exactly once.
2. Run semantic and Temporal host admission against the exact `TriggerMessageStart` stimulus and program before reservation. A new publication also requires the engine's registration of the version, with the program the engine compiles it to now; another one is refused as `host.deployment.programChanged`, whose remedy is a new version of the document. Rejection returns `422` with zero publication rows and zero Workflow starts; a stored definition the compiler no longer reproduces is an integrity failure, also with zero rows.
3. Begin an immediate transaction. If `publicationId` exists, also because another request reserved it meanwhile, validate the stored row by itself (derived identity, command and address, and its capability in its own stored definition), then require complete immutable public-request equality, and continue from its existing state: `accepted` returns that receipt and republishes its confirmation without asking the catalog, the artifacts or the engine; every other state first requires the catalog's immutable version to equal the stored definition. Proven corruption of the row is integrity failure whatever the request asks for, since such a row says nothing about the request it once answered; a changed public field against an accepted row is conflict, and against another one unless the engine retained the intent of this request. Otherwise generate and persist the semantic instance, command, private Workflow address, intent-marker protocol version, and digest in `reserved`, then commit.
4. A `reserved` reconciler asks the engine to make the stored start ready, unless the same request has just done so. The engine compiles the version, reads the deployment it is registered under and compares the start with the stored protocol and digest, and sends nothing. A failed reading leaves the row `reserved` for a later attempt, and so does an answer that only this deployment gives: the version is not registered, the deployment does not serve what the version needs (`host.requestLoop` waits for engine support, since no setting serves it), or its byte limit or a failure of this release's parser keeps it from reading the source. The publication is then `pending`. Local startup reports such a row once and the same server asks again only for a request for it, and the shared worker asks again after a growing delay. Every other refusal, another protocol or digest among them, moves `reserved -> integrityFailure`. The reconciler of a ready start may then compare-and-set to `starting`, commit, and perform exactly one direct start call, which is the first request it makes of the engine from there on. This is the only dispatch edge.
5. A production-constructor failure of this one dispatch, before SDK invocation, moves `starting -> integrityFailure` and returns `500` without a Workflow call. The engine's verdict that the one start did not commit moves the row alike and returns `422` with the refused publication. Successful start acceptance moves `starting -> accepted`. A reader that found no start in the meantime may have left the row `indeterminate`; the answer to the one dispatch, acceptance or refusal, ends that row too without another description, as long as nothing else about the row changed and, in the shared worker, under its lease, but it never ends an accepted one. No later preparation has that effect. `WorkflowExecutionAlreadyStartedError`, timeout, cancellation, transport failure, or another error after SDK invocation does not establish success or authorize another start; reconcile by describing the existing private Workflow address and the retained start's own verdict.
6. A retained description whose Workflow type, task queue, semantic instance address, intent-marker protocol, and Memo digest all match and whose start committed and was answered for (its waits registered, its Signals answered by the population) moves `starting` or `indeterminate` to `accepted` under the separately tested constructor invariant. Such a retained start that is not confirmed yet (`pending`) leaves `starting` or `indeterminate` unchanged for a later description; one whose chain ended without committing (`notCommitted`) moves `starting` or `indeterminate` to internal `integrityFailure`, and a divergent retained description to `addressTaken`. An intent-marker protocol other than the running constructor's lies outside that invariant, so its row is described as absent, never promoted or ended by the Memo it retains ([#141](https://github.com/mbackschat/bpmn-lean-experiment/issues/141)).
7. `WorkflowNotFoundError` from an available describe call after the start may have been transmitted moves `starting -> indeterminate`, or leaves `indeterminate` unchanged, also after the start was refused because its address is taken: evidence that is missing never shows that somebody else holds the address. Any other describe failure leaves `starting` or `indeterminate` unchanged and returns `503/startUndecided`; unavailable evidence is not absence. A future `GET` or identical `PUT` may promote the item if the matching execution becomes describable, but it may not create another execution.
8. Startup of the local platform takes every open row through these steps once, within a bounded wait, before the HTTP server listens. It may dispatch only `reserved`; it applies the same describe-only rule to `starting` and `indeterminate`. A row it cannot recover, or whose identity it cannot even read, is reported by itself, stays as it is stored, and stops neither the platform nor another row. The shared worker records a row whose key it cannot read, or whose recovery key would exceed 4,096 bytes, as permanently failed under a digest of that key and serves the others. The recovery key is the JSON encoding of the `publicationId`, so an identity of more than 4,092 encoded bytes (683 characters U+0001, for example) is recovered by a request for it alone.
9. Every transition is a compare-and-set from the whole row that was judged: it reads the row under its write lock and writes nothing when any field differs, so a row whose stored intent was replaced during the dispatch is not accepted on that dispatch's answer. One that loses drops its finding: the server reads the row again and judges it anew, and the shared worker leaves it to a later pass. A finding made before an acceptance therefore cannot revoke it, in either store and in either order of the two. Identities are stored and read back exactly, a U+FEFF at the beginning included, and a row the store returns under another `publicationId` than the one asked for is an integrity failure of the reading: nothing is written to it, sent for it or answered from it.

This state machine is intentionally at-most-once after the dispatch boundary. It prevents resurrection when Temporal accepted the start, the response was lost, the platform stayed down, and retention later removed the closed execution. Those facts are observationally identical to a request that never reached Temporal. The platform cannot truthfully manufacture an accepted receipt or retry without duplicate risk, so it retains `indeterminate`.

## Closed delivery failure matrix

| Event | Durable row after the attempt | May dispatch? | HTTP result |
|---|---|---:|---|
| Unknown definition, malformed request, capability/admission mismatch, or a version the engine has not registered or registered with another program, before reservation | no row | no | existing `400`, `404`, or `422` body |
| Existing publication with changed public request fields | existing row unchanged | no | `409/conflict` |
| The same, not accepted, and the engine retained the intent of the request at the address | `accepted` as the requested publication | no | `200` |
| Stored semantic identity, command or selected capability is corrupt, in any state | `integrityFailure` | no | `500/internalFailure` |
| Stored definition is not the catalog's, before acceptance | `integrityFailure` | no | `500/internalFailure` |
| The engine refuses the version of a `reserved` row for itself, or protocol or digest drift of that row | `integrityFailure` | no | `500/internalFailure` |
| The engine prepares or compiles the version differently after `starting` | judged by the stored intent alone | no | the applicable describe result below, or the `accepted` receipt |
| The catalog cannot be read or does not answer the exact version, before acceptance, or the address belongs to another engine population, in any state | row unchanged | no by this attempt | `500/internalFailure` |
| Reservation or `reserved -> starting` commit fails | no row or prior `reserved` row | only a later successful `reserved -> starting` CAS | `500/internalFailure` |
| The version's registered deployment of a `reserved` row cannot be read for the moment | prior `reserved` row | yes, by a later attempt | `500/internalFailure` |
| The engine has no population or lost the record that names the version's deployment, before reservation | no row, or the one another request stored meanwhile | no | `503/operatorNeeded`, or the answer of that row |
| The engine has no population or lost the record that names the version's deployment, or only the deployment keeps a `reserved` row back: the version is not registered, what it needs is not served or waits for engine support, or its source is over the byte limit or fails in this release's parser | prior `reserved` row | yes, by a later attempt | `503/operatorNeeded` |
| Start returns success after a reader left the row `indeterminate` | `accepted` | no | first resource `201`, identical retry `200` |
| Production constructor fails before SDK invocation | `integrityFailure` | no | `500/internalFailure` |
| The engine answers that the one start did not commit, whether or not a reader left the row `indeterminate` meanwhile | `integrityFailure` | no | `PUT` `422`, `GET` `200`, both `refused` |
| Start returns success and `accepted` persistence succeeds | `accepted` | no | first resource `201`, identical retry `200` |
| Start returns success but `accepted` persistence fails | prior `starting` row | no | `500/internalFailure`; later describe-only reconciliation |
| Start throws `WorkflowExecutionAlreadyStartedError`, timeout, cancellation, transport, or another post-invocation error | `starting` | no | continue immediately to describe; otherwise the applicable describe result below |
| Describe returns matching type, task queue, address, protocol, and Memo digest, and the start committed and was answered for | `accepted` | no | first resource `201`, existing resource `200` |
| Describe returns that matching retained start not confirmed yet | prior `starting` or `indeterminate` row | no | `PUT` `202`; `GET` `200` |
| Describe returns that matching retained start ended without committing | `integrityFailure` | no | `PUT` `422`, `GET` `200`, both `refused` |
| Describe throws `WorkflowNotFoundError` | `indeterminate` | no | `PUT` `202`; `GET` `200` |
| Describe fails for authentication, deadline, transport, service, decoding, or another non-not-found reason | prior `starting` or `indeterminate` row | no | `503/startUndecided` |
| The one dispatch or a describe finds another start at the address | `addressTaken` | no | `PUT` `409/conflict`; `GET` `404` |
| Describe under an intent-marker protocol other than the running constructor's | `indeterminate` | no | `PUT` `202`; `GET` `200` |
| A transition finds the row moved by another process | that row, judged anew | only while `reserved` | the result of its new state |
| Persistence of `accepted`, `indeterminate`, `addressTaken` or `integrityFailure` fails | prior row | no after `starting` | `500/internalFailure` |
| Retry or restart observes `accepted` | `accepted` | no | `200` |
| Retry or restart observes `indeterminate` | `indeterminate`, unless later matching description promotes it | no | `PUT` `202`, `GET` `200`, or `200` after promotion |
| Retry or restart observes `integrityFailure` | `integrityFailure`, `addressTaken` if the engine holds another start there, or `accepted` if it holds the requested one | no | `refused` with `422` for `PUT` and `200` for `GET`, `409/conflict` or `200`; `500/internalFailure` for a corrupt row |
| Retry observes `addressTaken` | `addressTaken`, or `accepted` if the engine retained the intent of the request | no | `PUT` `409/conflict` or `200`; `GET` `404` |

An operation deadline never proves that the underlying RPC was cancelled before transmission. Once `starting` commits, all start exceptions therefore enter describe-only reconciliation. A non-not-found describe failure never causes an `indeterminate` transition merely because evidence is unavailable.

## Private host-intent comparison

The start call writes one private Memo record containing an explicit protocol version and a SHA-256 marker over the canonical JSON of the logical dispatch intent:

- the protocol version, Workflow type, deterministic Workflow address, and task queue;
- the complete definition identity (Process ID, version, source SHA-256, semantic profile, and source overlay) and the SHA-256 digest of the compiled program;
- the complete start stimulus: its kind, private command ID, semantic Process-instance ID, Start Event ID, all three operation-addressed channel identifiers, and its empty variables.

The marker does not cover the `REJECT_DUPLICATE` reuse policy, the `FAIL` running-conflict policy, the absent Workflow retry policy, the host configuration, or the deployment the start runs under; the constructor alone fixes the policies, and the host checks the deployment before it sends. The Product 1 constructor snapshots the stimulus and program once, derives the marker from them, and supplies those same snapshots as members of the one Workflow argument, beside the host configuration and the population scope. The handle-free client describes and projects only Workflow type, task queue, Memo protocol and digest, and retained status to Product 1. Product 2 receives a closed matching-marker (committed), pending, notCommitted, missing, divergent, or unavailable result rather than an SDK description or private identity.

The marker identifies the caller-declared intent but is not independent proof of the transmitted arguments or policies because Memo is caller-supplied metadata. Recovery acceptance relies on both the matching-marker observation and the guarded production-constructor invariant. It does not claim byte equality of Temporal DataConverter payloads or a canonical encoding of the complete `SemanticProcessProgram`. A compiler or constructor change that can alter program output or start options for the same admitted source must change the private protocol before deployment; an old ambiguous row with another protocol is or becomes `indeterminate` and remains so, and an accepted one remains accepted. Full cross-release program equivalence and retained results beyond Temporal retention are excluded.

## Temporal hosting and refinement preflight

The durable ingress is the existing Process Workflow start with the existing `TriggerMessageStart` stimulus. The start is an Update-with-Start: the `settle` Update it carries answers once the start committed, its waits are registered and the population answered its Signals. There is no Signal to the Workflow, Schedule, Child Workflow, Workflow Timer, broker, or router Workflow in this path; the Workflow registers its waits with the population through its ordinary Activities. The start runs under the deployment its definition version registered with the population, which the engine reads from the population ingress Workflow by Query before it starts the Process Workflow, and the `settle` Update is answered by a Worker too, so a publication needs a polling Worker to be accepted. The client starts the Process Workflow itself, without a Workflow in between.

The preserved relation is unchanged from the Message Start Event specification: direct core execution and the hosted Workflow receive the same exact program and stimulus and reach the same public semantic state. Product 2 publication state, Memo, host address, retries, and the `indeterminate` outcome are outside BPMN state. `accepted` establishes the committed start, not any later progress.

Delivery order is defined only by each publication row's compare-and-set transitions. There is no FIFO or global order across distinct publication IDs. Concurrent identical requests converge on one row and at most one start call; conflicting reuse is rejected. Distinct publication IDs are independent and intentionally may create distinct Process instances. Temporal retry and Workflow identity remain host facts, and replay continues to use the unchanged Workflow implementation.

The smallest executable refinement witness runs the Worker from the first deploy, since registering a version and resolving a start's deployment reach the population ingress Workflow, which only a Worker answers. It accepts one exact publication, restarts the Product 2 server against the same SQLite store after injecting response loss, reconciles the retained Workflow through private description of its committed start, and reaches the version-1 first User Task and terminal state. The witness fetches and replays history only inside the testkit evidence boundary and recursively proves that no public response contains a private host identifier.

## Stable rules and evidence

| Rule | Stable claim | Required executable evidence |
|---|---|---|
| `MINGRESS-CAPABILITY-01` | Accepted compilation publishes the exact Message Start Event and complete operation-addressed channel; other current profiles publish none. | Product 1 capability tests, strict platform decoder/type tests, exact schema-reset and round-trip tests. |
| `MINGRESS-TARGET-01` | One publication selects exactly one deployed definition version and one exact capability; later deployment and partial channel matches cannot retarget it. | Two-version fixture, latest-version mutation, Message-ID-only and changed-Interface-Operation mutations. |
| `MINGRESS-RESERVE-01` | The complete intent and one semantic identity commit before host dispatch, with no database transaction across the call. | SQLite reopen, uniqueness, immutable snapshot, compare-and-set, and crash-boundary tests. |
| `MINGRESS-DELIVERY-01` | Only `reserved -> starting` dispatches, and one publication causes at most one Workflow start. | Controlled host call counts, concurrent request test, direct-start substitution, and live Workflow inventory. |
| `MINGRESS-RETRY-01` | Identical retry converges on the same accepted resource and Process instance while conflicting identity reuse changes nothing. | Response-loss restart witness, repeated PUT/GET, fresh-instance-on-retry mutation, and conflict matrix. |
| `MINGRESS-INDETERMINATE-01` | A possibly transmitted call with an available not-found description becomes a durable non-success tombstone and is never redispatched; unavailable describe leaves the prior no-redispatch state. | Controlled retention-loss, describe-unavailable, repeated recovery, restart, missing-Memo, divergent-Memo, and persistence-failure tests. |
| `MINGRESS-PUBLIC-01` | Public values are strict, deeply immutable, exact-version bound, and contain no Temporal identity or Memo. | Decoder/type mutation suite, recursive private-field scan, HTTP client identity-drift tests. |
| `MINGRESS-FANOUT-01` | One publication has one target and at most one accepted instance; no catalog fanout exists. | Multi-version catalog test and a mutation that starts an additional matching version. |
| `MINGRESS-REFINE-01` | The production constructor uses the unchanged Message Start program/stimulus and exact host policies, and an accepted publication reaches the exact core terminal state under the existing Workflow. | Complete recording-client request oracle; correct-Memo/wrong-stimulus, wrong-program, wrong-retry, wrong-reuse, and wrong-conflict-policy mutations; response-loss live witness, exact first wait, completion, history, replay, and no-Signal discriminator. |

The existing Message Start semantic, Lean, differential, and direct Temporal evidence remain regression floors. They are not counted as evidence that Product 2 routing, persistence, retry, or public receipts are correct.

## Required, optional, and excluded functionality

Required:

- exact complete Message Start capability publication on every deployed definition;
- one global caller-owned publication identity and one exact target;
- strict public request, item, route, decoder, HTTP client, and UI;
- durable reservation, immutable retry comparison, at-most-once dispatch edge, accepted receipt, and indeterminate tombstone;
- pre-reservation exact recompilation plus semantic and host admission;
- direct Workflow start under the registered deployment, private versioned intent-marker Memo, separately guarded start construction, describe-only ambiguous recovery, and replay;
- server restart recovery, controlled retention-loss evidence, two-version discrimination, private-ID exclusion, and separate live/browser showcase gates.

Optional after this increment:

- richer operator explanation for an indeterminate item without exposing private host evidence;
- an administrative retention policy for terminal platform tombstones, only if it cannot permit publication-ID reuse.

Excluded:

- Message payloads, variables, correlation keys, topic names, broker protocols, tenant routing, authorization, or credentials;
- subscription discovery, activation policy, catalog-wide routing, multiple targets, partial-success receipts, or fanout;
- running-instance Message delivery, Intermediate Catch Message, Receive Task, Signal-With-Start, Update-With-Start, router Workflows, Child Workflows, Activities, or Schedules;
- cancellation, deletion, replacement, list/search, recurrence, deadlines, TTL reuse, or manual retry reset;
- exact SDK payload-byte equality, canonical full-program serialization, independent argument proof from Memo, transparent recovery beyond retained evidence, or a claim of globally exactly-once delivery;
- new BPMN source admission, semantic profile, checked graph, IL operation, core transition, public semantic observation, Workflow implementation, Lean proof, CIB relationship, or A12 behavior;
- instance search, which remains the final M2 platform increment.

## Acceptance and reopen conditions

The maintained acceptance boundary is the complete repository gate, the M2 live and browser showcase gates, the stable rule matrix above, and the exact implemented and absent status in the [`implementation-status-owner:BPM-PLATFORM`](BPM-PLATFORM-IMPLEMENTATION-MAP.md). The closure evidence must retain an exact production-derived version-2 fanout mutation and a field-specific browser oracle for the distinct Process-instance identity.

Private description reads the retained start's committed verdict through the chain's `hostView` Query, so it needs a Worker; without one it answers `unavailable` and recovery retries, never confirming a start ([root decision](kernel/ARCHITECTURE-SPEC.md#owner-decisions-on-the-path), 2026-11-14). Reopen this specification if Product 1 cannot preserve the complete channel without exposing the program, if a no-redispatch tombstone cannot be persisted before recovery, or if the product requires unbounded retry-transparent accepted receipts. That stronger requirement needs an explicitly approved retained Schedule or router/Child-Workflow coordinator and is not a local retry change.

## Common-mode risks and nearest unsupported claim

Product 1 compilation and Product 2 deployment both depend on the same compiler, so exact source/profile/capability mutation tests must independently perturb the stored snapshot and the recompiled result. The Memo marker and Workflow arguments also share one production constructor; correct-marker mutations with wrong arguments and policies therefore test the complete captured SDK request and the resulting live semantic discriminator rather than treating Memo as an independent oracle. The capability encoder and decoder share one representation, so the separate SQLite epoch fixtures prove legacy-row rejection before decoding. The public server, web client, and browser share the public decoder; raw HTTP fixtures and recursive private-field scans remain separate oracles. The live start and semantic terminal-state checks share the production Workflow, so direct core comparison and history replay remain separate evidence.

The nearest unsupported claim is that a matching retained Memo independently establishes the exact transmitted Workflow arguments and policies. It does not; recovery acceptance also relies on the guarded production-constructor invariant. Beyond that boundary, the next unsupported claim is that every ambiguous accepted start can eventually be reported as accepted. Temporal retention or operator deletion can erase the only host evidence before Product 2 persists acceptance, so this increment reports `indeterminate` rather than claiming globally exactly-once delivery or eventual success classification.

## Owner decisions

1. Use one global publication ID whose closed request names the exact deployed version and complete capability. This makes changed-target reuse a direct conflict and avoids a mutable routing context.
2. Exclude fanout. There is no current authority for a multi-version target set, and Message identity alone is insufficient because Interface Operation is semantically material.
3. Use the existing direct Workflow start rather than Signal, Schedule, Activity, router Workflow, or Child Workflow. This is the smallest host path that preserves the existing semantic account.
4. Commit `starting` before the call and never redispatch afterward. A missing retained execution becomes durable `indeterminate`, not success and not permission to try again.
5. Expose semantic Process-instance identity only after accepted host creation. Reservation and ambiguity are platform facts, not public Process instances.
6. Store a versioned private intent marker in Memo, guard the complete production start request separately, and do not claim that Memo proves arguments, canonical full-program content, or SDK payload bytes.
7. Replace the pre-release capability schema atomically with exact `{ messageStarts, timerStarts }` and one SQLite database epoch checked before table access; do not infer compatibility defaults.
8. Keep Message Start semantics, Workflow behavior, and the complete channel unchanged. This increment owns only Product 2 selection, delivery lifecycle, receipt, API, UI, and evidence.

## Independent cold-review receipt

| Stage | Review target | Isolation | Verdict | Correction audit |
|---|---|---|---|---|
| Proposal | `4223ded` | `fork-turns-none` | `approve-with-required-edits` | `ce180a9` |
| Semantic checkpoint | `8f3c7c1` | `fork-turns-none` | `approve` | `not-required` |
| Closure | `f13b01f` | `checkpoint-reviewer-warm` | `approve-with-required-edits` | `875b1e5` |
