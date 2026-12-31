# Architecture

## Status

**Owner-approved current implementation architecture.** This document owns the concrete repository layout, modular-monolith shape, package dependency direction, composition roots, and architecture decision register for products 1 and 2. It does not own product scope, BPMN meaning, implementation status, or work order.

## Responsibility split

[PROJECT-DESIGN.md](PROJECT-DESIGN.md) owns why the products, semantic authorities, and one-way product boundary exist. [The BPM platform proposal](BPM-PLATFORM-PROPOSAL.md) owns what the first platform product must provide. This document owns how source packages realize those decisions. The [kernel status map](kernel/KERNEL-STATUS-MAP.md) and the [BPM platform implementation map](BPM-PLATFORM-IMPLEMENTATION-MAP.md) record which parts exist, and [PLAN.md](PLAN.md) records what comes next.

Local directory `README.md` files state only the ownership and dependency rules of their subtree. They link here instead of copying the complete layout or decision register.

## Architectural style

Product 2 begins as a modular monolith. Its services are logical modules with explicit package boundaries, composed into a small number of deployable applications. They are not independently deployed microservices merely because their source is separated.

The modular monolith keeps atomic engine-to-platform contract changes possible, permits a small self-hosted deployment, and leaves domain modules independently testable and extractable if measured scaling or deployment isolation later requires it. Network boundaries are introduced only for public HTTP clients, Temporal-hosted work, or independently deployed Workers whose lifecycle already differs.

## Repository map

```text
Kernel/                           product 1 Lean kernel
packages/                         product 1 TypeScript engine packages (see Engine packages)
  contract-types/                neutral type-only contract utilities shared by products 1 and 2
examples/                         an example Worker with effect handlers, and neutral runnable configurations
profiles/ scenarios/ contracts/   product 1 semantic artifacts
runners/                          product 1 adapters to external executable oracles

platform/                         product 2 modular monolith
  apps/                           deployable composition roots
    server/                       local or horizontally replicated public API
    postgresql-migrate/           explicit shared-schema migration command
    recovery-worker/              horizontally replicated Product 2 repair and projection loops
    web/                          static HTTP-only browser client
  contracts/                      public transport and event contracts
  foundation/                     reusable product-2 infrastructure mechanisms
  modules/                        business-capability modules
  ui-kit/                         shared accessible visual components
  workers/                        independently deployed production Workers

showcase/                         product 2 executable milestone acceptance gates
```

`runners/` is reserved for evidence adapters to independent executable oracles. Production Workers belong under `platform/workers/`, never beside the CIB Seven oracle runner. Expression evaluation runs inside the kernel step and needs no Worker ([owner decision, 2026-11-08](kernel/ARCHITECTURE-SPEC.md#runtime-state-and-step)).

## Engine packages

The [kernel architecture specification](kernel/ARCHITECTURE-SPEC.md) owns Product 1's design: the kernel IL, runtime state and step, the module and build shape, the host interface and the guardrails. Its realization in this repository:

```text
Kernel/                     Lean kernel: IL, state, hooks, features, admission, step, publication, population, runner
packages/
  kernel/                   TypeScript kernel, one file per Lean executable module
  bpmn-source/              exact source preservation, parsing and the kernel reader
  temporal-host/            the generic Temporal host: Workflow, Worker, client, in-memory host and test support
  effect-handlers/          what a handler's author imports: two entries of the host, private
  engine-api/               Product 1's narrow entry point for Product 2
  differential/             Lean, TypeScript and CIB evidence comparison
  contract-types/           neutral type-only contract utilities shared by products 1 and 2
```

The Temporal host sees the kernel only through its host interface, and one generic scheduler drives every input kind from the kernel's host view ([Temporal hosting](kernel/ARCHITECTURE-SPEC.md#temporal-hosting-and-refinement-preflight)). Temporal remains explicit Product 1 infrastructure: the host package owns the `@temporalio/*` dependencies, and there is no generic portability interface. Whoever writes a handler for an effect imports [`@bpmn-lean/effect-handlers`](../packages/effect-handlers/README.md) and nothing else of the engine (ARC-017). Publication is derived from the kernel's committed steps; no layer reconstructs it from Event History.

Product 2 reaches the engine only through `platform/foundation/engine-gateway`, which depends on `@bpmn-lean/engine-api` alone. No kernel program, kernel state or Temporal identity crosses that entry point; Product 2 holds opaque locators and intents. No other Product 2 package reaches the host package, Workflow code, Worker hosting, ephemeral servers, replay harnesses or `@temporalio/testing`.

For committed execution, the gateway passes the strict closed page to `operate`, which validates every page against the transactionally retained public head before atomically applying its contiguous suffix. The projection accepts byte-identical overlap, rejects changed overlap and a page that leaves out revisions, unless the engine told that it can no longer reach them ([gaps](kernel/semantics/PUBLICATION-AND-OBSERVATION-SEMANTICS-SPEC.md#steps-that-can-no-longer-be-reached)), and rebuilds only from authoritative revision zero. HTTP and the browser read that projection for one instance's History, current Diagram positions and canonical export. No Product 2 owner reconstructs a record from Event History, state differences, audit or a private host address.

## Product 2 dependency direction

```text
platform/apps/server
        |
        v
platform/modules/* ------> platform/foundation/*
        |                           |
        v                           v
platform/contracts       narrowed engine entry points

platform/apps/recovery-worker ---> platform/modules/* + platform/foundation/* + platform/contracts
platform/apps/postgresql-migrate -> domain migration catalogs + postgresql-runtime
platform/apps/web -- HTTP only --> platform/apps/server
platform/workers/* ------ versioned contracts --> hosted effects
```

The rules are:

1. `apps/server`, `apps/recovery-worker`, and `apps/postgresql-migrate` compose modules and adapters but own no business rule.
2. `apps/web` is a public-API client. It does not import a module, foundation package, or server implementation.
3. A business module may depend on public platform contracts and narrowly scoped foundation packages.
4. A foundation package may not depend on a business module or application composition root.
5. Only the engine gateway may consume the engine's semantic contract, and it does so through narrowed public engine entry points.
6. A missing semantic fact stops at the engine gateway. No platform package derives it from Temporal Event History, state differences, or platform persistence.
7. Production Workers consume versioned request and result contracts. They do not import or enter the kernel, mutate semantic state, or decide BPMN behavior.
8. Product 1 never imports `platform/` or `showcase/`.

## Worker deployment ownership

The [Worker deployment specification](TEMPORAL-WORKER-DEPLOYMENT-REPAIR-SPEC.md) records the native Worker-versioning contract the deleted adapter realized. The generic Temporal host does not implement native deployment versioning; adopting it again is hosting work under the held delivery rows ([owner decisions](kernel/ARCHITECTURE-SPEC.md#owner-decisions-on-the-path)).

## Applications

| Path | Ownership |
|---|---|
| `platform/apps/server/` | Node composition root for the public HTTP API in one explicit local or shared storage mode, module wiring, configuration, readiness, and optional static asset serving |
| `platform/apps/postgresql-migrate/` | Administrative composition root that applies the exact checksum-bound domain migration catalog with a dedicated credential; API and worker processes never migrate |
| `platform/apps/recovery-worker/` | Shared-mode composition root for the nineteen bounded leased lifecycle, audit, projection-recovery, and clean-up families; it exposes no HTTP surface |
| `platform/apps/web/` | React SPA and API client; feature folders may mirror modules but communicate only through HTTP |

Local mode remains deliberately small: one server process uses filesystem artifacts and SQLite, owns local startup recovery, and makes no horizontal claim. Shared mode runs two or more stateless API replicas and independently scalable Product 2 recovery-worker processes over one PostgreSQL 18 database at exactly the current schema epoch. The migration command runs separately before either runtime starts. Shared API readiness checks PostgreSQL version, schema epoch, and engine connectivity without scanning domain populations; recovery-worker readiness adds one disposable lease. HTTP requests never perform fleet-wide Product 1 Query fan-out, and successful projection-backed reads expose their database-clock freshness bound. The web application remains a static bundle that an API replica may serve or an adopter may host separately. Temporal Workers retain their own deployment lifecycle and are not hidden inside a UI framework or server-side meta-framework.

The root `compose.yaml` is the evaluation distribution of this architecture, not another application owner. It runs the official pinned PostgreSQL and Temporal development images beside four project-built runtime targets: migration, Product 1 BPMN Worker, Product 2 API/web, and Product 2 recovery Worker. Compose gates the API on completed migrations and Product 1 Worker readiness, which is a polling Worker on a registered Namespace; the Worker is the generic [Temporal host](kernel/ARCHITECTURE-SPEC.md) Worker with the effect handlers its environment declares, and a one-time `initialize-fresh-namespace` command registers the Namespace and creates the engine's [population](kernel/ARCHITECTURE-SPEC.md#population-ingress) with the deployment's own bound on an effect, without which every call of the API that needs the engine fails. It exposes only the web/API origin, and retains PostgreSQL and Temporal state in named volumes. The recovery Worker refreshes projections before the API's maximum accepted read age, so a healthy background loop has headroom to replace a generation before public reads fail closed. Runtime stages copy pnpm-injected production package closures rather than the repository tree, run as the Node image's unprivileged user, and exclude Lean, Java, CIB Seven, research sources, showcases, and test harnesses. The migration role alone may create schema objects; runtime processes receive only the narrower data credential. A manual or release-tagged Linux workflow may publish those exact four targets as source-labelled `linux/amd64` and `linux/arm64` OCI indexes and generate a digest-pinned evaluation bundle whose Compose override removes every build declaration; the publisher anonymously pulls and smoke-tests that bundle before exposing it. The workflow also restarts the source stack and the published bundle without building or pulling, and requires the same Process instance's claimed User Task to survive and complete (`scripts/evaluation-distribution-restart.ts`). This topology and its published bundle are evaluation conveniences and make neither a production Temporal deployment nor a capacity claim.

The local [RC evaluation host](BPM-PLATFORM-BROWSER-WALKTHROUGH.md#rc-process-showcase-catalog) is a showcase composition, not production platform behavior. Its default `demo:rc` launch prepares interactive examples and leaves human tasks to Work; `demo:rc:automated` explicitly constructs scripted participants for technical tests. Each launch owns a fresh Temporal server/Namespace, task queue and temporary platform store. Automation is selected at process startup, never by a browser toggle, and is advertised through a static runtime marker. The platform, model bytes, semantic profiles and engine commands remain shared; test scripts retain their existing interaction plans.

### The connection to Temporal

Every process that reaches Temporal can do so by TLS: the engine Worker and its two commands, a process of handlers, the platform server and the recovery Worker. One module reads the settings and checks their files ([`temporal-server.ts`](../packages/temporal-host/src/temporal-server.ts)), and one module each opens a client's and a Worker's connection. The names begin with `BPMN_TEMPORAL_` for the Workers and with `PLATFORM_TEMPORAL_` for the platform:

| Setting | Meaning |
|---|---|
| `ADDRESS` | `host:port`, without `https://` also for a server with TLS |
| `TLS` | `on`, or `off` for a connection in the clear. The platform may leave it out only together with the address, which is then `127.0.0.1:7233`; whoever names an address says one of the two |
| `TLS_CA_FILE` | the CAs that may have signed the server's certificate. Without it, those that Node trusts, `NODE_EXTRA_CA_CERTS` included, for clients and Workers alike |
| `TLS_SERVER_NAME` | the name in the server's certificate, if it is not the address's. An IPv6 address always needs it |
| `TLS_CERT_FILE`, `TLS_KEY_FILE` | the client certificate and its private key, both or neither. The key has no passphrase and is an RSA key of up to 4096 bits, an Ed25519 key or an ECDSA key on P-256 or P-384 |
| `API_KEY_FILE` | the API key, one line. It needs `TLS=on` |

All but `ADDRESS` and `TLS` are optional and need `TLS=on`; the files are in PEM form, except the API key's. A setting names a file and never holds a secret. One that cannot work, a client certificate that has expired included, ends the process at its start with a sentence that names it, but shows neither its value nor a path.

**Where the server refuses, the engine Worker says why,** and so does its command `create-population` with the same settings: another CA, another name, an unknown key. A client certificate that is missing, not accepted or not valid yet may show only as a broken connection, and so may an RSA key that is too long. What it prints may quote the address and the server's name, never a key or a path. The platform server in shared mode and the recovery Worker learn no more than that the connection failed, and name the settings to look at. A platform server with local storage does not connect at its start, so there a wrong CA shows only at the first request that needs the engine.

**With the evaluation distribution,** a file `compose.override.yaml` beside `compose.yaml` sets the address at three services: `bpmn-worker`, `platform-api` and `platform-recovery-worker`. Only the source checkout reads it: the published bundle's command `demo` names its two Compose files itself, so it goes on with its own development server without a word. That server starts in the source checkout too, though nobody uses it then. Each has `TLS: "off"` beside it, so whoever replaces the address replaces that too, or the process goes on in the clear without a word. The files are mounted into each of the three and must be readable by the user `node`, whom the images run as. If the Namespace exists already on that server, [`create-population`](BPM-PLATFORM-BROWSER-WALKTHROUGH.md#prerequisites-and-lifecycle) makes the population, not `initialize-fresh-namespace`, which refuses it.

**The platform reads the Namespace's description.** Where the server decides by the certificate or the API key what a client may call, the platform server in local mode and the recovery Worker need the right to call `DescribeNamespace` of their Namespace beside those to read and to start instances. It tells them how long a closed Run is kept. Without it, a Run that is gone counts as gone only after it was looked for a whole day ([earlier Runs](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#publication-of-earlier-runs)), and each process says once that the right is missing: a `RetentionUnreadableError` in its log.

**A server bounds the Workers of a Namespace.** A Temporal server takes 1,200 waiting requests for Workflow Tasks and as many for Activities, for each Namespace at each of its frontends, unless its setting `frontend.namespaceCount` says otherwise, and refuses the rest (server 1.31.2, `concurrent_request_limit.go`). Each engine Worker keeps 16 for Workflow Tasks ([`workflowPolls`](../packages/temporal-host/src/worker.ts)) and 13 for Activities: five for the engine's own, six for those that wait for the population ingress and two for Scripts. Every handler a process serves adds two for Activities, in an engine Worker as in a process of handlers. One frontend is therefore enough for 75 engine Workers without a handler, if no other process serves one. For Activities, count 13 for each engine Worker and two for each handler in each process: 70 engine Workers that serve two handlers each reach the bound, and so do 63 with the three of the evaluation distribution. Whoever runs more adds frontends or raises the setting. A hosted Temporal has limits of its own. The platform keeps no such requests; its Queries and Updates have limits of their own.

**A population whose ingress does not answer can hold all of a Worker's places.** The reads of the Timer starts that are due (`readTimerDate`, `readTimerStart`) wait for it up to ten seconds each, again and again, in the engine's 100 places for Activities. With some hundred of them all places can be taken for as long as the ingress is silent. What they hold up needs the ingress as well, and it goes on about ten seconds after its answer.

**A certificate or an API key is replaced by a restart.** The files are read once, at the start. Put the new file in place, then restart the processes one after the other. Nobody is without service meanwhile if the server accepts the old and the new one side by side for that time and more than one process of each kind runs. The evaluation distribution runs one of each and a server with local storage is always alone, so there a replacement is an interruption. A Worker that is stopped first ends the calls it has.

If the old one expires before the restart, only the restart cures it. An expired certificate stops a process from connecting anew. An API key goes with every call, so every call fails from then on, also over the open connection: Workers end by themselves after about a minute and read the new file when they are started again, while the platform server goes on and fails every request that needs the engine.

The [hosted test](../packages/temporal-host/test/secured-connection.temporal-test.ts) runs an engine Worker, its commands, a process of handlers and the client against a development server behind a TLS door of its own. No run has yet used a server that itself has TLS and an authorizer, nor Temporal Cloud, and none has seen a certificate or a key expire under a running process.

### The memory of an engine Worker

An engine Worker runs the Scripts of the models in up to four processes beside its own ([the processes of Scripts](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#the-processes-of-scripts)). Plan 150 MB for each, so 600 MB beside the Worker's own memory: one took about 60 MB with a small Script and 131 MB with one that nearly filled its 64 MB heap (macOS, 2026-12-31; not measured on Linux). A Worker starts one process before it serves anything, whether or not a model has a Script, and one without a Script for a minute has none left.

**An engine Worker must be allowed to start processes.** Where a container or its policy forbids it, or its limits of processes or memory are too low, the Worker tries for 10 seconds and does not start. The evaluation distribution's `bpmn-worker` then ends with a line like `Evaluation BPMN Worker failed: no process for Scripts can be started here: EAGAIN`, whose end is the system's code or says how the process ended. There is no switch for a Worker without Scripts. If it happens later, the Worker goes on with all else, its `/readyz` answers 503 until a process starts again, and the Incidents page shows the Scripts that wait.

**Typed arrays are outside the limit.** A Script that fills `Uint8Array`s can take all the memory a container has. Linux then ends the process of a Script before the Worker, and the step fails after the third time. So set the container a limit of memory that leaves room for the four, and look at its models if the Worker's log says that the process of a Script was ended from outside.

**A Script has 8 seconds to end when its Worker stops.** That fits the 10 seconds Docker gives a container without `stop_grace_period`, as the evaluation distribution's `bpmn-worker` is. A shorter time loses nothing, but the Script is repeated only after a minute.

## Public contracts

`platform/contracts/` owns the transport-visible request, response, error, pagination, cursor, and event shapes of the public platform API. It contains no service implementation and no BPMN interpretation. Its deeply immutable shapes use the type-only `@bpmn-lean/contract-types` package, the sole neutral package shared by products 1 and 2. A later OpenAPI description, typed SDK, or event-subscription contract belongs here or is generated from this owner.

## Foundation packages

Foundation packages provide reusable infrastructure mechanisms and must not become a generic utility layer.

| Package | Ownership |
|---|---|
| `engine-gateway` | The four permitted engine-consumption kinds: compile, start, observe committed state, and submit a command |
| `artifact-store` | Exact artifact byte storage and retrieval through content identity; no compilation or version policy |
| `postgresql-runtime` | Product 2-only bounded pools, `READ COMMITTED` transaction and dedicated-session mechanics, database-clock access, the exact decoding of text stored as bytes, and checksum-bound forward migration execution; no business schema or repository meaning |
| `recovery-runtime` | Product 2-only database-clock leases, token-fenced intermediate and final database applies, bounded polling mechanics, and the one candidate pager every recovery family uses, which gives each member of a population its turn, and the shares of the claims that a family may give to items it never read and to items somebody asks for; no candidate identity, business recovery decision, gateway, or application lifecycle |
| `projection-runtime` | Generic cursoring, ordering, deduplication, reconciliation, and rebuild mechanics; no domain projection |
| `failure-log` | The operator log's line about a failure for the server and the recovery worker: the one list of what it may tell of an error, and the limit on repeated ones; no decision about the failure |
| `identity-policy` | Pluggable identity and platform authorization mechanisms |
| `audit` | Platform-owned actor, policy, and wall-clock audit facts, kept distinct from BPMN semantic history |
| `bpmn-definition-projection` | Product 2-only definition projection with one private parser graph: generated DI with killable layout, exact coverage validation, and closed provenance, plus an exact-source-bound closed Human Task catalog |

Create a foundation package only when its first real module needs it. A second consumer is normally required before extracting a general mechanism, except for the engine gateway and public trust boundaries whose separation is itself required.

## Business modules

Modules follow durable product capabilities rather than horizontal technical layers.

| Module | Ownership |
|---|---|
| `definitions` | Admission orchestration, definition metadata, version ordinals, deployment state, and assurance reports |
| `work` | Task discovery, claims, forms, authorization, human-work context, and later case work |
| `operate` | Instance operations, diagnosis, interventions, host diagnostics, and support evidence |
| `connect` | Worker, connector, evaluator, decision, secret-binding, and native Temporal interoperability governance |
| `lifecycle` | Package promotion, compatibility analysis, migration, repair, and bulk-job coordination |
| `intelligence` | Semantic-event export, operational analytics, version comparison, and mining integrations |
| `agents` | Agent registry, policy, evaluation, budgets, traces, and human approval |
| `administration` | Tenancy, identity integration, retention, backup, restore, hosting, and fleet administration |

No module makes a backup. An operator does it with the tools of the databases, by the [backup and restore guide](BACKUP-AND-RESTORE-GUIDE.md).

`definitions` is instantiated for M1, `operate` for M2's confirmed-start Process-instance index and search service, M4's current incidents, durable operator actions, and action outbox, plus M5 E1's committed-execution projection, reconciliation, and publication routes, and `work` for M3's current-task aggregation, claims, typed completion, and audit delivery. The remaining names reserve ownership seams in this document; their directories and packages are created only when an accepted milestone or follow-on proposal needs them.

Each module owns its application service, domain-specific persistence ports, HTTP route contribution, and projections. `projection-runtime` supplies mechanics but never becomes the owner of every read model. This prevents `api/`, `projection/`, or `ui/` from becoming repository-wide catch-all packages as the product grows.

`definitions` registers every stored version with the engine's population, which every start of the version and every publication to it needs; the engine answers an unregistered version `definition-not-deployed`. The engine orders a process's deployments by registration, not by the version the identity names: a later registration supersedes the earlier ones and numbers the key's next version. So a process's versions register in version order. Before a version gets its number, a deploy asks the engine which versions it has, so that no number names two files ([contract](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#versions-lost-with-the-database)); an engine that does not answer stores nothing (`EngineVersionsUntold`, or the line of its own reason). A deploy then registers every earlier pending version of its process, local startup recovery asks for every pending version before it reconciles any start, Schedule or publication, and in shared mode the recovery worker's `definitions.engine-registration` family registers each process's pending versions in version order and records the answers in its lease-fenced transaction. A version is pending from its allocation until the engine answers it: listed like a registered one, while each start of it, Schedule of it and publication to it is the engine's `definition-not-deployed`. A start, Message Start publication or Schedule refused so is not stored, so the same request succeeds once the version is registered. A direct start or publication that is already stored but still `reserved`, since the platform stopped before it was sent, waits instead when only the deployment keeps it back: the version is not registered, the engine deployment does not serve what the version needs, or its byte limit or parser deadline keeps it from reading the source. Nothing was sent for such a row, so the next recovery asks again. No present setting ends two of these waits: a version the engine refused to register for good stays unregistered, and a program that asks its host inside a transaction (`host.requestLoop`) waits for engine support, since no deployment of this engine serves it. The local server asks once, at its start, and not again while it runs, also for a row that is kept back only for the moment; it writes one operator log line for each such row at every start (`directStartRecovery`, `messageStartPublicationRecovery`). The recovery worker waits longer after each attempt, up to 5 minutes, and writes no line. An engine or profile update can compile a stored version to another program than the registered one. A version whose registration was answered only after such an update is recorded as registered, since the engine's record names that very version. A new start, Message Start publication, occurrence listing or Schedule of the version is then refused as `host.deployment.programChanged` and not stored, for as long as the engine compiles the version to another program than the registered one. The remedy is to deploy the document again, which allocates a new version; an engine that compiles the old version to its registered program again also takes it. A transport failure after the version was stored, or a population with no room for the registration at that moment, keeps that version and every later version of its process pending until the next deploy of the process or recovery. Local startup recovery reads the identities of all pending versions first and then registers the processes side by side, four at a time, so that a version waits only behind the earlier ones of its own process. It asks again in both cases, over 7.75 s of waits for each process, and then leaves the version pending. The server waits at most 10 s for all of this; an answer that comes later is still recorded. So the recovery of starts, Schedules and publications can already run while registrations are pending, and a row whose version is not registered yet waits as described above. The operator log gets one line for all versions still unanswered when that wait ends (`definitionRegistrationRecovery`, `EngineRegistrationUnanswered`), and never a second line for one of them. A version whose row or retained source cannot be read holds up its own process only: no later version of that process registers past it, and the local server writes one operator log line for it (`definitionRegistrationRecovery`). While a pending version does not even tell its process, no recovery registers any version, since it could belong to each process and the engine orders versions by registration; a deploy still registers its own process. A registration the engine leaves undecided keeps the same versions pending, but no wait ends it: the engine refused what this one sending named, or what other Processes had registered by then, while an earlier sending of the version, whose answer was lost, may be registering or still arrive. The deploy then fails as an internal error with an operator log line (`EngineRegistrationUndecided`); the version is listed all the same, no start of it, Schedule of it or publication to it succeeds until the engine holds its registration, and nothing in the user interface marks it as pending. The local server starts, writes the same line for each Process (`definitionRegistrationRecovery`) and asks again at its next start; the recovery worker asks again at every retry and writes no line. Where another version of the project made the population, the line is `EnginePopulationOtherVersion` instead: asking again never helps then, and the remedy is a [fresh population and fresh storage](BPM-PLATFORM-BROWSER-WALKTHROUGH.md#prerequisites-and-lifecycle). The same line stands for a version whose model the engine did not finish checking within its limits (`host.admission.noVerdict`). It was checked when it was stored, so this takes an interrupted registration and a model near the limit, which one check finishes and the next does not. If no later check finishes, the version stays pending and holds up every later version of its Process, and each further deploy of the Process fails and stores one more pending version; the only way out for the person is another Process identifier. Once the reason is gone, the next deploy of the Process or recovery registers the version. The operator log has a line of its own for a population that nobody created or whose ingress ended (`EnginePopulationGone`) and for one that [stands](kernel/ARCHITECTURE-SPEC.md#population-ingress) (`EnginePopulationStands`), from whichever call of the engine met it. An engine or profile update can also refuse to compile a stored version, or compile it past the host's program bound. The engine then answers the registration the version has under its stored identity, if there is one. Without one, recovery decides nothing and keeps the version pending, since the engine before the update may have sent it and that sending may still arrive; the next deploy of the process records it as refused, so that later versions register. That order is not certain across such an update: the absence of an answer proves nothing, and an earlier sending of the refused version that was only delayed can still arrive after the newer version was recorded. The engine then registers the older version last, and it supersedes the newer one there, while the platform keeps it as refused. Nothing detects this today; excluding it needs a definite answer about the earlier sending or a fence against older sendings. The engine's refusal for good (`deployment.messageStartName`, a bound the document itself passes, or stored bytes that are not those deployed) is recorded: the version stays stored and readable by its exact identity, but no listing offers it again, and it is never registered again.

## User interface

Definitions now composes one exact-version page with Start above the diagram and a retained Triggers disclosure below it. Operations owns Process metrics, its URL-selected process/version and the unchanged metric loader. The metrics selector uses the application QueryClient for definition-list and version-list reads; existing Definitions deployment/selection loaders remain unchanged. The router redirects former Definitions metrics URLs with replacement. This owner-selected presentation change preserves ARC-015, the published APIs and all metric semantics; it introduces no new routing or state library.

`platform/ui-kit/` owns reusable accessible behavior and product styling, not business workflows. Business screens remain feature code in `apps/web` and call the same public HTTP API offered to external adopters.

The shared `ModalDialog` owns backdrop, keyboard containment and dismissal; Definitions supplies the deployment form, command state and visible cancellation, while the confirmation of a cancellation composes the same modal. `InlineDisclosure` owns Show/Hide controls for supplementary content in document flow and accepts controlled expansion for grouped inventories. About owns its Family expansion set and bulk controls; no new global state owner is needed. Feature code does not implement floating disclosure forms or its own focus trap. The [disclosure guideline](BPM-PLATFORM-UI-DESIGN-SPEC.md#disclosures-and-dialogs) owns user-facing behavior.

Journey composition stays in those feature owners: showcase preparation selects the exact returned definition's Start route; the diagram's Start shortcut opens the same retained command surface; a confirmed guided result opens the public instance destination automatically, while human-work examples retain the task-inbox next step. Exact source/profile matching also owns the shared Process description link. The existing bounded Operations loader refreshes running guided examples and stops at terminal state or read failure; only published engine status supplies the result. Definitions retains its command surface through description visits with React Activity. Work separates descriptive task names from explicit Edit task buttons. The [evaluation journeys](BPM-PLATFORM-INFORMATION-ARCHITECTURE-SPEC.md#evaluation-journeys) own this interaction contract; no wizard framework, duplicate command panel or new global state owner is introduced.

The isolated RC demonstration host prepares the existing curated sources sequentially through public deployment HTTP before announcing readiness; ordinary server composition does not seed definitions. The browser derives prepared status from the published definition list and exact catalog source/profile matches, then uses typed links to the returned version. No separate prepared-model store, new platform endpoint or automatic Process start is introduced.

The UI may share public contract types or a generated public client. It may not link a server service merely because both live in the same repository.

The implemented M3, M4, and M5 E1 surfaces use React Aria Components for accessible behavior, TanStack Table for native responsive collection row models, TanStack Query for bounded HTTP state, CSS Modules for feature-local styling, and shared CSS variables from the UI kit. M5 E1 mounts execution detail only after a fresh exact publication succeeds, renders each semantic revision separately from current multi-position Diagram highlighting, and downloads only the verified canonical bytes. Boolean completion is an explicit true-or-false choice so absence and null never collapse to false. A generalized form library, themed component framework, and virtualization remain outside the selected slice.

The owner-approved routing architecture uses TanStack Router with code-based typed hash routes and one application QueryClient for existing Query-backed Work reads. Hash navigation preserves static deployment without a fallback-server route or SSR. The router owns browser location and history; Definitions and Operations retain their bounded feature API clients, loaders and request-concurrency controls. This is not a wholesale data-fetch migration. Feature components own drafts and pending or uncertain commands. The [information architecture](BPM-PLATFORM-INFORMATION-ARCHITECTURE-SPEC.md#browser-location-and-state-ownership) defines the closed URL selection boundary and navigation guards. React Activity retains visited workspace state for the browser session; it is neither a persistent draft store nor an additional general state manager. Operations Action history composes the existing self-only Work audit and Operations incident-audit clients in separate paged sections. URL filters are shared presentation state; source cursors, failures and insertion order remain independent. No new backend query, audit store or authorization rule is introduced. [The adoption record](BPM-PLATFORM-PROPOSAL.md#approval-record-for-tanstack-router) owns the exact router selection and dependency-audit boundary.

The production bundle keeps the Work inbox eager and loads Definitions, Operations, About, their workspace-only HTTP clients, and Work task detail at the existing navigation or task-selection boundary. What a task without a form needs loads when such a task is claimed or opened, and the definitions client, which Work uses for a task's diagram alone, with the first diagram. The structured form loads with a structured task detail. The bpmn-js viewer runtime and global viewer styles load only when a Diagram surface mounts; its marker and port contract remains lightweight and eager. A production-artifact guard enforces a sub-500 kB default Work static-import graph and rejects the viewer runtime in that graph without weakening the existing browser journeys, focus behavior, watermark, or license evidence.

The UI kit preserves module boundaries in its package output and declares CSS side effects. A single flattened kit bundle otherwise pulls optional React Aria form and tab controls into the eager Work graph even when their owning workspace is deferred. Preserved modules retain the same controls and styles while allowing the web bundler to honor the selected lazy boundaries; the initial-graph limit remains unchanged.

The implemented `platform/foundation/bpmn-definition-projection/` Product 2 boundary privately owns the exact selected parser graph, returns only closed DI bytes with provenance or a closed exact-source-bound Human Task catalog, and has no semantic authority. It is the sole Product 2 exception to the semantic `bpmn-moddle` boundary: raw moddle values and generated non-DI XML may not escape it. Definitions owns digest-bound SQLite persistence, source-first diagram resolution, catalog projection at deployment, and their public consumers; the browser owns diagram rendering, exact task highlighting, provenance display, derived diagrammed-BPMN download, and structured form presentation. No Product 1 semantic, Lean, engine API, or Temporal gate may import this foundation package or invoke its Playwright acceptance.

Product 1 verification, Product 2 platform, showcase compatibility, and browser quality are separately selected CI lanes. A Product 2-only diff skips the unrelated two-operating-system Product 1 matrix while a stable aggregate check remains available to branch protection; shared manifest, lockfile, workspace, documentation, and mixed changes still select Product 1 verification. The browser lane never runs from `verify.sh`, a Lean, kernel, BPMN-source, CIB or differential gate, an ordinary Product 1 change, or the platform checkpoint. It builds the web dependency graph once, then reuses that bundle for package checks and fixed public-API Chromium evidence at 1280 and 1600 pixels. The exact same functional entry point runs locally before push and in GitHub Actions. A cross-boundary change selects independent jobs that GitHub can run concurrently instead of one wrapper serially rebuilding overlapping dependency graphs. M5 E1 adds path-scoped History and Diagram behavior to this lane. One wide Process Diagram screenshot remains an optional manually invoked human-review aid in the digest-pinned Linux Playwright environment, not a blocking regression gate. The registered real-host showcase and preview acceptance packages retain independent real Temporal browser evidence. `test:release:mue-preview-alpha` builds the shared Product 2 release graph once before the exact Alpha real-host witness and deterministic functional UI-quality lane. `test:release:mue-preview-beta` also builds that graph once, then reuses the existing Alpha and definition-scoped correlated Message ingress real-host gates plus the same UI-quality lane; Beta adds no new showcase package or host harness.

The documentation screenshot project is separate from browser acceptance. It drives the running evaluation distribution only through accessible public UI landmarks, owns no web server or Docker lifecycle, and writes one exact ordered image catalog for the text-first walkthrough. A root orchestrator supplies a dynamic loopback origin and an isolated fresh-volume Compose project, then removes that project after capture. Regeneration runs only on explicit maintainer command, manual workflow dispatch, or a version tag and never becomes a blocking pixel-comparison lane.

Shared PostgreSQL correctness is a fifth independent Product 2 lane. It builds the union API, recovery-worker, and migration graph once, type-checks a source-mapped harness, then runs only nested real-database tests against isolated PostgreSQL 18 databases. Its separate workflow never adds PostgreSQL to ordinary package tests, the platform checkpoint, `verify.sh`, showcase compatibility, or browser quality.

### Frontend recommendation preflight

Consult the existing decisions before recommending a frontend library, routing approach, state owner, component system, or application structure. This applies to discussion and review as well as implementation. Read these owners in order:

1. [Platform stack research](research/BPM-PLATFORM-STACK-RESEARCH.md): owner requirements, coherent-stack rationale, alternatives, recorded decisions, and open choices.
2. [Architecture](#user-interface): implemented ownership and the [decision register](#architecture-decision-register), especially ARC-010, ARC-012, and ARC-015 and their reopen conditions.
3. [Information architecture](BPM-PLATFORM-INFORMATION-ARCHITECTURE-SPEC.md) and [UI design](BPM-PLATFORM-UI-DESIGN-SPEC.md): user-facing terminology, navigation, draft and uncertain-command continuity, component ownership, and acceptance boundaries.

Explain which existing decision the recommendation preserves or reopens and why the current requirement meets its reopen condition. Distinguish adopted choices, research candidates, deferred scope, and new recommendations; mentioning a library in research does not authorize its adoption. Prefer the established coherent stack and maintained ecosystem mechanisms. Keep these owners authoritative rather than duplicating their decisions here; the source preflight below additionally applies before material UI implementation.

## Showcases

`showcase/` contains executable acceptance gates organized as registered milestone and preview packages, beginning with `showcase/m1-definition-deployment/` and including `showcase/mue-preview-alpha/`. The workspace manifests and root release graph own the live package set. MUE Preview Beta is a release composition over existing packages rather than a package of its own. A showcase may configure and drive exact public production-package entry points, and may use private development-only test infrastructure when the milestone requires real hosting. It may not deep-import production internals, enter a production dependency graph, contain reusable production behavior, or expose a private alternative API.

## Architecture decision register

| ID | Decision | Rationale | Reopen condition |
|---|---|---|---|
| ARC-001 | Begin product 2 as a modular monolith with logical modules | Preserves atomic contract evolution and a small deployment without erasing ownership | A measured scaling, fault-isolation, or independent-release need cannot be met within the modular monolith |
| ARC-002 | Organize modules by business capability, not global technical layers | Keeps projections, routes, and persistence policy with their owning domain and avoids catch-all packages | Two implemented modules demonstrate a different shared ownership seam |
| ARC-003 | Keep `server` and `web` as composition roots | Makes deployables explicit while keeping business behavior independently testable | A second concrete deployable needs a distinct composition root |
| ARC-004 | Require the web application to use public HTTP only | Executably demonstrates that the public API is sufficient for an external client | Never for convenience; a different public transport requires its own adopted contract |
| ARC-005 | Keep generic projection mechanics in foundation and domain projections in modules | Separates delivery correctness from the meaning of task, operation, or intelligence rows | A proven projection is genuinely identical across two domain modules |
| ARC-006 | Put production Workers under `platform/workers/` and reserve `runners/` for external oracles | Preserves the product/evidence boundary and allows independent Worker deployment | A new repository-wide deployable category has a materially different lifecycle |
| ARC-007 | Instantiate directories only when active work needs them | Prevents an aspirational tree from being mistaken for implemented surface | A build or packaging tool requires an explicit generated workspace manifest |
| ARC-008 | Use Fetch-compatible module routes behind a Node HTTP adapter with no external transport library; deploy exact BPMN as a bounded raw XML body | Keeps route ownership with the domain module, preserves exact source bytes, and avoids adopting or hand-writing multipart machinery for a single-file M1 request | A required public operation needs multipart fields, resumable transfer, or another transport contract |
| ARC-009 | Confine `bpmn-js` to a viewer-only web adapter and retain its required visible bpmn.io watermark and exact license notice | Uses the mature BPMN DI renderer without granting browser parsing semantic authority or misrepresenting its license as MIT | Reopen if the renderer is replaced or the upstream license changes |
| ARC-010 | Retain React 19.3.1, React DOM 19.3.1 and development-only Vite 7.3.8 as the static HTTP-only client; the 2026-09-27 routing reopening adds typed hash navigation without a server-side meta-framework | Shareable locations and browser history fit static hosting without a fallback-server route; later component and styling choices remain owned by ARC-012 | Reopen for a demonstrated rendering or deployment requirement the static client cannot meet |
| ARC-011 | Reach Product 1 only through `@bpmn-lean/engine-api` over the one generic `@bpmn-lean/temporal-host` package (kernel rewrite, owner direction 2026-11-08) | Keeps kernel programs, kernel state and Temporal identities out of Product 2 and keeps Worker and test infrastructure out of the platform server graph | A measured deployment or build constraint needs a separately deployable host package |
| ARC-012 | Retain React Aria Components, TanStack Table and Query, CSS Modules and platform CSS variables; reopen only the routing exclusion on 2026-09-27 for TanStack Router and one shared application QueryClient | Typed URL selection and browser history replace local-only navigation while accessible behavior, feature-owned command state and API-only access remain intact; no form library, component theme framework or virtualization is added | Reopen when an accepted interaction cannot fit these ownership boundaries or independently needs a shared theme |
| ARC-013 | Confine generated diagram layout to a Product 2 presentation-foundation adapter and persist only exact-source-bound DI | Gives definitions without source DI a diagram without reserializing admitted source or granting presentation code semantic authority | A selected generator cannot preserve the closed DI-only boundary or a product requirement needs a different presentation format |
| ARC-014 | Keep headless Playwright in a path-filtered Product 2 UI-quality and showcase lane, outside `verify.sh` and all Product 1 semantic loops | Preserves fast, independent semantic work while making responsive and visual evidence mandatory for UI-facing changes and M3 release | Product boundaries or CI ownership change materially |
| ARC-015 | Preserve workspace, Work-detail, structured-form and Diagram lazy boundaries through the 2026-09-27 routing reopening | Optional clients, validation and bpmn-js dominated the original 809.89 kB entry; typed hash routing must preserve deferred loading and the existing initial-graph guard | A measured startup trace, new default workspace, or prefetch requirement shows that another boundary materially improves the complete initial route |
| ARC-016 | Keep one local single-node mode and one PostgreSQL 18 shared mode, with a separate migration command and nineteen-family recovery-worker application | Removes node-local Product 2 persistence and request-time fleet fan-out while retaining the modular monolith, domain repository ownership, and the ordinary database-free inner loop | Reopen before a second database, hybrid storage, changed freshness contract, unbounded artifact class, read-replica authority, or service extraction |
| ARC-017 | Give handler authors one package, `@bpmn-lean/effect-handlers`: a root without Temporal, Node's modules or the kernel, and `./temporal` with the factory of a process that serves handlers. It depends on `@bpmn-lean/temporal-host`, never the reverse, holds no code of its own, and stays private and unpublished | One package keeps every `@temporalio/*` dependency, and what stands behind the two entries can move without its users. The price: whoever installs the package installs the whole engine with it | Before it is published, four parts of the contract must be settled ([list](../packages/effect-handlers/README.md#what-is-still-open)): the variables a handler is given and when they are read, the number of a run, the recipe of the idempotency key, and what an answer may write. And the handler's part of the host must become installable without the engine |

## Verification

The product-boundary guard discovers current and future source files plus package manifests rather than comparing hand-maintained package lists or prefixes. It resolves exact workspace package names and subpaths to their owning repository paths before applying the same dependency matrix used for relative imports. It rejects platform source outside an approved owner; internal platform imports that violate the dependency graph, including a web-to-service import; product-1 imports into `platform/`; platform deep imports into engine internals; public engine imports outside the engine gateway; showcase deep imports into engine internals; platform Event History imports; production imports of showcase evidence; and production JUEL placement under `runners/`. Exact public engine package roots are permitted from showcase evidence only. Malformed or duplicate package identities fail closed, and each prohibited class carries a planted violation in the guard's own tests.

The engine complete gate remains runnable without building the platform tree. Platform packages receive their own focused, showcase, browser, and PostgreSQL gates. CI maintains an independent acceptance floor for every registered milestone and preview package without making the platform a dependency of the engine verifier. The explicit PostgreSQL 18 lane proves the current schema epoch, two API replicas, two disjoint recovery workers with lease-loss reclaim, bounded large-population readiness, exact cross-replica definitions and structured Work, and the domain-owned repository, recovery, audit, suffix, and freshness contracts without claiming throughput or capacity.

The evaluation distribution has a cheap database-free structural guard plus an explicit Docker smoke gate. The structural guard owns the closed service topology, migration completion dependency, runtime closure packaging, ignored build context, separate database privileges, and manual-or-tagged Ubuntu workflow. The Docker smoke builds all four runtime images, starts the health-gated stack, and probes only the public origin. It is release or manual evaluation evidence and does not enter ordinary package, Product 1, platform, or browser inner loops.
