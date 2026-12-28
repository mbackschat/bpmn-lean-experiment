# Platform server

`@bpmn-lean/platform-server` is the Node composition root for Product 2's public HTTP API. It selects one complete local or shared storage mode and wires platform modules and the engine gateway without owning BPMN meaning or module business rules.

## What you can do

Run the local API used by the web application for definition deployment and start, source and diagram retrieval, schedules, Message Start, target-free correlated Message publication, Process search and execution, human work, incidents, Work and incident audit, per-instance operator-audit export, and metrics.

## Quick start

With Temporal available at `127.0.0.1:7233`, or at the address and by the TLS that [the settings](../../../docs/ARCHITECTURE.md#the-connection-to-temporal) name, run:

```sh
./scripts/pnpm.sh run platform:serve
```

The default listener is `http://127.0.0.1:3000`, with local SQLite and filesystem state under ignored `.data/platform/`. Local mode retains its single-node startup recovery behavior.

In local mode, a complete history of a long-running instance is not guaranteed. Product 2 reads it only when somebody opens the instance, and steps that Temporal has deleted by then are missing for good. A long history may need several attempts. One request reads on in a history for 20 seconds and keeps what it read. If the history is longer, the answer is a 503 that says it is not available yet: an open execution page asks again by itself, the statistics of a definition only when somebody asks for them again.

Shared mode requires `PLATFORM_STORAGE_MODE=shared`, `PLATFORM_POSTGRESQL_RUNTIME_URL`, and `PLATFORM_PROJECTION_MAX_AGE_MS`. It uses only PostgreSQL adapters, performs one bounded readiness query for PostgreSQL 18 and [the exact schema epoch](src/shared-readiness.ts) plus one engine connection check, and performs no startup population reconciliation. The separate recovery worker owns background projection, lifecycle, and audit delivery. Successful shared projection reads carry the public freshness headers; request paths never perform fleet-wide Product 1 queries.

Every HTTP boundary answers an unexpected failure with its fixed `internalFailure` response, or with 503 where the failure made an incident or Work snapshot, an execution page or an export unavailable, and reports the cause once as a JSON line on stderr (`event`, `route`, `method`, `path` without the query string, and the `error`), which is where a container log shows why a request returned 500 or such a 503. The `error` holds only what code decides, because a message can quote a stored value: its class as `name`, as `stack` the locations its stack names in installed files and Node's modules, a `code` where the [failure log](../../foundation/failure-log/src/failure-line.ts) lists it, the `message` and `processInstanceId` of the failures the platform [diagnoses itself](../../contracts/src/diagnosed-failure.ts), and the nested `cause` and `errors`. A location is a hint where to look, not a proof: the file or module exists, but its line and column are not checked. Such a 503 without a line means that the data is not current yet or over a limit, or that the engine does not know an instance or cannot answer for it, where a `serviceFailure` line of the family `engine` says why. The stored batches and records that answer an execution page or export are judged before its age, so damage among them has a line also while the data is not current. A 503 of the flow-node metrics never has a line.

A request is answered within 30 seconds after the server took the last of it. An engine without a Worker answers no start and no command, and the request would wait for as long as that lasts. At the limit it gets 500 `internalFailure`, whose message says that it may still take effect, and one line whose cause says that the request got no answer. Nothing is taken back: the work goes on in the server and records the answer once it comes, and a repeat under the same identity finds it. A start is such a request: `PUT /api/v1/definitions/{processId}/versions/{version}/starts/{startId}` takes the `startId` that the caller chose, and the same request again answers with the same instance ([contract](../../../docs/BPM-PLATFORM-HUMAN-WORK-SPEC.md)). A deployment has no identity of the caller's, so one that is sent again after such an answer stores another version. Look at the versions first; the web application says so. A failure that comes after the limit has a line of its own. The time a client takes to send its body does not count; a body that the server leaves unread does not hold the limit up.

A deployment waits at most 21 of these seconds for the engine's check of the model, so its answer still comes within the limit unless an earlier version of the Process is still pending: each of those is checked first and may take as long, and past the limit the answer is `internalFailure` as above. A model that the engine cannot check in the 10 seconds one check may take is answered 422 `rejected` with the one diagnostic `host.admission.noVerdict`, whose text says that this is no judgement of the model. Nothing is stored then. A repeat gets the same answer at once for 10 minutes, and afterwards the model is checked anew. Other requests are answered meanwhile. Why a check did not finish is a `serviceFailure` line of the family `engine`, with the class `AdmissionTookTooLong`, `AdmissionOutOfMemory`, `AdmissionNotReached` or `AdmissionThreadFailed`. A check has 512 MB of heap in a thread of its own; a server started with `--max-old-space-size` gives each of its at most two threads that amount instead.

In an update, replace the engine's Workers first and the server last; when you go back to an older version, replace the server first. The Workers must never be older than the server: a Worker checks every program again and may refuse what a newer server accepted. If a version refuses the program of a running instance, the instance is kept. It waits, and goes on once a Worker that accepts the program is back ([lifecycle](../../../docs/TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#verdict-before-the-workflow)).

A service that answers a request although an engine call failed, with a start that is still pending or an action that is `indeterminate`, causes no HTTP failure. Why the call failed is a `serviceFailure` line with the `family` of [the service](src/service-failure-reporter.ts), or `engine` for a read, and the same `error`, at most once in five minutes for [the same failure](../../foundation/failure-log/README.md). The recovery at a server's start tells the same way what it met on the way, beside its own line for each item it could not recover.

A server that cannot start or close exits with 1 and says why once on stderr: a wrong setting as a plain sentence that names it, anything else as a JSON line (`event` is `serverFailure`, `message` says whether starting or closing failed, and the same `error`).

Set `PLATFORM_WEB_ASSET_DIRECTORY` to serve one built web application from the same origin after all API routes. The directory must exist and be readable when the server starts; otherwise the server ends with that wrong setting before it opens anything. Static serving is limited to regular files contained within that directory, excludes `/api` and `/api/**`, and uses the web entry point only as the fallback for extensionless browser routes. The setting is absent by default, so the ordinary local API loop remains unchanged. The process closes the HTTP server and all composed resources once when it receives `SIGINT` or `SIGTERM`. It answers the requests under way first, which an engine that does not answer delays by 30 seconds at most, and a client that is still sending a body or still reading an answer by as long as it takes; a connection kept open for a next request adds up to 5 seconds. Then it closes what it holds and the process ends, also while a call to the engine still waits. Nothing could be recorded any more by then, since the stores are closed: such a call loses only the line that would have told its end, and what it left open is settled by the next start of a local server or by the recovery Worker. Whoever stops the server by force has to leave it that time, as `stop_grace_period` in [`compose.yaml`](../../../compose.yaml) does.

## Learn more

- [Platform web application](../web/README.md) is the browser client for this API.
- [Architecture](../../../docs/ARCHITECTURE.md#applications) owns composition, dependency direction, and deployment shape.
- [Platform proposal](../../../docs/BPM-PLATFORM-PROPOSAL.md) owns the public product contract.
- [Shared persistence and projection proposal](../../../docs/BPM-PLATFORM-SHARED-PERSISTENCE-AND-PROJECTION-PROPOSAL.md) owns the two storage modes and horizontally safe read/recovery boundary.
- [`implementation-status-owner:BPM-PLATFORM`](../../../docs/BPM-PLATFORM-IMPLEMENTATION-MAP.md) records the exact current server surface.
- [M1 showcase](../../../showcase/m1-definition-deployment/README.md) provides the first complete real-host journey.

Run the package gate with `./scripts/pnpm.sh --filter @bpmn-lean/platform-server test`.
