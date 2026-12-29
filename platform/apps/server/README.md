# Platform server

`@bpmn-lean/platform-server` is the Node composition root for Product 2's public HTTP API. It selects one complete local or shared storage mode and wires platform modules and the engine gateway without owning BPMN meaning or module business rules.

## What you can do

Run the local API used by the web application for definition deployment and start, source and diagram retrieval, schedules, Message Start, target-free correlated Message publication, Process search and execution, human work, incidents, Work and incident audit, per-instance operator-audit export, metrics, and the release of instances that Temporal does not know.

## Quick start

With Temporal available at `127.0.0.1:7233`, or at the address and by the TLS that [the settings](../../../docs/ARCHITECTURE.md#the-connection-to-temporal) name, run:

```sh
./scripts/pnpm.sh run platform:serve
```

The default listener is `http://127.0.0.1:3000`, with local SQLite and filesystem state under ignored `.data/platform/`. Local mode retains its single-node startup recovery behavior.

At its start, local mode looks for [the engine its store belongs to](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#the-engine-of-this-environment) before it listens. If Temporal does not answer, the start takes up to five seconds longer and a `serviceFailure` line of the family `engine` says why.

In local mode, a complete history of a long-running instance is not guaranteed. Product 2 reads it only when somebody opens the instance, and steps that Temporal has deleted by then are missing for good. The history, its export and the metrics then say what is missing, but nothing warns before. A long history may need several attempts. One request reads on in a history for 20 seconds and keeps what it read. If the history is longer, the answer is a 503 that says it is not available yet: an open execution page asks again by itself, the statistics of a definition only when somebody asks for them again.

Shared mode requires `PLATFORM_STORAGE_MODE=shared`, `PLATFORM_POSTGRESQL_RUNTIME_URL`, and `PLATFORM_PROJECTION_MAX_AGE_MS`. It uses only PostgreSQL adapters, performs one bounded readiness query for PostgreSQL 18 and [the exact schema epoch](src/shared-readiness.ts) plus one engine connection check, and performs no startup population reconciliation. The separate recovery worker owns background projection, lifecycle, and audit delivery. Successful shared projection reads carry the public freshness headers; request paths never perform fleet-wide Product 1 queries.

Every HTTP boundary answers an unexpected failure with its fixed `internalFailure` response, or with 503 where the failure made an incident or Work snapshot, an execution page or an export unavailable, and reports the cause once as a JSON line on stderr (`event`, `route`, `method`, `path` without the query string, and the `error`), which is where a container log shows why a request returned 500 or such a 503. The `error` holds only what code decides, because a message can quote a stored value: its class as `name`, as `stack` the locations its stack names in installed files and Node's modules, a `code` where the [failure log](../../foundation/failure-log/src/failure-line.ts) lists it, the `message` and `processInstanceId` of the failures the platform [diagnoses itself](../../contracts/src/diagnosed-failure.ts), and the nested `cause` and `errors`. A location is a hint where to look, not a proof: the file or module exists, but its line and column are not checked. Such a 503 without a line means that the data is not current yet or over a limit, or that the engine does not know an instance or cannot answer for it, where a `serviceFailure` line of the family `engine` says why. The stored batches and records that answer an execution page or export are judged before its age, so damage among them has a line also while the data is not current. A 503 of the flow-node metrics never has a line.

A request is answered within 30 seconds after the server took the last of it. An engine without a Worker answers no start and no command, and the request would wait for as long as that lasts. At the limit it gets 500 `internalFailure`, whose message says that it may still take effect, and one line whose cause says that the request got no answer. Nothing is taken back: the work goes on in the server and records the answer once it comes, and a repeat under the same identity finds it. A start is such a request: `PUT /api/v1/definitions/{processId}/versions/{version}/starts/{startId}` takes the `startId` that the caller chose, and the same request again answers with the same instance ([contract](../../../docs/BPM-PLATFORM-HUMAN-WORK-SPEC.md)). A deployment has no identity of the caller's, so one that is sent again after such an answer stores another version. Look at the versions first; the web application says so. A failure that comes after the limit has a line of its own. The time a client takes to send its body does not count; a body that the server leaves unread does not hold the limit up.

A deployment waits at most 21 of these seconds for the engine's check of the model and then at most 5 for the engine to tell which versions it has. Without that answer it gets 503 `engineVersionsUnavailable`, and nothing is stored. An engine that stops answering after that leaves the version stored and pending, and the message above holds. So the answer still comes within the limit unless an earlier version of the Process is still pending: each of those is checked first and may take as long, and past the limit the answer is `internalFailure` as above. A model that the engine cannot check in the 10 seconds one check may take is answered 422 `rejected` with the one diagnostic `host.admission.noVerdict`, whose text says that this is no judgement of the model. Nothing is stored then. A repeat gets the same answer at once for 10 minutes, and afterwards the model is checked anew. Other requests are answered meanwhile. Why a check did not finish is a `serviceFailure` line of the family `engine`, with the class `AdmissionTookTooLong`, `AdmissionOutOfMemory`, `AdmissionNotReached` or `AdmissionThreadFailed`. A check has 512 MB of heap in a thread of its own; a server started with `--max-old-space-size` gives each of its at most two threads that amount instead. The engine's Workers check the model once more before they register it, for up to 10 seconds too. There is one exception to the limit above: after 21 seconds for the check and 5 for the versions, 4 of the 30 are left for storing and registering, so where the Workers' check takes longer the caller reads that the deployment may still take effect. The version is then stored and registers when the check ends. Where that check does not finish although the server's did, as on a slower Worker, the deployment fails with 500 `internalFailure` and a log line `EngineRegistrationUndecided`: the version is stored and listed, no start of it succeeds, and each later version of the Process waits behind it, since versions register in their order. Every further deployment of the Process and every recovery asks again. No operation removes such a version or passes it, so the ways out are a Worker that finishes the check, as on a faster machine, or deploying the model under another Process identifier.

In an update, replace the engine's Workers first and the server last; when you go back to an older version, replace the server first. The Workers must never be older than the server: a Worker checks every program again and may refuse what a newer server accepted. Nothing checks this order. An older Worker cannot read a program that has a field a newer version added, so it refuses every such start, and a refused start is lost for good: its identity stays taken, and the start has to be made again under a new one. A deployment that it cannot read is only held up: the version stays pending and registers with the next deployment of the Process or recovery after a newer Worker is there. With [Compose](../../../compose.yaml), `docker compose up --no-deps --wait bpmn-worker` replaces the Workers alone and `docker compose up --no-deps --wait platform-api` the server alone. Never replace the files of a Worker that runs: it loads the code of its check again later, which would then not fit the code that it runs. If a version refuses the program of a running instance, the instance is kept. It waits, and goes on once a Worker that accepts the program is back ([lifecycle](../../../docs/TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#verdict-before-the-workflow)).

`PLATFORM_TIMER_START_DEFAULT`, `active` or `held`, is [the setting for the timers](../../../docs/BPM-PLATFORM-DEFINITION-SCHEDULING-SPEC.md#the-setting-of-the-installation) of processes deployed for the first time. Local mode orders and reads the timers beside the server; why one could not be reached is a `serviceFailure` line of the family `timerStart`.

A service that answers a request although an engine call failed, with a start that is still pending or an action that is `indeterminate`, causes no HTTP failure. Nor does a start answered with 503 `startUndecided`: its line has the family `directStart` and says what failed, or names the instance where the engine only did not tell the outcome yet. Why the call failed is a `serviceFailure` line with the `family` of [the service](src/service-failure-reporter.ts), or `engine` for a read, and the same `error`, at most once in five minutes for [the same failure](../../foundation/failure-log/README.md). The recovery at a server's start tells the same way what it met on the way, beside its own line for each item it could not recover.

A server that cannot start or close exits with 1 and says why once on stderr: a wrong setting as a plain sentence that names it, anything else as a JSON line (`event` is `serverFailure`, `message` says whether starting or closing failed, and the same `error`).

Set `PLATFORM_WEB_ASSET_DIRECTORY` to serve one built web application from the same origin after all API routes. The directory must exist and be readable when the server starts; otherwise the server ends with that wrong setting before it opens anything. Static serving is limited to regular files contained within that directory, excludes `/api` and `/api/**`, and uses the web entry point only as the fallback for extensionless browser routes. The setting is absent by default, so the ordinary local API loop remains unchanged. The process closes the HTTP server and all composed resources once when it receives `SIGINT` or `SIGTERM`. It answers the requests under way first, which an engine that does not answer delays by 30 seconds at most, and a client that is still sending a body or still reading an answer by as long as it takes; a connection kept open for a next request adds up to 5 seconds. Then it closes what it holds and the process ends, also while a call to the engine still waits; only in local mode it first waits for the step of the [search for instances](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#how-the-search-goes-on) that is under way, 15 seconds at most. Nothing could be recorded any more by then, since the stores are closed: such a call loses only the line that would have told its end, and what it left open is settled by the next start of a local server or by the recovery Worker. Whoever stops the server by force has to leave it that time, as `stop_grace_period` in [`compose.yaml`](../../../compose.yaml) does.

## A start whose outcome stays unknown

A direct start can keep the answer 503 [`startUndecided`](../../../docs/BPM-PLATFORM-HUMAN-WORK-SPEC.md#a-start-whose-outcome-stays-open), and after a 500 its outcome can be open too. Check first that Temporal and an engine Worker run, and send the same request again: the same URL with the same body. That settles nearly every start. For one that stays open, find out what became of it before anybody uses a new start ID, since a new one always begins another instance. You need the process, the version and the start ID. The web page names the start ID in its message; for any other caller it is the last part of the URL, percent-decoded.

First make the ID of the instance from these three. This needs only Node and asks nothing. With Compose, put `docker compose exec platform-api` before it:

```sh
node -e '
  const [processId, version, startId] = process.argv.slice(1);
  const digest = require("node:crypto").createHash("sha256")
    .update(JSON.stringify(["bpmn-platform-start-instance", processId, Number(version), startId])).digest();
  digest[6] = (digest[6] & 15) | 128;
  digest[8] = (digest[8] & 63) | 128;
  console.log(digest.toString("hex", 0, 16).replace(/(.{8})(.{4})(.{4})(.{4})/, "$1-$2-$3-$4-"));
' -- 'PROCESS' 'VERSION' 'START ID'
```

Then ask the platform's database with `psql`. The query only reads:

```sql
SELECT state, replace(replace(convert_from(work_locator, 'UTF8'), 'bpmn-process:', ''), '%3A', ':') AS workflow_id
FROM bpmn_platform.confirmed_process_instances
WHERE process_instance_id = convert_to('INSTANCE ID', 'UTF8');
```

In local mode, stop the server, ask a copy of the file `definitions.sqlite` without `bpmn_platform.`, `convert_from` and `convert_to`, and start the server again.

Last, look for `workflow_id` in Temporal, in the Namespace of `PLATFORM_TEMPORAL_NAMESPACE`: `temporal workflow describe --namespace NAMESPACE --workflow-id 'WORKFLOW ID'`.

| What you find | What it means | What to do |
|---|---|---|
| no row | the platform stored no such start | Send the same request again. After [a restore of the database](../../../docs/BPM-PLATFORM-HUMAN-WORK-SPEC.md#a-start-repeated-after-the-database-was-restored) read there first. |
| `reserved` | nothing was sent yet, and the platform sends it by itself as soon as it can | Send the same request again. A new start ID gives a second instance. |
| `confirmed` | the instance was started | Send the same request again: it answers with the instance. |
| `addressTaken` | the start ID belongs to another start | Use a new start ID. |
| another state, and the Workflow is there | the instance exists or its start is under way | Send the same request again. If the answer stays, see in Temporal why its Workflow does not go on. Do not end the Workflow there: the start could then stay open for good. |
| another state, and Temporal has no such Workflow | the start was never sent, is still on its way, **or its instance ran and Temporal has deleted it since** | Rule out the last two as below. Only then use a new start ID; on the web page, reload and start again. |

- **It may still be on its way.** A server or recovery Worker that sent a start while Temporal did not answer goes on trying. With Temporal running, restart the servers and the recovery Workers, and look again.
- **The instance may have ended and been deleted.** Temporal deletes an instance when the retention period has passed after its end, and then the start looks exactly like one that was never sent: neither the database nor Temporal tells the two apart. It cannot be so if the first request with this start ID is younger than the retention period, nobody deleted the Workflow by hand, and Temporal was not put back from a backup since. Otherwise find out from what the process does elsewhere whether it ran. As long as you cannot rule it out, take it as an instance that ran.

The row of the old start stays and does no harm. Never delete or change it.

## Limits of long use

One installation takes 4,096 deployments in all, unchanged files included. From 3,277 on each deployment warns its sender, and the log has one `serviceFailure` line for them in five minutes at most. After the last one each further deployment is answered 409 `engineDeploymentsFull` and has an `internalFailure` line of its own. The [operations specification](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#how-many-deployments-an-engine-takes) says what counts and what to do in time.

The database keeps every ended instance with its history and only grows, by about 1.7 GB a year at 200 instances a day. The [backup guide](../../../docs/BACKUP-AND-RESTORE-GUIDE.md#how-much-the-database-grows) has the numbers, and says why no row may be deleted by hand.

## Learn more

- [Platform web application](../web/README.md) is the browser client for this API.
- [Architecture](../../../docs/ARCHITECTURE.md#applications) owns composition, dependency direction, and deployment shape.
- [Platform proposal](../../../docs/BPM-PLATFORM-PROPOSAL.md) owns the public product contract.
- [Shared persistence and projection proposal](../../../docs/BPM-PLATFORM-SHARED-PERSISTENCE-AND-PROJECTION-PROPOSAL.md) owns the two storage modes and horizontally safe read/recovery boundary.
- [`implementation-status-owner:BPM-PLATFORM`](../../../docs/BPM-PLATFORM-IMPLEMENTATION-MAP.md) records the exact current server surface.
- [M1 showcase](../../../showcase/m1-definition-deployment/README.md) provides the first complete real-host journey.

Run the package gate with `./scripts/pnpm.sh --filter @bpmn-lean/platform-server test`.
