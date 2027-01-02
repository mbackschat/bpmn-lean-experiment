# Platform server

`@bpmn-lean/platform-server` is the Node composition root for Product 2's public HTTP API. It selects one complete local or shared storage mode and wires platform modules and the engine gateway without owning BPMN meaning or module business rules.

## What you can do

Run the local API used by the web application for definition deployment and start, source and diagram retrieval, schedules, Message Start, target-free correlated Message publication, Process search and execution, human work, incidents, Work and incident audit, per-instance operator-audit export, metrics, and the release of instances that Temporal does not know.

## Quick start

**For a first look, [Docker Compose](../../../README.md#evaluate-the-current-kernel) is simpler:** four commands build and start everything, and nothing but Docker has to be installed. Take the local mode below if you do not want Docker, or want to change the code and see it run. It is for one person on one computer. It shows no history of more than 16,000 revisions, and there is [no supported way](#what-local-mode-does-not-promise) to move an instance to a server with the shared database later, so start a process that may grow that long on such a server.

You need macOS or Linux, a browser, and:

- **Node `26.15.1`**, here installed with [nvm](https://github.com/nvm-sh/nvm#installing-and-updating). `nvm --version` must answer.
- **Temporal's command line, version `1.8.1`**: take the file for your computer from [its release](https://github.com/temporalio/cli/releases/tag/v1.8.1), unpack it and put `temporal` into a directory of your `PATH`. `temporal --version` must answer. `brew install temporal` installs the newest version, with which this project is not tested.

Three programs run at the end, each in a terminal of its own: Temporal, which keeps the running instances, the engine Worker, which carries them on, and the platform server with the web pages. Lean, Java and PostgreSQL are not needed. **Run every command in the root directory of the checkout.**

### 1. Install and build

```sh
nvm install
npm install --global --ignore-scripts --no-audit --no-fund pnpm@12.29.0
./scripts/pnpm.sh install --frozen-lockfile
./scripts/pnpm.sh run build:temporal-host
./scripts/pnpm.sh run build:platform-server
./scripts/pnpm.sh run build:platform-web
ls packages/temporal-host/dist/evaluation-worker-main.js platform/apps/server/dist/main.js platform/apps/web/dist/index.html
```

It worked if the last command names three files and no error.

### 2. Write the settings into a file

The Worker and the server must name the same Namespace and Task Queue of Temporal, or they never meet. This writes the settings of both into one file, which Git ignores:

```sh
mkdir -p .data
cat > .data/local-mode.sh <<'END'
export BPMN_TEMPORAL_ADDRESS=127.0.0.1:7233
export BPMN_TEMPORAL_TLS=off
export BPMN_TEMPORAL_NAMESPACE=bpmn-local
export BPMN_TEMPORAL_TASK_QUEUE=bpmn-semantic
export BPMN_WORKER_IDENTITY=local-bpmn-worker
export BPMN_WORKER_HEALTH_PORT=8089
export BPMN_WORKER_SCRIPT_TIMEOUT_MS=5000
export BPMN_WORKER_EFFECTS_JSON='[]'
export PLATFORM_TEMPORAL_ADDRESS="$BPMN_TEMPORAL_ADDRESS"
export PLATFORM_TEMPORAL_TLS="$BPMN_TEMPORAL_TLS"
export PLATFORM_TEMPORAL_NAMESPACE="$BPMN_TEMPORAL_NAMESPACE"
export PLATFORM_TEMPORAL_TASK_QUEUE="$BPMN_TEMPORAL_TASK_QUEUE"
export PLATFORM_WEB_ASSET_DIRECTORY=platform/apps/web/dist
export PLATFORM_ENGINE_DEPLOYMENT_JSON="$(node --input-type=module --eval '
  import { showcaseEngineDeployment } from "./showcase/engine-deployment.ts";
  console.log(JSON.stringify(showcaseEngineDeployment()));
')"
END
```

The last setting tells the server which profiles the engine offers, read from `profiles/`. `BPMN_WORKER_EFFECTS_JSON` is empty: this Worker does no work for service tasks, so an instance waits at one until [a Worker with a handler](../../../examples/effect-worker/README.md) does it.

### 3. Start Temporal, in the first terminal

**Start it with a file, or every running instance and every deployed version is lost when it stops,** also when the computer restarts. Without `--db-filename` Temporal's development server [keeps everything in memory](https://docs.temporal.io/cli/command-reference/server), and Product 2 does not go on with a new, empty engine.

```sh
temporal server start-dev --db-filename .data/temporal.db
```

It worked if it prints `Temporal Persistence:` with the name of the file and goes on running. If it says `in-memory` there, stop it before you deploy anything. **Use the same file at each start, in the root directory of the same checkout:** the path counts from there, and in another directory Temporal begins with a new, empty file and names that.

### 4. Set the engine up once, then start its Worker, in the second terminal

```sh
nvm use
. .data/local-mode.sh
node packages/temporal-host/dist/evaluation-worker-main.js initialize-fresh-namespace --retention-seconds 604800 && echo "The engine is set up."
```

It worked if the last line is `The engine is set up.` An error begins with `Evaluation BPMN Worker failed:`.

- **`initialize-fresh-namespace`** makes the Namespace, in which Temporal keeps an ended instance for seven days (604,800 seconds), and in it the engine's population, the one Workflow through which every deployed version and every Message goes. Run it once for each new Temporal file, never as part of a restart. On a Namespace that exists it stops with `already exists` and changes nothing.
- **`create-population`** makes only the population, in a Namespace that exists. You need it only if the command above broke off after it had made the Namespace: `node packages/temporal-host/dist/evaluation-worker-main.js create-population`.
- **Run neither if the file of Temporal is lost or empty but `.data/platform` is still there.** Both would make a new engine that knows none of your instances and versions, and the server does not go on with it. First look whether Temporal was started in another directory. Else put [a copy of `.data`](../../../docs/BACKUP-AND-RESTORE-GUIDE.md#local-mode) back, if you made one, or [begin anew](#begin-anew).

Now start the Worker in the same terminal. It goes on running. If it ever hangs, it [ends itself](../../../docs/ARCHITECTURE.md#an-engine-worker-that-hangs) after a minute, and you start it again with the same command:

```sh
node packages/temporal-host/dist/evaluation-worker-main.js
```

### 5. Start the server, in the third terminal

First ask whether the Worker is ready:

```sh
nvm use
. .data/local-mode.sh
curl --silent --output /dev/null --write-out '%{http_code}\n' http://127.0.0.1:8089/readyz
```

`204` means yes. At `000` it is not there yet, so ask again after a few seconds; if it stays so, the second terminal says why. Then start the server, which goes on running as well:

```sh
node platform/apps/server/dist/main.js
```

It worked if it prints a line with `"event":"engineRecorded"` and `"temporalNamespace":"bpmn-local"`, and then `http://127.0.0.1:3000`. Without the first line it found no engine: stop it and look at step 4. If it has worked before, set nothing up again, but read the last point of that step. If it ends instead, its last line says why.

### 6. Deploy a model, start it and complete its task

Open `http://127.0.0.1:3000/` in the browser. The page says **Everyone who opens this page acts as demo-user**: local mode has this one user and no password, so leave the server on this computer.

1. Open **Definitions** and choose **Add BPMN definition**.
2. As **BPMN XML file** choose `scenarios/user-task-assignment-form-metadata/process.bpmn` in the checkout. As **Semantic profile ID** enter `cibseven-2.2.0`. Leave the rest and choose **Deploy definition**. The page says **Admitted and deployed** and shows `Process_UserTaskMetadata`, version 1.
3. Choose **Start version 1**. The page says **Process instance started** and shows its ID.
4. Open **Work**. The task **Approve** is there as **Unclaimed**; if not, choose **Refresh**. Choose **Claim**, and it says **Claimed by demo-user**.
5. Choose **Edit task**, then **True**, then **Complete task**. The list says **No current tasks.**
6. Open **Operations**, then **Process instances**. Choose **View details** at the instance: its status is **completed**.

The [browser walkthrough](../../../docs/BPM-PLATFORM-BROWSER-WALKTHROUGH.md#1-inspect-the-honest-capability-boundary) goes on from here with pictures. It was written for the installation with Compose; its incidents need a handler that this Worker does not have.

### Stop everything

Press Ctrl-C in each terminal, in this order, and wait each time until the prompt is back: **the server, the Worker, Temporal.** The server answers the requests under way first, which can take half a minute, and needs the other two for that. Running instances and open tasks stay in `.data`.

### Start again the next day

Nothing is installed, built or set up again. Start the three in this order, each in the root directory of the checkout.

First terminal:

```sh
temporal server start-dev --db-filename .data/temporal.db
```

Second terminal:

```sh
nvm use
. .data/local-mode.sh
node packages/temporal-host/dist/evaluation-worker-main.js
```

Third terminal, once the Worker is ready:

```sh
nvm use
. .data/local-mode.sh
node platform/apps/server/dist/main.js
```

It worked if **Operations → Process instances** shows the instances of the day before, and **Work** their open tasks. A timer inside an instance that fell due in the meantime fires now.

**Keep the checkout at its version as long as you need what is stored.** A newer version [does not go on with it](../postgresql-migrate/README.md#what-an-update-replaces), so after a `git pull` build again as in step 1 and begin anew.

### Long instances after a restart

After a restart of the Worker, instances that have done much come back one after the other, and until its turn an instance's page says that it does not answer. One with about 1,600 steps in its present Run takes about 3 to 6 seconds, twelve of them took 45 to 78. A smaller one takes less, one that goes on beside a service without an answer can take more, and all take longer while others make up timers that they missed. A second Worker likely shortens this, which is not measured. Start it in a terminal of its own, in the root directory of the checkout, with another port for its health:

```sh
nvm use
. .data/local-mode.sh
BPMN_WORKER_HEALTH_PORT=8090 BPMN_WORKER_IDENTITY=local-bpmn-worker-2 node packages/temporal-host/dist/evaluation-worker-main.js
```

With Compose it is `docker compose up --detach --no-recreate --scale bpmn-worker=2`, and with `bpmn-worker=1` there is one again.

### Begin anew

This deletes every instance, version and recorded action of the local mode, for good. Stop everything first:

```sh
rm -r .data
```

Then go on with step 2.

### If a step fails

- **A port is taken**, which the Worker and the server tell with `EADDRINUSE`. Temporal needs 7233 and 8233: stop the other Temporal. The Worker needs 8089, the server 3000: for another port, write a different number behind `BPMN_WORKER_HEALTH_PORT=`, or add the line `export PLATFORM_PORT=3001`, in `.data/local-mode.sh`, and use that number in the address too.
- **`PLATFORM_ENGINE_DEPLOYMENT_JSON is required`**, or a Worker's error that names a setting: this terminal has not read the settings. Run `. .data/local-mode.sh` in it, in the root directory of the checkout.
- **`Node 26.15.1 is required`:** run `nvm use` in this terminal.
- **A deployment or a start gets no answer:** look whether the Worker in the second terminal still runs. The section **The engine of this environment** under **Operations → Incidents** says [what is missing](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#the-engine-of-this-environment).

To change the web pages and see it at once, run [their development server](../web/README.md#run-locally) beside the three.

### What local mode does not promise

An update [replaces everything that is stored](../postgresql-migrate/README.md#what-an-update-replaces), the data directory as well as the local Temporal. Before an update, stop the server and Temporal, and copy [the data directory and the file of Temporal](../../../docs/BACKUP-AND-RESTORE-GUIDE.md#local-mode). A new version may change the files when it opens them, and the version before then refuses them. The copy is the only way back, without what happened since.

Local mode shows a history of at most 16,000 revisions, on the page of its instance and in its export. Each request for a history reads all of it, and the server does nothing else meanwhile, so it answers a longer one 503 with that reason. Near the limit one such request holds up all others for about 1.5 seconds on an Apple M1. The page of a guided demonstration, or of a running instance with open Multi-Instances, asks again half a second after each answer, so other requests then wait a good half of the time. From 12,000 revisions on, the page of an instance that can still go on tells of the limit, while the history can still be downloaded.

Above the limit the process instance itself is not affected. Its User Tasks, its incidents, Cancel Process and its operator history work here as before, since none of them reads the history; its page shows no overview, history or diagram, and it has no export. Only processes started on an installation with the shared database have no such limit, and there is no supported way to move an instance from local mode to such an installation.

A completion of a task that the engine did not answer stays open until the same page asks again or the server starts anew, since no recovery Worker takes it further. After a reload of the page nobody can complete, give back or free the task before that: start the server again once the engine answers.

A planned start or its cancellation whose call to the engine failed, as while Temporal cannot be reached, is stored and waits likewise: until the same request, a reading of the planned start, as its page makes one, or a start of the server at which the engine answers.

The step metrics of a definition version have no limit: each request for them reads the whole history of every running instance of the version, and holds up all other requests while it reads each one.

In local mode, a complete history of a long-running instance is not guaranteed. Product 2 reads it only when somebody opens the instance, and steps that Temporal has deleted by then are missing for good. The history, its export and the metrics then say what is missing, but nothing warns before. A long history may need several attempts. One request reads on in a history for 20 seconds and keeps what it read. If the history is longer, the answer is a 503 that says it is not available yet: an open execution page asks again by itself, the statistics of a definition only when somebody asks for them again.

## Running the server

`./scripts/pnpm.sh run platform:serve` builds the server and starts it with the settings of its terminal. Without settings it listens on `http://127.0.0.1:3000` and keeps SQLite and files under the ignored `.data/platform/`; only `PLATFORM_ENGINE_DEPLOYMENT_JSON` has no default. For a Temporal elsewhere, set [its address and its TLS, and leave its limit of unanswered inputs as it is](../../../docs/ARCHITECTURE.md#the-connection-to-temporal). Local mode retains its single-node startup recovery behavior.

At its start, local mode looks for [the engine its store belongs to](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#the-engine-of-this-environment) before it listens. If Temporal does not answer, the start takes up to five seconds longer and a `serviceFailure` line of the family `engine` says why.

Shared mode requires `PLATFORM_STORAGE_MODE=shared`, `PLATFORM_IDENTITY`, `PLATFORM_POSTGRESQL_RUNTIME_URL`, and `PLATFORM_PROJECTION_MAX_AGE_MS`. It uses only PostgreSQL adapters, performs one bounded readiness query for PostgreSQL 18 and [the exact schema epoch](src/shared-readiness.ts) plus one engine connection check, and performs no startup population reconciliation. The separate recovery worker owns background projection, lifecycle, and audit delivery. Successful shared projection reads carry the public freshness headers, and a 200 can be older than `PLATFORM_PROJECTION_MAX_AGE_MS`: the lists, the page of an instance and the step metrics [answer with the last state that was read](../../../docs/BPM-PLATFORM-SHARED-PERSISTENCE-AND-PROJECTION-PROPOSAL.md#projection-backed-read-contract), and only the headers tell a program so. An export above that age is refused; request paths never perform fleet-wide Product 1 queries.

**`PLATFORM_IDENTITY` says who people are.** With `gateway`, in shared mode alone, a web server of yours signs people in and names each one to the platform: the [sign-in guide](../../../docs/SIGN-IN-GUIDE.md) says how to set that up and check it. With `singleUser` nobody signs in. A shared server, which other people can reach, does not start without one of the two, so that whoever runs it knows which holds, and local mode needs no such word. With `singleUser` every visitor acts as the one person the server is configured with, which is `demo-user` unless `PLATFORM_FAKE_ACTOR_ID` says otherwise, and has that person's groups, by default those of a reviewer and of an operator. So everybody who reaches the server can deploy a model, complete every task, cancel every instance and read every history, and the action history names the same person for all of them. `GET /api/v1/me` tells a program as whom the server takes it. Let only people reach it who may do all of that, for instance through a sign-in of your own in front of it: that decides who gets in, but without `gateway` the server does not learn from it who somebody is. Without `PLATFORM_HOST` only the computer of the server reaches it, and the same holds for [the port of the Compose stack](../../../README.md#open-the-page-to-other-computers).

Every answer forbids caches to keep it (`cache-control: no-store`), a refusal too, so that no browser and no proxy shows one person what another one read. Only the files of the web build may be kept.

Every HTTP boundary answers an unexpected failure with its fixed `internalFailure` response, or with 503 where the failure made an incident or Work snapshot, an execution page, a look at the action history or an export unavailable, and reports the cause once as a JSON line on stderr (`event`, `route`, `method`, `path` without the query string, and the `error`), which is where a container log shows why a request returned 500 or such a 503. The `error` holds only what code decides, because a message can quote a stored value: its class as `name`, as `stack` the locations its stack names in installed files and Node's modules, a `code` where the [failure log](../../foundation/failure-log/src/failure-line.ts) lists it, the `exitCode` or the `signal` with which a process ended that the engine had started, the `message`, `processInstanceId` and `entry` of the failures the platform [diagnoses itself](../../contracts/src/diagnosed-failure.ts), and the nested `cause` and `errors`. A location is a hint where to look, not a proof: the file or module exists, but its line and column are not checked. Such a 503 without a line means that the data is not current yet or over a limit, or that the engine does not know an instance or cannot answer for it, where a `serviceFailure` line of the family `engine` says why. The stored batches and records that answer an execution page or export are judged before its age, so damage among them has a line also while the data is not current. In shared mode the export is sent in parts. Damage that only a later part shows gets its line then, and the download ends short of its `Content-Length`, so no file is sent that looks whole. A download that the server's stop cuts off leaves no line. A 503 of the flow-node metrics never has a line. A client that closes its connection before it has sent the whole request, or before it has the whole answer, is no failure and leaves no line either; what failed in the server meanwhile keeps its own.

A request is answered within 30 seconds after the server took the last of it. An engine without a Worker answers no start, no command and no question about an instance, and neither does an instance that no Worker can run; the request would wait for as long as that lasts. 24 seconds after the request came in, whoever waits is told what is known by then. A question about an instance ends so, and its route answers as where the instance cannot be read, mostly with 503 and the words that nothing was changed and that the same can be tried again: for opening, claiming, giving back, freeing or completing a task, for an incident and for the history of an instance. An instance with a long history, which the engine has to build up again first, is still read at the first try: 13,000 Events took [up to 11.7 seconds](../../../docs/TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#publication-of-earlier-runs). Only where several are built up again, as after a restart of the Workers, does each wait [for its turn](../../../docs/TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#one-rebuild-at-a-time), and whoever asks before is told to try again. A task completion, and in local mode an action on an incident, a held step or an instance, that is stored and sent and has no answer yet gets 202 `indeterminate`; its sending goes on. Holding or resuming a timer is stored too, and is answered with the timer as not confirmed. Planning a start or cancelling one is 503 `startUndecided` once it is stored, and the same request again tells how it stands; before that it is 503 `engineUnanswered`, and nothing is planned. A start by hand or by a Message gets 503 `startUndecided`, and a [correlated Message](../../../docs/BPM-PLATFORM-MESSAGE-INGRESS-SPEC.md#correlated-messages-of-a-version) 503 `engineUnanswered`, both with `Retry-After`, since the same request again is safe there: it gives the same instance. A [Message](../../../docs/BPM-PLATFORM-MESSAGE-INGRESS-SPEC.md#messages-sent-by-their-names) or a [Signal](../../../docs/BPM-PLATFORM-MESSAGE-INGRESS-SPEC.md#signals-sent-by-their-names) sent by its name is answered with 503, `Retry-After` and the Message or Signal as it stands. What is left at the limit of 30 seconds gets 500 `internalFailure`, whose message says that it may still take effect. The log gets one line whose cause says that the request got no answer. Nothing is taken back: the work goes on in the server and records the answer once it comes, and a repeat under the same identity finds it. A start is such a request: `PUT /api/v1/definitions/{processId}/versions/{version}/starts/{startId}` takes the `startId` that the caller chose, and the same request again answers with the same instance ([contract](../../../docs/BPM-PLATFORM-HUMAN-WORK-SPEC.md)). A deployment has no identity of the caller's, so one that is sent again after such an answer stores another version. Look at the versions first; the web application says so. A failure that comes after the limit has a line of its own. The time a client takes to send its body does not count; a body that the server leaves unread does not hold the limit up.

A deployment waits at most 21 of these seconds for the engine's check of the model and then at most 5 for the engine to tell which versions it has. Where the process begins with a Message, it first asks the engine for up to 5 seconds how many other processes begin with one of that name; without an answer it goes on, and the registration decides. Without that answer it gets 503 `engineVersionsUnavailable`, and nothing is stored; where the engine has no population the message says so, and that a repeat does not help. An engine that stops answering after that leaves the version stored and pending: 29 seconds after the request came in the answer is 409 `versionPending`, which says so, and the version registers by itself later. That holds also where an earlier version of the Process is still pending, each of which is checked first and may take as long. A model that the engine cannot check in the 10 seconds one check may take is answered 422 `rejected` with the one diagnostic `host.admission.noVerdict`, whose text says that this is no judgement of the model. Nothing is stored then. A repeat gets the same answer at once for 10 minutes, and afterwards the model is checked anew. Other requests are answered meanwhile. Why a check did not finish is a `serviceFailure` line of the family `engine`, with the class `AdmissionTookTooLong`, `AdmissionOutOfMemory`, `AdmissionNotReached` or `AdmissionProcessFailed`. A line with the class `AdmissionRepeated` is no failure of the request: V8 ended the first process of a check by a failed check of its own, and the repeat answered. There is at most one for each check. Under `AdmissionOutOfMemory`, `AdmissionRepeated` and `AdmissionProcessFailed` a `signal` of `SIGKILL` can be the engine's own, sent once V8 had written its last words. A check has 512 MB of heap in a process of its own, whatever limit the server has, so a model that needs more ends its check and nothing else. At most two such processes are at work, and one ends after a minute without a check. The engine's Workers check the model once more before they register it, for up to 10 seconds too. Where that takes longer than the limit leaves, the answer is `versionPending` too, and the version registers when the check ends. Where that check does not finish although the server's did, as on a slower Worker, the deployment is answered 409 `versionPending` with a log line `EngineRegistrationUndecided`: the version is stored and listed, no start of it succeeds, and each later version of the Process waits behind it, since versions register in their order. Every further deployment of the Process and every recovery asks again, and local mode does so by itself, after ten seconds and then after pauses that double up to five minutes. No operation removes such a version or passes it, so the ways out are a Worker that finishes the check, as on a faster machine, or deploying the model under another Process identifier.

In an update, replace the engine's Workers first and the server last; when you go back to an older version, replace the server first. The Workers must never be older than the server: a Worker checks every program again and may refuse what a newer server accepted. Nothing checks this order. An older Worker cannot read a program that has a field a newer version added, so it refuses every such start, and a refused start is lost for good: its identity stays taken, and the start has to be made again under a new one. A deployment that it cannot read is only held up: the version stays pending and registers with the next deployment of the Process or recovery after a newer Worker is there. With [Compose](../../../compose.yaml), `docker compose up --no-deps --wait bpmn-worker` replaces the Workers alone and `docker compose up --no-deps --wait platform-api` the server alone. Never replace the files of a Worker that runs: it loads the code of its check again later, which would then not fit the code that it runs. If a version refuses the program of a running instance, the instance is kept. It waits, and goes on once a Worker that accepts the program is back ([lifecycle](../../../docs/TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#verdict-before-the-workflow)).

Replace all servers and recovery Workers before anybody [frees a claimed task](../../../docs/BPM-PLATFORM-HUMAN-WORK-SPEC.md#who-holds-a-task-and-how-an-operator-frees-it): an older one cannot read that entry and stops delivering the task history until it is replaced.

`PLATFORM_TIMER_START_DEFAULT`, `active` or `held`, is [the setting for the timers](../../../docs/BPM-PLATFORM-DEFINITION-SCHEDULING-SPEC.md#the-setting-of-the-installation) of processes deployed for the first time. Local mode orders and reads the timers beside the server; why one could not be reached is a `serviceFailure` line of the family `timerStart`.

A service that answers a request although an engine call failed, with a start that is still pending or an action that is `indeterminate`, causes no HTTP failure. Nor does a start answered with 503 `startUndecided` before those 24 seconds, or with `operatorNeeded` although it is stored: its line has the family `directStart` and says what failed, or names the instance where the engine only did not tell the outcome yet. Why the call failed is a `serviceFailure` line with the `family` of [the service](src/service-failure-reporter.ts), or `engine` for a read, and the same `error`, at most once in five minutes for [the same failure](../../foundation/failure-log/README.md). A line of the family `readingWish` says that a page could not ask the recovery Workers for [a new reading](../../../docs/BPM-PLATFORM-SHARED-PERSISTENCE-AND-PROJECTION-PROPOSAL.md#instances-somebody-looks-at) of its instance; the answer was not concerned. The recovery at a server's start tells the same way what it met on the way, beside its own line for each item it could not recover.

A server that cannot start or close exits with 1 and says why once on stderr: a wrong setting as a plain sentence that names it, anything else as a JSON line (`event` is `serverFailure`, `message` says whether starting or closing failed, and the same `error`). Where a file of the local data directory is missing, empty or damaged, `error` or its innermost `cause` has the name of the file in `file`, and the guide says [what to do](../../../docs/BACKUP-AND-RESTORE-GUIDE.md#if-a-file-of-the-local-mode-is-damaged-or-missing).

Set `PLATFORM_WEB_ASSET_DIRECTORY` to serve one built web application from the same origin. The directory must exist and be readable when the server starts; otherwise the server ends with that wrong setting before it opens anything. Static serving is limited to regular files contained within that directory, excludes `/api` and `/api/**`, and uses the web entry point only as the fallback for extensionless browser routes. The setting is absent by default, so the ordinary local API loop remains unchanged. The process closes the HTTP server and all composed resources once when it receives `SIGINT` or `SIGTERM`. It answers the requests under way first, which an engine that does not answer delays by 30 seconds at most, and a client that is still sending a body or still reading an answer by as long as it takes; a connection kept open for a next request adds up to 5 seconds. Then it closes what it holds and the process ends, also while a call to the engine still waits; only in local mode it first waits for the step of the [search for instances](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#how-the-search-goes-on) that is under way, 15 seconds at most, and for the questions for [business keys](#the-keys-of-called-instances) that are. Nothing could be recorded any more by then, since the stores are closed: such a call loses only the line that would have told its end, and what it left open is settled by the next start of a local server or by the recovery Worker. Whoever stops the server by force has to leave it that time, as `stop_grace_period` in [`compose.yaml`](../../../compose.yaml) does.

## Who watches the server

`GET /readyz` tells whether the database of a running server answers: 200 if it does, 503 if not, never with a body. The reason of a 503 is a `serviceFailure` line of the family `readiness` in the log. However often the address is asked, the same reason has one line in five minutes, and the next one says in `repeated` how many were left out. It asks neither Temporal nor the engine Workers, without which the pages still work and say what is missing, and it does not repeat the check of the schema epoch and the engine with which a shared server starts.

With Kubernetes:

- **For the readiness probe use `/readyz`.** While the database does not answer, the server gets no requests.
- **For the liveness probe use `/`.** With `PLATFORM_WEB_ASSET_DIRECTORY` the server answers it from its memory, so it fails only if the server itself hangs. Without that setting nothing is served there, so ask `/readyz` and allow more failures in a row than your database needs for a restart: each outage that lasts longer restarts healthy servers.

## When the database is slow

Open pages ask again by themselves, so a slow PostgreSQL meets more and more of their questions. In shared mode two rules keep them from taking the place of what people do.

- **Looks have six of a server's sixteen connections.** Two more are for what one look reads for everybody, such as which instances the list of tasks lacks. The other eight always stay with what people do and with `/readyz`. A look that gets no connection within five seconds is answered as any failure of the database is: 503 for the lists of tasks and incidents, 500 elsewhere.
- **A page that got no answer waits longer each time.** After the first failure it waits as long as usual and after each further one twice as long, up to 30 seconds, and each time up to half as long again by chance, so that pages that failed together do not come back together. A list that is read every 5 seconds so asks at most four times in the first minute without an answer. The page of one instance waits from 2 up to 12 seconds. Whoever presses **Refresh** or comes back to the page does not wait.

## A page that is older than the server

A web page that was left open over an update says that the platform was updated, at the first answer it gets from the new server, and that reloading loses what was entered and what the page knows of actions whose outcome is open, except the IDs of [starts and Messages without an answer](../../../docs/BPM-PLATFORM-UI-DESIGN-SPEC.md#requests-without-an-answer-and-second-presses), where the browser lets the page store them. It keeps saying so, and it never reloads by itself. A page loaded from a version without this cannot say it.

With `PLATFORM_WEB_ASSET_DIRECTORY` the server reads `index.html` once, as it starts. The SHA-256 of that file names the web build: the served page carries it in `<meta name="bpmn-web-build">`, and every answer under `/api` in the `Bpmn-Web-Build` header. The page compares the two. It says nothing for an answer without the header, as through a proxy that drops it or for an error page of a proxy, and nothing where it has no tag itself, as from the Vite development server. A server that changed without a change of the web build says nothing either, since a reload would bring the same page.

`index.html` is sent with `cache-control: no-cache`, so a reload brings the new page. While servers of two builds answer behind one address, a page can say it also just after a reload. Replace the files of the web build only while the server is stopped: a running one goes on serving the `index.html` that it read at its start, whose other files may then be gone.

## A start whose outcome stays unknown

A direct start can keep the answer 503 [`startUndecided`](../../../docs/BPM-PLATFORM-HUMAN-WORK-SPEC.md#a-start-whose-outcome-stays-open), and after a 500 its outcome can be open too. **When in doubt, no new start ID:** it always begins another instance.

1. Check that Temporal and an engine Worker run, and have the same request sent again: the same URL with the same body. That settles nearly every start. If nobody can repeat it, as after a reload of the web page, the recovery Worker asks the engine by itself, in local mode the next start of the server.
2. Ask the caller for the process, the version, the start ID and **when the first request with this start ID was sent**, which the platform does not store. The web page names the start ID in its message; otherwise it is the last part of the URL, percent-decoded.
3. Make the ID of the instance from the first three. With Compose, put `docker compose exec platform-api` before the command:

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

4. Ask the platform's database with `psql`, with Compose `docker compose exec postgresql psql -U bpmn_admin -d bpmn_platform`. The query only reads:

```sql
SELECT state, replace(replace(convert_from(work_locator, 'UTF8'), 'bpmn-process:', ''), '%3A', ':') AS workflow_id
FROM bpmn_platform.confirmed_process_instances
WHERE process_instance_id = convert_to('INSTANCE ID', 'UTF8');
```

In local mode, stop the server, copy the file `definitions.sqlite` of its data directory, start the server again and ask the copy:

```sql
SELECT state, replace(replace(work_locator, 'bpmn-process:', ''), '%3A', ':') AS workflow_id
FROM confirmed_process_instances
WHERE process_instance_id = 'INSTANCE ID';
```

5. Look for this Workflow in the Temporal of the platform, with the values of `PLATFORM_TEMPORAL_ADDRESS` and `PLATFORM_TEMPORAL_NAMESPACE`. With [TLS or an API key](../../../docs/ARCHITECTURE.md#the-connection-to-temporal) add `--tls` and the options `--tls-ca-path`, `--tls-server-name`, `--tls-cert-path`, `--tls-key-path` and `--api-key` that belong to the settings:

```sh
temporal workflow describe --address ADDRESS --namespace NAMESPACE --workflow-id 'WORKFLOW ID'
```

With Compose, put `docker compose exec temporal` before it; the address is `127.0.0.1:7233` there and the Namespace `bpmn-evaluation`, unless `BPMN_EVALUATION_NAMESPACE` names another. For a completed Workflow, `temporal workflow result` with the same options prints its result.

Only the answer that this Workflow was not found counts as not found. A failed connection, a missing right or an unknown Namespace says nothing. Check that you ask the right Temporal: the same command must find the Workflow of a `confirmed` start whose instance still runs.

| `state` | Workflow in Temporal | What to do |
|---|---|---|
| no row | | Nothing is stored. Send the same request again, but after a restore of the database read [this](../../../docs/BPM-PLATFORM-HUMAN-WORK-SPEC.md#a-start-repeated-after-the-database-was-restored) first. |
| `reserved` | | It was not sent yet and will be, so never use a new start ID. The recovery Worker sends it, in local mode the server itself, which tries after ten seconds and then after pauses that double up to five minutes. It goes out once the engine takes it, also days later, nobody can take it back, and [kept starts go out in no particular order](../../../docs/BPM-PLATFORM-HUMAN-WORK-SPEC.md#a-start-that-is-kept-until-the-engine-takes-it). For an engine whose population has ended nothing sends it any more. Lines of the family `directStart` in the server's log say what keeps it back. |
| `confirmed` | | The instance was started. The same request answers with it. |
| `deleted` | | There was an instance. It ended, and its data was deleted after the days of its version. The same request gets 410. A new start ID gives another instance. |
| `addressTaken` | | Send the same request again, with the original details. Only where these get 409 is a new start ID allowed, and after a restore of the database only once you have read [this](../../../docs/BPM-PLATFORM-HUMAN-WORK-SPEC.md#a-start-repeated-after-the-database-was-restored). With 503 the instance of this very start may be there: go on with the rows below. |
| any other | runs | The start is under way or its instance runs. No new start ID. See in Temporal why the Workflow does not go on, and do not end it. |
| any other | completed, with the result `ended` or `halted` | There was an instance. A new start ID gives another one. |
| any other | completed, with the result `notStarted` or `refused` | There never was an instance, and the same request keeps failing. Remove the cause that `code` in the result names; then a new start ID is safe. |
| any other | failed, terminated, cancelled or timed out | It never goes on, and 503 or 500 can stay for good. Nothing here tells for certain whether an instance began, so there is no safe new start ID: look in the history of the Workflow at what it did, and decide whether another instance may run beside that. |
| any other | not found | It was never sent, is still on its way, or ran and was deleted. A new start ID is safe only after both checks below. |

- **Is it still on its way?** A server or recovery Worker that could not reach Temporal goes on trying to send it. With Temporal running, restart **all** servers and **all** recovery Workers, then look again in the database and in Temporal.
- **Did it run, and Temporal deleted it?** It then looks exactly like one that was never sent. You can rule this out only if all of this holds: the first request is younger than the shortest retention period that the Namespace has had since; nobody deleted the Workflow; and the platform has used this same Namespace of this same Temporal ever since, neither set up anew nor put back from a backup. `temporal operator namespace describe` tells the present period. If you cannot rule it out, take it that the instance ran; nothing here can tell.

On the web page, a new start ID is a reload and a new start. The row of the old start stays and does no harm. Never delete or change it.

## An instance that does not answer

The Incidents page tells of such an instance in one of three cases. **Terminate one last, and in the third case never:** its work is then lost, and nothing brings it back.

- **The engine asked it whether it waits for a Message, and it did not answer.** While it stays silent, every such Message to its version is refused, also those for other instances.
- **The engine handed it a Message or a Signal, and it does not confirm it.** Nobody can tell whether it took it, so do not send it again. All other Messages, Signals and new starts wait behind it, and the engine does not give it up by itself.
- **The engine began it, and it does not confirm its start.** Everything waits behind this too. Begin no other in its place. The page mostly cannot name this instance, since the platform has no record of it before the start is confirmed. Temporal tells which one it is: open the Workflow of the type `runPopulationIngress`, and there the pending Activity `startPopulation`. Its last heartbeat holds the Workflow ID. Follow steps 1 and 2 with it. Unless one of them says to wait, give the ID and the log to whoever maintains the engine, for whom [the specification says](../../../docs/TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#a-start-that-is-not-confirmed) what to do. Do nothing of steps 3 and 4 yourself.

1. **Look first, and wait only with a reason.** There are two: the engine Workers were just started, or their log says that others are being rebuilt (step 2). A healthy instance can then take an hour or longer to answer. If the release was just changed, read the log first (step 2): it names an instance that the present release cannot continue, and waiting does not help that one.
   - **In the first case** waiting costs little. The instance answers again once its own page shows its status. The line on the Incidents page changes only when the engine asks it the next time, as with the next such Message.
   - **In the second and the third** everything stands while you wait. The engine asks again by itself, about two minutes apart at most, and the line goes once the instance confirms.
2. **Look for the cause.** The same page may name the instance under "Steps the engine fails to carry out", with the reason. If this is that its release could not continue what an earlier one began, waiting does not help: go on with step 3. With any other reason, or none, the log decides, since an instance that only waits until others are rebuilt can stand there too. Read the log of the engine Worker since its last start. An older line may come from a release that runs no more, and only instances that were asked have one. The engine Worker repeats its line of a failing step at most every ten minutes.

   | The line says | What it means | What to do |
   |---|---|---|
   | `this release cannot continue it` | The present release cannot continue the instance. The line has the Workflow ID: search Temporal for it, and the memo of the Workflow there names the Process instance. Beside it can stand `Nondeterminism error` or that the release refuses or cannot read its program, each with a Run ID alone. | Step 3. If Temporal shows the Workflow as closed, nothing is to be done for it: a look at the page of an ended instance brings the same line. |
   | `ran out while others were rebuilt` | The instance waits for its turn. | If `this release cannot continue it` stands there for the same instance too, that decides. Otherwise wait. If it lasts longer than an hour and the release was changed since the instance began, go on with step 3; if it was not changed, ask whoever maintains the engine. |
   | `An instance takes longer to be rebuilt from its history than its Workflow Task may last` | It can still answer [after some minutes](../../../docs/TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#one-rebuild-at-a-time). The line has the Workflow ID. | Wait. Only if the log names the same instance again and again for hours, terminate it as in step 4. |
   | `an instance does not say which Signals it threw` | The engine reads them from its history instead. | Nothing for this line alone. If the page still says after an hour that the engine waits for this instance and no other, terminating does not help: do what [the guide](../../../docs/BACKUP-AND-RESTORE-GUIDE.md#if-the-engine-waits-for-one-instance-without-an-end) says. |
   | `the step failed`, or another error | The first one has the Workflow ID as well. The error itself stands beside it only if the first attempt at the step met it. | Terminate nothing. Ask whoever maintains the engine. |
   | nothing of the instance | It probably waits for its turn. A Worker that died over it left no line either. | Terminate nothing, and wait. If it lasts longer than an hour, ask whoever maintains the engine. |

3. **Did step 2 send you here, and was the release changed at any time since the instance began?** Then terminate none, however many there are, and go back to the release before. If the change also changed the database of the platform, its servers need [the copy from before](../../../docs/BACKUP-AND-RESTORE-GUIDE.md#putting-back-product-2s-database).
   1. Stop all engine Workers of the present release.
   2. Put the servers of the release before in place.
   3. Start the engine Workers of the release before. Never run both at once.

   An instance that the present release has begun may then fail in its turn.
4. **Was it never changed, does the log say `this release cannot continue it` of this instance, and did the instance confirm its start?** Then somebody who runs Temporal can terminate its Workflow there. Use Terminate and not Cancel, which such an instance does not answer. Others may stand behind it, since a refusal names only the first: if the next one names another instance, terminate no more and ask whoever maintains the engine.

## The keys of called instances

In local mode the server asks the engine every 30 seconds, for the first time 30 seconds after its start, for the [business keys](../../../docs/BPM-PLATFORM-HUMAN-WORK-SPEC.md#business-keys) of the instances that the open ones call. It keeps those keys and nothing else of the steps.

- It asks for an open instance whose model has a Call Activity in every round, for any other only until its steps were read once, and for one that ended since the last round until its steps were read to the end once.
- Without news that is one Query and one Describe an instance, so 100 of each in half a minute with 100 such instances. A round asks for 100 at most, and more take turns, the ended ones that were not read yet among them: with 1,000 of both together a key comes within five minutes.
- No list and no request waits for it. A look at a list asks the engine nothing more than before.
- A Query costs more where no Worker has the instance in memory any more: one of them then replays its history first, and a long history takes correspondingly long.
- A round ends early where Temporal gives no answer for ten instances at once, and the next one goes on. A key whose steps Temporal has deleted by then stays unknown.

## What a proxy may log

The platform's own logs name the path of a request without its query. A proxy in front of it may log the whole address, and a search or filter has there what a person typed, as in `GET /api/v1/work-tasks?find=…`, `GET /api/v1/incidents?find=…` and `GET /api/v1/process-instances?businessKey=…`. An open page repeats the first two by itself, the one of the tasks every five seconds. A search can hold a business key or the name of a task, so let the proxy leave out the query, or treat its log as you treat the platform's data.

## Limits of long use

One installation takes 4,096 deployments in all, unchanged files included. From 3,277 on each deployment warns its sender, and the log has one `serviceFailure` line for them in five minutes at most. After the last one each further deployment is answered 409 `engineDeploymentsFull` and has an `internalFailure` line of its own. The [operations specification](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#how-many-deployments-an-engine-takes) says what counts and what to do in time.

The database keeps every ended instance with its history and only grows, by about 1.8 GB a year at 200 instances a day with 10 inputs each. The [backup guide](../../../docs/BACKUP-AND-RESTORE-GUIDE.md#how-much-the-database-grows) has the numbers, and says why no row may be deleted by hand.

## Learn more

- [Platform web application](../web/README.md) is the browser client for this API.
- [Architecture](../../../docs/ARCHITECTURE.md#applications) owns composition, dependency direction, and deployment shape.
- [Platform proposal](../../../docs/BPM-PLATFORM-PROPOSAL.md) owns the public product contract.
- [Shared persistence and projection proposal](../../../docs/BPM-PLATFORM-SHARED-PERSISTENCE-AND-PROJECTION-PROPOSAL.md) owns the two storage modes and horizontally safe read/recovery boundary.
- [`implementation-status-owner:BPM-PLATFORM`](../../../docs/BPM-PLATFORM-IMPLEMENTATION-MAP.md) records the exact current server surface.
- [M1 showcase](../../../showcase/m1-definition-deployment/README.md) provides the first complete real-host journey.

Run the package gate with `./scripts/pnpm.sh --filter @bpmn-lean/platform-server test`.
