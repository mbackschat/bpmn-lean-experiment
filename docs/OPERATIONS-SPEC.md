# Operating the product

This document is for whoever runs the product for others: what to do when something looks wrong, what runs, how large to make it, what to expect of it and how long things are kept.

**Three rules hold in every situation:**

1. **When in doubt, send the same again, under the same identifier. Never begin a new one in its place.** A final answer, such as `noReceiver` or `refused`, leaves no doubt: what you send after it is new. Two exceptions: a deployment has no identifier, so look at the list of versions first, and after a restore [other rules](#you-back-up-or-restore) hold.
2. **Never end, reset or complete anything in Temporal by hand** unless a section here or the guide that it links says so. What is ended there does not come back.
3. **Never change or delete rows in the platform's database** outside the repairs of the [backup guide](BACKUP-AND-RESTORE-GUIDE.md#if-a-single-record-cannot-be-read).

## Find your situation

**A part has trouble**

| Part | Go to |
|---|---|
| Engine Worker | [stopped or died](#an-engine-worker-stopped-or-died), [hangs](#an-engine-worker-hangs), [is too small](#an-engine-worker-is-too-small) |
| Recovery Worker | [stopped, hangs or is too small](#the-recovery-worker-stopped-hangs-or-is-too-small) |
| Platform server | [stopped](#the-platform-server-stopped) |
| Temporal | [is away](#temporal-is-away), [is slow](#temporal-is-slow), [was emptied, or another one answers](#temporal-was-emptied-or-another-one-answers), [was put back alone](#temporal-was-put-back-alone) |
| The platform's database | [is away](#the-platforms-database-is-away), [is slow](#the-platforms-database-is-slow), [was put back](#the-platforms-database-was-put-back), [holds damaged entries](#histories-lack-steps-or-entries-are-damaged), [is getting large](#5-how-long-things-are-kept) |
| The computer | [the disk is full](#the-disk-is-full), [a clock was set back](#a-clock-was-set-back) |

**You see a heading on the page Operations → Incidents**

| Heading | Go to |
|---|---|
| Messages and new starts stand still, or Messages and new starts | [Messages and new starts stand still](#messages-and-new-starts-stand-still) |
| Steps the engine fails to carry out | [One instance does not answer](#one-instance-does-not-answer) |
| Messages refused because an instance did not answer | [One instance does not answer](#one-instance-does-not-answer) |
| Current incidents | [An incident](#an-incident), or [many at once after an outage](#many-incidents-after-an-outage) |
| Held steps | [A held step](#a-held-step) |
| Steps waiting for a Worker or a service | [A step waits for a Worker or a service](#a-step-waits-for-a-worker-or-a-service) |
| Steps that are due and wait | [Steps that are due and wait](#steps-that-are-due-and-wait) |
| Stopped Process instances | [The engine stopped an instance](#the-engine-stopped-an-instance) |
| The engine soon takes no further waiting instance, or stops every further one | [Too many instances wait](#too-many-instances-wait) |
| Signals that did not reach everybody, or Signals that failed at their receiver | [A Signal did not reach everybody](#a-signal-did-not-reach-everybody) |
| This list is incomplete | [A list is old or incomplete](#a-list-is-old-or-incomplete) |
| Open tasks, or open incidents, that cannot be shown here | [A task that nobody can do here](#a-task-that-nobody-can-do-here) |
| The engine of this environment, with a warning | [Temporal was emptied, or another one answers](#temporal-was-emptied-or-another-one-answers) |
| Instances Temporal does not know | [Instances that Temporal does not know](#instances-that-temporal-does-not-know) |
| Instances without a record | [The platform's database was put back](#the-platforms-database-was-put-back) |
| Incomplete histories | [Histories lack steps, or entries are damaged](#histories-lack-steps-or-entries-are-damaged) |
| Deletion of ended instances | [How long things are kept](#5-how-long-things-are-kept) |

**Somebody tells you what they got**

| They say | Go to |
|---|---|
| "The server answers 503" | [Something answers 503](#something-answers-503) |
| "Somebody ended something in Temporal" | [A Workflow was ended by hand](#a-workflow-was-ended-by-hand) |
| "Who did that?" | [How long things are kept](#5-how-long-things-are-kept) |
| "May I send it again?" | [The table of repeats](#what-holds-for-everything-that-is-sent) |
| "I started it and do not know whether it runs" (`startUndecided`) | [A start without a certain answer](#a-start-without-a-certain-answer) |
| "An instance began that nobody asked for now" | [A start that goes out late](#a-start-that-goes-out-late) |
| "This process does harm, stop it" | [A process must not start any more](#a-process-must-not-start-any-more) |
| "I cannot deploy" | [A deployment is refused or waits](#a-deployment-is-refused-or-waits) |
| "My Message gets 503" | [A Message or Signal without an answer](#a-message-or-signal-without-an-answer) |
| "Nobody received my Message" or "several could" | [A Message that nobody takes](#a-message-that-nobody-takes) |
| "Messages have become slow" | [Hundreds of instances wait for one Message](#hundreds-of-instances-wait-for-one-message) |
| "Everything stood still while a Signal went out" | [A Signal goes to many](#a-signal-goes-to-many) |
| "Was it charged twice?" | [Service steps](#service-steps), [an incident](#an-incident) |
| "It waits for the service for hours" | [A step waits for a Worker or a service](#a-step-waits-for-a-worker-or-a-service) |
| "A task should have appeared and is not there" | [Something should show and does not](#something-should-show-and-does-not) |
| "I had claimed a task and it is gone" | [A claimed task is gone](#a-claimed-task-is-gone) |
| "I completed a task and it is still there" | [A completed task without an answer](#a-completed-task-without-an-answer) |
| "The task refuses every completion" | [An instance that cannot go on](#an-instance-that-cannot-go-on) |
| "The task is held by somebody who is away", or "a colleague has left" | [A task in the hands of somebody who is away](#a-task-in-the-hands-of-somebody-who-is-away) |
| "My Retry is refused" (`cancelUnderway`) | [A Retry while a cancellation is open](#a-retry-while-a-cancellation-is-open) |
| "I cancelled it and it still runs" | [A cancellation without a result](#a-cancellation-without-a-result) |
| "The timer did not start anything" | [A date passed and nothing began](#a-date-passed-and-nothing-began) |
| "The list says that it is old" | [A list is old or incomplete](#a-list-is-old-or-incomplete) |
| "The page says that the platform was updated" | [A page that is older than the server](#a-page-that-is-older-than-the-server) |
| "I cannot get in" or "I see less than I should" | [People who are not admitted](#people-who-are-not-admitted) |

**You plan something:** [a restart](#you-restart-something), [an update](#you-update), [another password, certificate or key](#you-change-a-password-a-certificate-or-a-key), [a backup or a restore](#you-back-up-or-restore).

**You want to know how it works:** [the parts](#the-parts), [what happens when one stops](#what-happens-when-one-part-stops), [what to watch](#what-to-watch), [sizes](#2-sizes), [fixed limits](#what-no-size-changes), [what to expect](#3-what-to-expect).

**To look something up:** the [reference](OPERATIONS-REFERENCE-GUIDE.md) has every [limit](OPERATIONS-REFERENCE-GUIDE.md#limits), every [answer](OPERATIONS-REFERENCE-GUIDE.md#codes-in-an-answer), every [setting](OPERATIONS-REFERENCE-GUIDE.md#settings), every [line of the log](OPERATIONS-REFERENCE-GUIDE.md#lines-in-the-log) and every [time](OPERATIONS-REFERENCE-GUIDE.md#times).

**How to read it:**

- **A number is a measurement and no promise.** "Measured" names what was tried, mostly on a test computer with four processors and a development server of Temporal. "Calculated" and "simulated" were never seen in operation. "Not measured" means that nobody knows.
- **The text describes the shared mode,** in which the platform keeps its data in PostgreSQL. The [local mode](../platform/apps/server/README.md#what-local-mode-does-not-promise), one server with files of its own and no recovery Worker, is for trying out on one computer.
- **Each rule is owned by another document,** which the links name and which has the reasons and the details.

## 1. What runs, and what each part holds

### The parts

An **instance** is one run of a process model, for example one order. A **step** is one box of the model that the instance has reached. These parts carry instances:

| Part | What it does | What it holds | How many |
|---|---|---|---|
| **Platform server** | Serves the web pages and the HTTP interface for programs | Nothing that is lost with it | One or more, all equal |
| **Recovery Worker** | Reads from the engine what the lists show, and sends again what got no answer | Nothing that is lost with it | One; a second one beside it where it must not fail |
| **Engine Worker** | Calculates the steps of all instances, and runs their Scripts (pieces of JavaScript in the model) in up to four processes of its own | Instances in memory, as copies that it can rebuild | One or more, all equal |
| **Your handlers** | Do the work of service steps, such as charging a card. They run in programs of your own ([how](../packages/effect-handlers/README.md)) | What you build into them | At least one program for each kind of service step |
| **Temporal** | A server of its own that keeps every running instance, its timers and its waiting work, and hands the work to the Workers | In its database: every running instance, every deployed version that the engine has, the record of who waits for which Message. In a second store, often a database of its own: its list of Workflows | As you run it |
| **The platform's database** (PostgreSQL 18) | Keeps what people and programs see | Files of the deployed versions, tasks and who holds them, histories, who did what, starts and Messages that were sent | One |

A **Workflow** is what Temporal calls one thing that it keeps running. Each instance is a Workflow. The engine has a few more for itself. One of them takes every Message, every Signal and every start by a timer or a Message, one after another, and notes every new deployment. It is called **the entrance** here. There is one for the whole installation. In Temporal it is the Workflow `runPopulationIngress`; codes, settings and logs call it the ingress or the population.

Losing Temporal's database is the end of all running instances. Losing the platform's loses the names, the histories and the records, while the instances go on.

The [evaluation distribution](../README.md#evaluate-the-current-kernel) starts all parts with Docker Compose on one computer. It has fixed passwords and a development server of Temporal. It is for trying out, never for real use.

### What happens when one part stops

| Stopped | Goes on | Goes on by itself once it is back | Somebody has to do it again |
|---|---|---|---|
| All platform servers | Instances, timers, services, Scripts, the recovery Worker | What a server had stored: starts, completed tasks, operators' actions | Every request without an answer, under its identifier |
| All recovery Workers | Starts, tasks, Messages, Signals, deployments, the instances themselves | The lists, which grow old meanwhile and show no new task. Every Retry, every release of a held step and **every cancellation**, which are stored and not sent. Starts and completed tasks without an answer | Nothing, unless the outage lasts longer than Temporal keeps ended instances. Then histories lack steps for good |
| All engine Workers | The pages, with their last state. Calls that are under way in your handlers | Every instance. Timers inside instances fire late. Starts that were sent meanwhile, planned ones included, go out late | **Every Message and every Signal that got 503 or no answer: its sender sends the same again, under the same identifier.** Nobody else can, since the platform does not keep the values. Tasks, Retries and deployments that got 503 were not stored: do them again. Of the dates of a process timer that passed, only the oldest starts an instance |
| Temporal, or its database | The pages, with their last state | As with all engine Workers, as long as its database is kept | The same. Besides, a start planned for a date is `missed` if Temporal comes back more than a minute after the date |
| Your handlers | Everything else | The service steps they serve | Nothing |
| The platform's database | The instances, their timers, services and Scripts | The pages and all that was stored | Every request that got an error, under its identifier |

### Starting and stopping

- **Before the very first start** choose what can never be changed: [Temporal's history shards](#the-two-databases).
- **Start** PostgreSQL, then Temporal, the engine Workers, the recovery Workers and the servers. A server and a recovery Worker end at once if the database or Temporal does not answer as they start, or if the database was made by another release (a delivered version of the product). Let Compose, Kubernetes or a service manager start them again until it works.
- **Stop** in the other order. First stop the programs that send starts and Messages.
- **Give each part time to end:** a recovery Worker 35 seconds, a server as long as its requests may take and 5 more (35 in all), an engine Worker 8 seconds for its Scripts. Docker ends a container after 10 seconds unless you set `stop_grace_period`, and Kubernetes after 30 unless you set `terminationGracePeriodSeconds`. Compose here sets 45 for the server and 40 for the recovery Worker. What is cut off is not lost, but can wait some minutes longer for its repeat.
- **Both Workers need an init process as the first process of their container** (`init: true` with Compose). Without one a Worker that hangs cannot end itself.

### What to watch

**The product sends no alarm of its own,** no mail and no call. Somebody has to look at the page Operations → Incidents, or a program of yours asks for the same:

| A program asks | Call somebody if |
|---|---|
| `GET /api/v1/failing-instances` | `engine.ingress.stands` or `engine.parts` is not empty: Messages and new starts stand still. `engine.ingress.known` is `false` for some minutes: no engine Worker answers. `engine.ingress.waiting` nears its `limit`. `instances` has entries although no engine Worker was restarted |
| `GET /api/v1/incidents` | `incidents`, `heldSteps`, `untakenSteps` or `unsupportedIncidents` has entries that it had not before. `aged` is there for some minutes: the lists are old |
| `GET /api/v1/stopped-instances` | `count` has grown |
| `GET /api/v1/engine-population`, `/api/v1/unknown-instances`, `/api/v1/history-losses` | They name the engine, missing instances and incomplete histories, as [the page does](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md) |

Such a program [signs in at the gateway](SIGN-IN-GUIDE.md) under a name of its own, which needs the operations group (the people in the group that `PLATFORM_OPERATIONS_GROUP_ID` names). **With it the program may also cancel and repair.** There is no right that only reads, so let the gateway admit nothing but `GET` for this name. Once a minute is enough.

| To know whether it lives, ask | It tells | It does not tell |
|---|---|---|
| Server, `GET /readyz` | 200 if the platform's database answers, otherwise 503 | Whether Temporal or an engine Worker runs |
| Engine Worker, `GET /healthz` on its own port | That its program runs | Whether it reaches Temporal |
| Engine Worker, `GET /readyz` on the same port | Also that it reaches its place at Temporal and can run Scripts | Whether instances are slow |
| Recovery Worker, the file named by `PLATFORM_RECOVERY_WORKER_HEALTH_FILE` | It is there once the start succeeded, and names each kind of work that cannot go on | That the Worker hangs: then it goes on saying that all is well |

The logs of the server and the recovery Worker have one JSON line for each failure, the same one at most every five minutes, and every five minutes what the recovery Worker did ([all lines](OPERATIONS-REFERENCE-GUIDE.md#lines-in-the-log)). No line quotes a value of a process. Watch the size of both databases and the free disk too.

**With Kubernetes:**

| Part | Restart it by (liveness) | Ready by (readiness) |
|---|---|---|
| Engine Worker | `/healthz`, never `/readyz`, which would restart healthy Workers at each outage of Temporal. Its port listens inside the container only, so use [a command there](ARCHITECTURE.md#an-engine-worker-that-hangs) | `/readyz`, in the same way |
| Server | `/`. Without a web build in the server (`PLATFORM_WEB_ASSET_DIRECTORY`) nothing is served there: then `/readyz` with more failures allowed than your database needs for a restart. **There is no `/healthz`** ([more](../platform/apps/server/README.md#who-watches-the-server)) | `/readyz` |
| Recovery Worker | Nothing. It ends itself when it hangs, if the container has an init process | The file is there and empty |

**Each part writes at its start which release it is:** server, recovery Worker and engine Worker have a line `{"event":"starting","program":"server","revision":"…"}` in their logs. The revision is the commit that the image was built from, the same as in the image's label `org.opencontainers.image.revision`. All parts must have the same one. `null` means that the image was built without saying from which commit, as on a computer of your own; then `docker compose images` tells at least which image runs. The page About names the version of the web pages alone.

## 2. Sizes

The whole installation was never measured under a real load for days. What follows is what was measured or calculated of each part.

**First see whether your load was ever tried.** Instances open at once are the starts a minute × 1,440 × the days that one lasts: 200 a minute for three days each are 864,000.

| Your number | Tried or possible up to | Beyond it |
|---|---|---|
| Instances open at once | [10,000 to 21,000](#recovery-worker) | Lists always say that they are old and exports are refused, unless you permit a higher age. With 864,000 a round takes 17 to 35 minutes (calculated) |
| Of these, waiting for a Message or a Signal | 8,192, a fixed limit | Each further one is stopped for good |
| Messages a minute, also those that begin an instance | [130](#messages), far fewer where many wait for one name | Senders get no final answer |
| Starts a minute by hand or by programs | 60 | Never tried |

A larger computer changes little here. Divide the load among [several installations](../platform/apps/postgresql-migrate/README.md#two-versions-side-by-side).

### Engine Worker

**For 3,000 instances that wait for one Message, take `NODE_OPTIONS=--max-old-space-size=6144`, a container of 8 GiB and one whole processor** (calculated, never tried in a container). With two Workers give each the same: if one fails, the other has to hold all. Setting it is [a restart](#you-restart-something). The reasons:

- **One whole processor at least.** All instances of a Worker share one thread, so more than one processor helps only its Scripts and the checks of models. With an eighth of one, [starts and Messages after a restart took far too long](#you-restart-something).
- **Room in memory for all instances that wait for a Message or a Signal of the same name.** For each Message the engine asks every one of them. One that is not in memory is first rebuilt from its history, one after another.

| 3,000 wait for one name, one Worker | A Message took (measured 1 January 2027) |
|---|---|
| Room for 1,082 or 2,282 Workflows | 105 to 141 seconds |
| Room for all | 10 to 13 seconds |
| Room for all, first Message after the Worker started | 111 to 137 seconds |

**How many a Worker keeps** follows from its memory, and its log says it at the start: `This engine Worker keeps up to 1139 Workflows in memory`. 256 of them are the engine's own. Calculated, not observed in a container:

| Memory of the container | Workflows kept |
|---|---|
| 2 GiB | 510 |
| 4 to under 15 GiB | 1,139 |
| 15 GiB and more | 2,339 |
| more than 6 GiB, such as 8, with `NODE_OPTIONS=--max-old-space-size=6144` | 3,539 |

- **More memory alone often changes nothing.** The number in `NODE_OPTIONS` is 1.7 MiB for each Workflow and 100 more: for 3,000 instances and the engine's 256 it is 5,635.
- **The container needs more than that number:** 3,263 small instances took 4.2 GiB. Add 600 MB for the Scripts and a reserve, and more where instances have much data.
- **How many Workers?** Two, so that one can fail. More of them run more Scripts at once, four each, and probably rebuild more instances at once, one each (not measured). **They do not make Messages faster:** all go through the one entrance.
- **The most** that one frontend of a Temporal server takes is 75 engine Workers, and fewer if they serve handlers.
- **On a Temporal server of your own leave `history.maxInFlightUpdates` at 10.** With a higher value Temporal can end an instance, or the entrance itself.

Owner: [the memory of an engine Worker](ARCHITECTURE.md#the-memory-of-an-engine-worker), [Workers of a Namespace](ARCHITECTURE.md#the-connection-to-temporal).

### Recovery Worker

- **Processor and memory: not measured.** Most of its work is done by PostgreSQL, so give the database a processor of its own.
- **One is enough.** A second one that runs beside it goes on when the first fails, but makes the lists older, because both read the same list of Temporal.

| Time that Temporal needs for a page of its list | 0.25 s | 0.46 s | 0.6 s |
|---|---|---|---|
| Open instances with one recovery Worker | 21,000 | 13,000 | 10,000 |
| With two | 12,000 | 9,000 | 7,000 |

Calculated from measured times: how many can be confirmed within the 30 seconds that a list may be old. From half of them on, the lists say now and then that they are old. If that is normal for your load, set `PLATFORM_PROJECTION_MAX_AGE_MS` of the servers higher. [What more instances mean for the lists](#pages-and-lists).

- **It asks the engine up to 160 questions at once** when many instances do not answer. Four Workers together ask 640.

Owner: [the recovery Worker](../platform/apps/recovery-worker/README.md).

### Platform server

It keeps nothing, so run two behind one address and replace them one by one, except in an update. How many people or requests one server bears is not measured.

### The two databases

- **The platform's database only grows.** About 2.5 KB for each input to an instance that passes two steps, so 1.8 GB a year at 200 instances a day with ten inputs each. An instance with a timer every minute takes 1.3 GB a year. A sent Message or Signal takes about 1 KB, and up to 384 KiB if hundreds did not take a Signal. Measure your own growth over some weeks ([numbers](BACKUP-AND-RESTORE-GUIDE.md#how-much-the-database-grows)).
- **Its write-ahead log grows faster,** by 5 to 9 KB for each step.
- **The disk of this log sets the pace.** Whatever is stored counts only once the disk has confirmed it, and everything that enters the action history is stored one after another. So its time for one confirmed write matters more than its size. Measure it before the first real use, and again before you move to a rented or a network disk: `pg_test_fsync -f <a new file on that disk>`, a program that comes with PostgreSQL, prints the time of each write under `fdatasync`.

| Time for one confirmed write | What we saw (trial of 2 January 2027: 450,000 open instances, 80 of them read anew each second, four processors, list storage that is not in a release yet) |
|---|---|
| 0.4 to 0.65 ms | The recovery Workers kept up |
| 2.3 to 2.8 ms | They fell behind although the processors were not full, so the lists grew older and older |

- **Connections that PostgreSQL has to allow:** 16 for each server, which no setting changes, 16 for each recovery Worker (`PLATFORM_POSTGRESQL_MAX_CONNECTIONS`), one for the migration program, and some for you and your backups. Two servers and two recovery Workers need 64 and a reserve. If Temporal uses the same PostgreSQL server, its own come on top.
- **Temporal's database** keeps what runs, and what ended for as long as the **retention period** says, which is how long Temporal keeps an ended Workflow. Set it to at least 30 days, and to at least twice the age of the oldest backup that you would still put back. The 7 days of the evaluation are for trying out. Its growth is not measured.
- **Before the first start of Temporal choose its number of history shards** (`numHistoryShards`). **It can never be changed afterwards:** Temporal ignores a new value. Each shard does one thing at a time in the database, so the number limits all later growth, and too many cost processor time and memory. Another number means another Temporal, and open instances do not move there. Temporal's sample configuration has 512. Our trials used less, and we have not tried 512 ourselves yet. `temporal operator cluster describe --detail` shows the number of a running server.
- **Temporal's list is a shared good.** It takes 10 questions a second for each Namespace (a separate area in one Temporal server) and frontend, and a recovery Worker takes up to 3 of them. Do not point other tools at it every second.

### What no size changes

These are fixed. Apart from the last one no setting changes them ([all limits](OPERATIONS-REFERENCE-GUIDE.md#limits)).

| Limit | What happens there | What you can do |
|---|---|---|
| 4,096 deployments in the life of an installation; an unchanged file counts too | Every further one is refused for good. What is deployed goes on | Deploy only what changed. The answer warns from 3,277 on. Then a [second installation](../platform/apps/postgresql-migrate/README.md#two-versions-side-by-side) |
| 8,192 instances that wait for Messages or Signals, and 65,536 waiting points (one Message or Signal that one instance waits for) | Each further one that comes to such a wait is stopped for good | See [too many instances wait](#too-many-instances-wait) |
| 1,000 receivers of one Signal, fewer with long instance IDs | One sent from outside reaches nobody; one that an instance sends leaves some out | Signals with names of their own for each group |
| 256 inputs that wait at the entrance | The next one is answered `notTaken` | Send the same again |
| 8 unanswered inputs to one instance at the same moment | The next one is refused for the moment | Repeat it |
| 64 KiB for the values of a start, a Message or a task, 256 KiB for all data of an instance | Refused, nothing changes | Keep files elsewhere and hand over a reference |
| 32 service steps of one instance under way at once, 64 timers | Further service steps wait; an input that leads to more timers is refused | Change the model |
| 500 entries in the list of incidents and in that of a person's tasks, 100 in that of the timers | The rest is counted or hinted at | Search, or work off the first ones. For tasks alone there is a setting, `PLATFORM_MAX_WORK_TASKS` |

## 3. What to expect

### What holds for everything that is sent

- **A request is answered within 30 seconds.** After 24 seconds the server says what it knows by then. The work goes on behind it and is not taken back.
- **An open answer is no failure.** `startUndecided`, `undecided` and `notTaken` (status 503) and `indeterminate` (status 202) mean that nobody knows the end yet, or that there was no room. The right reaction is always the same: **send the same again, under the same identifier,** after the 5 seconds that `Retry-After` names, until another answer comes.
- **Whoever sends chooses the identifier.** The web page makes one for each action by itself. A program has to keep it until it has a final answer.
- **Nothing is carried out twice under one identifier,** for as long as the platform's database or Temporal still knows the first one. The platform's database forgets nothing. Only after a restore can both have lost it: see [programs that send again](#you-back-up-or-restore).

| You send again | The same identifier, the same content | The same identifier, other content or another person | A new identifier |
|---|---|---|---|
| A start | The same instance. Nothing new begins | Refused with 409 | **Another instance begins,** always |
| A Message | The first answer, also if it was "nobody received it" | Refused with 409 | A new Message. It can do the same a second time |
| A Signal | The first answer | Refused with 409 | **It reaches everybody who waits by then,** also those who took the first one and wait again, and starts its processes once more |
| A completed task | The first answer | Refused | Refused with 409 `completionUnderway` while the first is open. After that the task is gone |
| A Retry of an incident | The first answer | 409 for other content, 403 for another person | Refused or rejected if the incident was repaired meanwhile. If the step failed again, it is a new incident and a new Retry |
| A cancellation | The first answer | The same as for a Retry | Does no harm. The answer says that the instance is over |
| A planned start | How it stands now. One that was cancelled stays cancelled | Refused with 409 | Refused with 409 as long as the date is taken |
| **A deployment** | **It has no identifier.** Sent again it is another version, counts toward the 4,096, and a fixed date of its timer that has passed starts an instance at once. Look at the list of versions first | | |

Owner: [requests without an answer](BPM-PLATFORM-UI-DESIGN-SPEC.md#requests-without-an-answer-and-second-presses), [all answers](OPERATIONS-REFERENCE-GUIDE.md#codes-in-an-answer).

### Starts

A start by hand or by a program does not stand in the line of Messages and Signals at the entrance.

| | |
|---|---|
| Usual time | 0.1 seconds in the median, 0.5 at most, on a test computer with one start a second (measured 2 January 2027) |
| Longest | The answer comes after 24 seconds at the latest. The start itself has no end: once it is stored, it goes out when the engine takes it, **also days later** |
| Order | None among starts that had to wait |
| Guaranteed | One instance at most for each start identifier |
| Given up | Never by itself. Nobody can withdraw a stored start; cancel the instance once it runs |
| Who may | Everybody who is signed in may start every process |

Owner: [starts](BPM-PLATFORM-HUMAN-WORK-SPEC.md#a-start-whose-outcome-stays-open).

### Messages

A Message goes to one receiver: an instance that waits for its name, or a process that begins with it. They go through the entrance one after another, so the time of one decides how many a minute it takes:

| Instances that wait for the same name | One Message | A minute |
|---|---|---|
| 1 | 0.45 s | 130 |
| 300 | 2 s | 30 |
| 3,000 | 7 s | 9 |
| 8,192 | 20 s | 3 |

Measured once, on 27 December 2026 (the 10 to 13 seconds [above](#engine-worker) are another measurement), with Messages that carry a correlation key and with all instances in memory. Messages sent by their name were not measured.

| | |
|---|---|
| Longest | While a Signal goes to a thousand receivers, two minutes more. While one instance does not answer, ten minutes and more |
| Guaranteed | At most one receiver, once. The first answer stands for the identifier |
| Not kept | A Message that nobody waits for is not stored for later |
| Given up | The platform never sends a Message again by itself, since it does not keep its values. It only asks what became of it. An open one that is as old as the retention period less an hour becomes `mayHaveBeenDelivered` |
| Who may | Everybody signed in may begin a process with one. Only the operations group may reach an instance that waits |

Owner: [Messages sent by their names](BPM-PLATFORM-MESSAGE-INGRESS-SPEC.md#messages-sent-by-their-names).

### Signals

A Signal goes to everybody who waits for its name at that moment, and begins every process that begins with it.

| | |
|---|---|
| Usual time | About 0.1 seconds for each receiver: 9.8 seconds for 100, 30.5 for 300, 116 for 1,000 (measured 2 January 2027) |
| Meanwhile | Every Message, every other Signal and every start by a Timer or a Message waits. Starts by hand, tasks, services, timers inside instances and deployments go on |
| The most | 1,000 receivers. One sent from outside to more reaches nobody. One that an instance sends reaches about 1,000 and leaves the others out |
| Guaranteed | Nobody gets it twice under one identifier |
| Not guaranteed | That everybody takes it: one whose next step fails stays where it was. One that comes to the step at that very moment can be missed |
| An instance that does not answer | One sent from outside is refused with 409 `instanceSilent`, and nobody gets it. One that an instance sends passes over whoever gave no answer for ten minutes |
| Not kept | For whoever comes to wait later |
| Who may | The operations group |

Owner: [Signals sent by their names](BPM-PLATFORM-MESSAGE-INGRESS-SPEC.md#signals-sent-by-their-names).

### Tasks

- **Who sees a task:** the members of its group. Once somebody claims it, only that person, and operators under Operations → Claimed tasks. A task for which the model names no group goes to the operations group.
- **Completing one** asks the engine first whether the task is still open. If that gets no answer, nothing is stored. Otherwise the completion is stored, and [sent until it is decided](#a-completed-task-without-an-answer).
- **A claim has no end,** also when its holder is ill or has left.
- Owner: [tasks](BPM-PLATFORM-HUMAN-WORK-SPEC.md#who-holds-a-task-and-how-an-operator-frees-it).

### Timers and planned starts

| | A timer inside an instance | The timer of a process, which starts instances | A start that somebody planned for a date |
|---|---|---|---|
| On time | Yes, while an engine Worker runs | Yes, while the entrance is free | Yes, while the entrance is free |
| After an outage | Fires late. A repeating one makes up each missed date, about one a second (measured) | The oldest missed date begins one instance. All others are skipped and shown as dates without an instance | If Temporal was away at the date and comes back more than 60 seconds later, it is `missed` and starts nothing. If only the engine Workers were away, it starts late |
| Stop it | Cancel the instance | Hold it under Operations → Timers. Dates that pass meanwhile are not made up | Cancel it before its date. If the date wins the race, the answer is 409 and the instance runs |

- A repeating timer of each minute needs about 24 minutes to make up a day. One of each second never catches up.
- **Dates count in UTC.** An hour in a cron expression is an hour in UTC, and a day is 24 hours also when the clocks change.
- The timer of a process that is deployed for the first time is active at once, unless `PLATFORM_TIMER_START_DEFAULT` is `held` or the deployment says so.
- Owner: [timers and planned starts](BPM-PLATFORM-DEFINITION-SCHEDULING-SPEC.md#timers-that-start-instances-by-themselves).

### Service steps

A service step calls a handler, which is your program. A step has three runs, unless the model sets other repeats.

| What the handler does | What follows | When somebody is told |
|---|---|---|
| Answers | The step ends | |
| Reports a technical failure | This run is over, and the next one follows at once. After the last there is an incident (a held step under the profile `bpmn-2.0.2`, the set of rules that a version can be deployed under) | After three calls |
| Throws an error | It is called again, after 1, 2, 4 and 8 seconds. The fifth error ends the run, as above | After 15 calls: about 45 seconds and the time of the calls |
| Reports a business failure | The path for errors that the model has. **If the model has none, this path of the instance ends without a word** (under `bpmn-2.0.2` the whole instance ends) | **Never** |
| Gives no answer in time (30 seconds unless the handler sets another time, a day at most) | **It is called again, without an end.** That is no error and never becomes an incident | After five such calls, about three minutes, or after an hour: Incidents, "Steps waiting for a Worker or a service" |
| Dies or hangs during the call | Called again about a minute after the last sign of life, without an end | After five such calls, about five and a half minutes, at the same place |
| Is not running | The step waits without an end | After five minutes, at the same place |
| Gives an answer that the engine cannot use | The step is held | At once: Incidents, "Held steps" |

- **A service can be called more than once for the same work,** so it has to recognise a repeat. **The technical key that the handler gets does not do that.** It is the same only within one run: the second and the third run have another one, and so has a Retry.
- **Give the service a reference that names this one payment,** and not only the order, for which a deposit and a remainder may be paid. The service has to remember it for as long as an incident may stay open.
- One instance has 32 service steps under way at most. Silent ones give their place to others after an hour.
- Owner: [writing a handler](../packages/effect-handlers/README.md#writing-a-handler), [services that never answer](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#a-service-that-never-answers).

### Scripts

- **A Script runs in the engine Worker,** four at a time for each Worker, each with up to 64 MB of memory. Others wait for a free place.
- **A run fails** if the Script throws an error, needs too much memory or reaches its time limit, which is 5 seconds in the evaluation distribution and 55 at most. The next run follows at once. After three runs in all, unless the model sets other repeats, there is an incident.
- **Every run has the same Script and the same values,** also that of a Retry. Another one helps only if the computer was overloaded or short of memory. Otherwise correct the model and deploy it.
- **If its Worker is killed,** the Script is run again after a minute at the latest, and no run is used up. If its process is ended from outside three times in one run, for example because the container has too little memory, that run fails.
- Owner: [the processes of Scripts](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#the-processes-of-scripts).

### Retry, release and cancellation

Three actions of the operations group. **Retry** gives a failed step one more run, with the values that it was first given; that is up to five calls of a handler that throws errors. **Release** gives a held step one more attempt. **Cancel Process** ends an instance with everything it called.

- **The first answer is nearly always "not known yet".** The platform stores the action, and the recovery Worker sends it until it has an end, with pauses of a minute at most. 200 at once were through after about 4 seconds (measured with a stand-in for the engine). Only an action whose stored record is damaged is given up.
- **A cancellation cannot be taken back.** Without an answer it still goes out later. Chosen on the page of the instance, it ends the instance even if somebody has repaired it meanwhile. Chosen at an incident, it is refused once that step was repaired.
- **After a cancellation of either kind every later Retry and release is refused** [until it has an end](#a-retry-while-a-cancellation-is-open).
- **At most three Retries and releases of one instance are under way at once.** Others wait. Cancellations never wait.

### Pages and lists

The page reads its list again every 5 seconds. What the list shows is what the recovery Worker read last. **How soon that is depends on who did it:**

| What happened | It shows after |
|---|---|
| Somebody did it here: started, completed a task, chose Retry or Cancel Process | About half a second. Measured on 2 January 2027 with 100,000 open instances in PostgreSQL and a stand-in for the engine: 95 of 100 within 0.5 seconds, the longest 1.2 |
| The engine began an instance, by a timer, a Signal or a Message of another instance | About half a minute |
| A service answered, or a Script ended | 20 seconds or less, up to a minute where more than 1,600 steps are under way |
| **The engine went on by itself otherwise:** a timer fired, a Message came, a program reached it past the platform, somebody ended it in Temporal | When the recovery Worker's round through **all** running instances comes to it. That takes longer the more there are |

| Running instances | One round takes | So such a step shows on average after |
|---|---|---|
| 5,000 | 13 to 15 seconds | 7 seconds |
| 50,000 | 1 to 2 minutes | half a minute to a minute |
| 450,000 | 9 to 20 minutes | 5 to 10 minutes |

**Calculated, not measured,** for a Temporal that needs 0.25 to 0.6 seconds for a page of its list. The recovery Worker reads 500 instances a page, three pages a second at most, and then rests for as long as Temporal needed for all pages. With few instances it rests longer. So with many a round is `instances / 500 × (the time from page to page + Temporal's time for a page)`, where the time from page to page is a third of a second, or Temporal's own if that is longer. More recovery Workers make it no faster.

- **A list that says it is old** tells how many instances were read some time ago, but not which ones.
- Owner: [how the open instances are read](BPM-PLATFORM-SHARED-PERSISTENCE-AND-PROJECTION-PROPOSAL.md#readings-of-the-open-instances).

## 4. Situations

The [three rules](#operating-the-product) hold in all of them.

### Starts and deployments

#### A start without a certain answer

- **You see:** 503 `startUndecided`, or the page names a start whose outcome it does not know.
- **It means:** the start is stored, and the engine has not confirmed it within 24 seconds. The instance may run.
- **By itself:** the recovery Worker asks the engine again. The web page repeats its request a few times.
- **Do:** check that Temporal and an engine Worker run. Have the same request sent again, with the same start ID and the same values. That settles nearly every case. If it stays open, [this guide](../platform/apps/server/README.md#a-start-whose-outcome-stays-unknown) leads from the start ID to the instance in Temporal and says when a new start is safe.

| Another answer of a start | It means | Do |
|---|---|---|
| 503 `startFailing` | The engine has the instance, and one of its first steps failed at least five times in a row | Look into the log of the engine Worker |
| 503 `operatorNeeded`, without `Retry-After` | Nothing goes on before you act. Mostly the engine at this address is gone or belongs to another release | Do what its text says. A start that is stored then goes out by itself, so begin no new one |
| 422 `refused` | There is no instance and never was | Correct the values or the model, then start under a new ID. Right after an update, look whether an engine Worker is older than the server |

#### A start that goes out late

- **You see:** instances that nobody asked for now, often after an outage or after a version came into use.
- **It means:** these starts were stored while the engine could not take them. They go out together, in no order, even days later. Nobody can withdraw one before it goes out.
- **Do:** compare them with what is still wanted, and end the others with Cancel Process. Where the order matters, let later starts wait until the earlier instances run.

#### A process must not start any more

No switch stops one process. Go in this order:

1. **If it does harm through a service, stop that handler at once.** Its steps then wait, also those of other processes, and nothing is lost. Calls under way still end.
2. **Close every way in.** The list of instances says who started each, or that a date, a timer, a Signal or a Message did:

| It begins by | Stop it |
|---|---|
| A timer of the process | Operations → Timers: hold it |
| A planned start | Cancel each one |
| A Message sent by its name, or a Signal | Deploy a version whose process does not begin with it. Only the newest version is begun by either |
| A Message sent to one version, also an old one | Only at the gateway: refuse `PUT` to `/api/v1/message-start-publications/…`, which stops such Messages for every process |
| People and programs, which name the process and a version | Not in the product: everybody signed in may start every version, old ones too. Let the gateway refuse `PUT` to `/api/v1/definitions/PROCESS/versions/…/starts/…`, or tell everybody |
| Another process that calls it | Stop that one too. It goes on calling the version that it was deployed with |

3. **End what runs** with Cancel Process, one instance at a time, or by [a program](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#cancelling-an-instance). What services did stays done.
4. **Look again after some minutes,** since stored starts still go out. Then start the handler again.

#### A deployment is refused or waits

| Answer | It means | Do |
|---|---|---|
| 503 `engineVersionsUnavailable` | The engine did not say within 5 seconds which versions it has. Nothing is stored | See that Temporal and an engine Worker run, then deploy again |
| No answer at all | It may be stored | Look at the list of versions before you deploy again |
| 409 `versionPending` | The version is stored, and the engine has not taken it yet. No start of it succeeds, and later versions of the process wait behind it | Nothing at first: it is asked for again by itself, at least every five minutes. If it stays, the log and the page of the version say why |
| 409 `engineDeploymentsFull` | 4,096 deployments are used up, for good | Set up a [second installation](../platform/apps/postgresql-migrate/README.md#two-versions-side-by-side) for new versions. What is deployed goes on |
| 422 with reasons | The model is refused, or could not be checked within 10 seconds | Give the reasons to the author of the model |

### Messages and Signals

#### A Message or Signal without an answer

- **You see:** a program gets 503 with `undecided` or `notTaken`, or the page says "Not decided yet" or "Not taken yet".
- **It means:** the entrance is busy, or there is no engine Worker, or an instance does not answer. `undecided`: nobody knows yet. `notTaken`: there was no room, and nothing happened.
- **By itself:** the platform only asks what became of it, at least every hour. **It never sends it again.**
- **Do:** let the sender send the same again under the same identifier. Look whether [Messages and new starts stand still](#messages-and-new-starts-stand-still). If not, it is load: [hundreds of instances wait for one Message](#hundreds-of-instances-wait-for-one-message).

| Another answer | Do |
|---|---|
| `operatorNeeded` | The sender got a code. Look it up among the [answers](OPERATIONS-REFERENCE-GUIDE.md#codes-in-an-answer), remove the cause, then let the same be sent again |
| 409 `instanceSilent` | An instance that could be meant [does not answer](#one-instance-does-not-answer). Once it does, send the Message or the Signal **under a new identifier**, since the old one keeps this answer |
| `mayHaveBeenDelivered` | Nobody can find out any more. Look at the instance. Only if it still waits is a new Message right. Before you send a payment again, look at the books |

- **Very rarely** an instance has received a Message although the answer was `instanceFull` or `instanceSilent`. So look at the instance before a payment is sent under a new identifier.

#### A Message that nobody takes

- **You see:** 409 with `noReceiver`, `severalReceivers` or `noLongerWaiting`. Nothing changed.
- **It means:** nobody waited at that moment for this name with these values, several did, or the one that matched had just gone on. The Message is not kept for later.
- **Do:** compare the name with the model, and the key and the values with the instance. If the instance comes to that step only later, send the Message then. With several receivers, give something that only one has: its business key (the number of its business case, such as the order), its instance ID or a value.
- **Under a new identifier,** since the old one keeps its answer for ever, also when somebody waits by then.
- **A model under the profile `bpmn-2.0.2`** never receives a Message or a Signal by its name. Its Messages are sent on the page of its version, or by [the route for it](BPM-PLATFORM-MESSAGE-INGRESS-SPEC.md#correlated-messages-of-a-version).

#### Hundreds of instances wait for one Message

The engine asks every instance that waits for the name, one Message after another ([times](#messages)).

- **You see:** Messages take seconds and then minutes, and senders get `undecided`. Nothing is lost: each Message that is sent again gets its turn.
- **Do, in this order:**
  1. Compare the number of waiting instances with the number of Workflows that the engine Worker keeps, which [its log says at the start](#engine-worker). If it does not hold all of them, give it more memory **and** raise `NODE_OPTIONS`.
  2. Restart engine Workers only when few Messages come.
  3. Have models wait for Messages with names of their own, for example one for each kind of order or region.
  4. Have senders keep to the pace: one after another, and the same again after `undecided`.
- **What does not help:** more engine Workers, as far as is known; a business key in the Message; sending faster.

#### A Signal goes to many

- **You see:** for up to two minutes [Messages and other Signals wait](#signals). The sender of the Signal gets `undecided` several times.
- **By itself:** the Signal goes on, also when its sender gives up or a server ends. What waited follows after it.
- **Do:** send it when few Messages come. Let its sender repeat the same request until the answer is 200, and read the numbers in it.
- **More than 1,000 would receive it** (422 `tooManyReceivers`): nobody got it, and nobody can send it until fewer wait. Nothing tells beforehand how many wait. With instance IDs of 200 bytes the limit is about 620. Let models wait for Signals of their own names, one for each group.

#### A Signal did not reach everybody

- **You see:** an answer with `failed` or `cutShort`, or one of two sections on the page Incidents, for Signals that instances sent.
- **It means:** some receivers failed at their next step and stand where they stood. With `cutShort`, or under "Signals that did not reach everybody", others were left out, and nobody knows how many.
- **By itself:** nothing. No Signal is sent a second time. The page keeps the newest eight of each kind and shows them for 30 days.
- **Do:** open the instances that failed. Correct the cause or end them. **Only then** send a new Signal if others were left out: those who failed come first each time, and where they are many the Signal ends at the same place again. A new one also reaches whoever took the first and waits again, and begins its processes once more.

#### Messages and new starts stand still

- **You see:** this heading on the page Incidents. Messages, Signals, starts by timers and deployments get no answer. So may starts and completed tasks after which an instance waits for another Message.
- **It means:** something holds [the entrance](#the-parts), through which all of these go. The section begins with one of these sentences, and says since when:

| The section says | By itself | Do |
|---|---|---|
| The engine waits for an instance that does not answer | It gives the instance up after ten minutes or more, and then goes on | Wait first, mostly after a restart. If the same instance alone stands there after an hour, follow [the guide](BACKUP-AND-RESTORE-GUIDE.md#if-the-engine-waits-for-one-instance-without-an-end) |
| The engine began an instance that does not confirm its start | It asks again about every two minutes, **without an end** | Act at once. In Temporal, the pending activity `startPopulation` of `runPopulationIngress` has the Workflow ID in its last heartbeat. Read [the log about it](#one-instance-does-not-answer). Unless that says to wait, give the ID and the log to the maintainers. **Neither terminate it nor go back to another release on your own** |
| The engine handed something to an instance that does not confirm it | The same | Act at once, with [the same table](#one-instance-does-not-answer) |
| What the engine does now, or a new deployment, has taken more than 15 minutes | It goes on once what it waits for answers | Look in Temporal at the pending activity of `runPopulationIngress`, which names the Workflow that does not answer |
| Temporal refuses a call that the engine needs, or somebody failed it there | It tries again every minute | Read the cause at the same place. Never complete that activity by hand |
| Something the engine keeps its records in was ended or deleted in Temporal | Nothing | Reset that one Workflow to its last Workflow Task, without leaving out Updates, while Temporal still keeps it. The section says how |
| What takes them in the engine has ended, or was never set up | Nothing, for good | Before the first version is deployed, create it with the engine Worker's command `create-population`, and where one has ended, on another Task Queue. After that make no new engine: see [there](#temporal-was-emptied-or-another-one-answers) |
| The engine fails at its own steps | It tries again every ten minutes at the latest | The log of the engine Worker says why. Mostly another release runs than before: go back to the one before |
| Whether Messages and new starts go on is not known | It is asked again all the time | No engine Worker answers: see [an engine Worker stopped or died](#an-engine-worker-stopped-or-died) |

### Instances and their steps

#### An incident

- **You see:** an entry under Incidents → Current incidents, with the step and, for a Script, the reason.
- **It means:** the step failed as often as the model lets it. The instance waits there. Its other paths go on.
- **By itself:** nothing, for ever.
- **Do** (for hundreds at once see [below](#many-incidents-after-an-outage)):
  1. **Find out whether the failed call did its work,** in the service itself. An error or a time-out does not prove that it did not. The text of the error stands in the log of your handler or of the engine Worker, never on the page.
  2. Did it, and the service [does not recognise a repeat](#service-steps)? Then do not choose Retry, which calls it again under another key. End the instance and finish this one case by hand. That ends all its other open paths too, and if the step is in a called instance, the one that called it.
  3. Otherwise remove the cause, for example the service that was away, and choose Retry. The step gets one more run, with the values that it was first given.
  4. If the cause is in the model or in those values, end the instance with Cancel Process, deploy a corrected version and start again.

#### Many incidents after an outage

- **It means:** each failed step stands there by itself. Nothing repeats them when the service is back, and there is no Retry for all.
- **Do not simply retry all.** A Retry calls the service under another key. Behind each incident are often up to 15 calls, and more where calls ran out of time or the model sets more runs. One whose answer alone was lost did its work: a Retry would pay twice. So divide them first:

| Retry these together | Look these up one by one, in the service itself |
|---|---|
| The service recognises a repeat by [a reference of your own](#service-steps) and still remembers it, or the step only reads | The service does not, and a call ran out of its time, lost its connection or got an error back |
| No call reached the service: for each one the handler's log shows that no connection came about, such as "connection refused" | The log lacks a call, or the end of one |

- **Find both so:**
  1. Search the list by the name of the step. It shows 500 at a time; others move up.
  2. Sort the handler's log by instance and step, if it [writes each call and its end](../packages/effect-handlers/README.md#writing-a-handler).
  3. Ask the service about the rest, by your reference.
- **Then** retry one and look in the service, then a few, then the others, as fast as the service can bear. Where the work was done, [end the instance](#an-incident) instead, with everything else that is open in it, and finish the case by hand.
- **A program** can do it [by the same rule](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#many-incidents-after-an-outage).
- **Avoid it:** let the model repeat the step for longer, as with `R5/PT10M` for five runs ten minutes apart, or let the handler wait.

#### A Retry while a cancellation is open

- **You see:** 409 `cancelUnderway` for a Retry or a release. Nothing of it was stored.
- **It means:** somebody cancelled the instance or one of its incidents, and that has no result yet. Who cancels wants the work to stop, so it comes first.
- **By itself:** the recovery Worker sends the cancellation until it has an answer, usually in a moment.
- **Do:** look at the instance a little later. If it ended, there is nothing to retry. If the cancellation was refused and the instance still runs, choose Retry again. If it stays open, see the next section.
- **If its stored record is damaged,** choose Cancel Process on the page of the instance again. That is always taken.
- **A Retry that was stored before the cancellation** is not held back. Either of the two can reach the engine first.

#### A cancellation without a result

- **You see:** "It is not known yet whether the instance is cancelled."
- **It means, in most cases:** the recovery Worker has not sent it yet. It is stored and will be sent.
- **If it lasts longer than a few minutes,** one of these holds: no recovery Worker runs; no engine Worker runs or Temporal is away; the instance [does not answer](#one-instance-does-not-answer); [the entrance stands](#messages-and-new-starts-stand-still).
- **Do:** remove that cause. Nobody has to cancel again. "Ask again" tells how it stands and never cancels twice.
- **"Too many steps are open to end the instance at once":** nothing was changed. Complete some of its tasks, then cancel again.

#### A held step

- **You see:** an entry under Held steps, with its reason.
- **It means:** the step got something that the engine cannot use, for example an answer that is too large or has the wrong form. It is no incident. The other paths of the instance go on.
- **Do:** correct the handler, and the answer that it may have kept for this step. Then allow one more attempt. That calls the handler again with the same key. If the call did its work and only its answer was unusable, a service that [does not recognise a repeat](#service-steps) does it twice: look there first. If the same comes back, the step is held again.
- **Some reasons do not go away by another attempt:** see the next section.

#### An instance that cannot go on

- **You see one of two things.** Somebody completes a task, and the page says that nothing was changed and the task stays open, each time again. Or a step is held, and each further attempt ends as a held step again.
- **It means:** the next step of the model reaches something that the engine cannot carry out, a [limit of the engine](OPERATIONS-REFERENCE-GUIDE.md#limits). Nothing is damaged. The instance stands where it was, and its other paths go on.
- **The code of the limit** stands on no page. For a task it is in the server's log, in the line `completionRefused` with the action ID that the page names. For a held step it is in the engine Worker's log, in the line `a step is held`.
- **By itself:** nothing. Another path of the instance, such as a boundary timer of this step, can still end the wait.
- **Do:**
  1. See whether something can still change what the step meets: other entries in the task, a corrected answer of the handler, or another open task of the instance. No page sets a variable.
  2. **If nothing can, the only way is to end the instance** with Cancel Process, have the model corrected, deploy it and start anew.
- **What is lost then:** everything that the instance and those it called still had to do. Its history stays. Whoever starts anew has to enter its values again. What its services did stays done: make sure that the new instance does not do it a second time.
- **Do not** allow attempt after attempt for a service step: each one calls the service again.

| Three examples, traced in the code | What can be done |
|---|---|
| `instance-end-reruns-outputs`: the last open step of the process has output parameters, and no arrow leads on from it | For a task the page names this reason itself. Other entries help only where they lead to another step. If another path of the instance is still open, complete this step before that path ends. Otherwise end the instance. In the model, draw an End Event behind the step |
| `multiInstance.collectionRemoved`: the list that a loop goes through is gone before its next round | It goes on if another open step of the instance writes the list again. Otherwise end the instance |
| A Script uses `execution`, for example to write into another step | The page names this reason itself. Each attempt runs the same Script, so end the instance |

#### A step waits for a Worker or a service

- **You see:** a line under "Steps waiting for a Worker or a service", with what it waits for, how many steps at least, and the reason.
- **By itself:** each step goes on as soon as a Worker takes it and its service answers. Nothing has to be repeated.

| Reason | Do |
|---|---|
| No Worker took it | Start the program with this handler, or start more of it. For Scripts: all engine Workers are busy with others |
| The service does not answer | Repair the service. The handler is called again without an end, and **an incident never comes** |
| The Workers that take it are lost | Look at that program: one call makes it hang or crash, again and again. Its own log has to say which call began and never ended. Correct the handler. Other steps in the line can be mere neighbours |
| A Script gets no process | The engine Worker lacks memory or may not start processes. Its log says which |

- **If the process must not wait,** only Cancel Process helps an instance that runs already. The service may still have done the work, so look there. For later ones give the step a boundary timer in the model.

#### Steps that are due and wait

- **It means:** an instance has done very much while one of its service steps has not finished, or waits behind earlier dates or Signals of its own. That is no failure.
- **By itself:** it goes on once the named step ends. After a restart of the engine Workers this can take half an hour and more.
- **Do:** see that the named service or Worker runs. Only an instance that repeats a date of the past without an end needs Cancel Process.

#### One instance does not answer

- **You see:** an instance under "Steps the engine fails to carry out", under "Messages refused because an instance did not answer", or named by "Messages and new starts stand still". Its page shows an old state. A Message that it could be waiting for is refused with `instanceSilent`, **also if it was meant for another instance**.
- **It means one of two things.** Mostly it waits to be rebuilt after a restart, which takes its turn. Otherwise the release that runs now cannot go on with it, or a fault of the engine stops it.
- **By itself:** the engine tries each step again, every ten minutes at the latest. For a Message it gives an instance up after ten minutes, and quicker within the hour after that. Only for an instance that was handed a Message or was just begun does the entrance wait without an end.
- **Do: read the log of the engine Worker since its last start, and find the line about this instance.** If the first line of the table stands there for it, that one decides:

| The log says | Was the release changed since the instance began? | Do |
|---|---|---|
| `this release cannot continue it` | Yes, at any time | **Go back,** unless Temporal shows its Workflow as closed. Waiting does not help. Stop all servers, recovery Workers and engine Workers, then start those of the release before, the engine Workers last and never both at once. If the database was changed too, they need [the copy from before](#the-platforms-database-was-put-back), which lacks what was done since. What the present release began can then stand still in its turn |
| The same | No, never | **Terminate** this one Workflow in Temporal, if the instance had confirmed its start. Use Terminate, not Cancel. Its work is lost for good. If the page then names another instance, stop and ask the maintainers |
| `ran out while others were rebuilt` | | **Wait.** With a thousand long instances that takes an hour or more (calculated). After an hour: go back as above if the release was changed, otherwise ask the maintainers |
| `An instance takes longer to be rebuilt from its history than its Workflow Task may last` | | **Wait:** it usually comes through after some minutes. Only if the same one is named again and again for hours, terminate it as above, if it had confirmed its start. Its work is lost for good |
| `an instance does not say which Signals it threw` | | Nothing. If the page names this instance alone after an hour, follow [the guide](BACKUP-AND-RESTORE-GUIDE.md#if-the-engine-waits-for-one-instance-without-an-end) |
| `the step failed`, or another error | | Terminate nothing. Ask the maintainers |
| Nothing about it | | Wait. After an hour ask the maintainers |

- **Do not** send its Message again under a new identifier while nobody knows whether it was taken. Do not begin another instance in place of one that does not confirm its start, and never terminate that one. Cancel Process gets no answer either, until the instance answers.
- Owner: [an instance that does not answer](../platform/apps/server/README.md#an-instance-that-does-not-answer), also for how to find its Workflow.

#### The engine stopped an instance

- **You see:** it under "Stopped Process instances". Its tasks are gone from all lists.
- **It means:** it came to wait for a Message or a Signal, and the engine had no room to note it, or somebody ended it in Temporal. The section says which.
- **By itself:** nothing. It can never be resumed.
- **Do:** open it, see how far it came, and start the work again. Tell whoever had a task of it, since nobody else does. If there was no room, first [make room](#too-many-instances-wait).

#### Too many instances wait

- **Do first:** end instances that are not needed any more, since only an instance that ends surely makes room. Start nothing that will wait.
- **You see:** a warning on the page Incidents from 80 percent of [the limit](#what-no-size-changes) on. An open task counts too if a Message or a Signal can interrupt it.
- **It means:** at the limit the engine stops each further one for good, also old ones that come to their next wait.
- **Later:** no setting raises the limit. Fewer instances must wait at once, or [a second installation](../platform/apps/postgresql-migrate/README.md#two-versions-side-by-side) has to take a part.

#### A Workflow was ended by hand

| Its type in Temporal | It was | Do |
|---|---|---|
| `runProcess` | An instance | [Start its work again](#the-engine-stopped-an-instance) |
| `runRegistryShard` or `runKeyShard` | Records of the engine | **At once,** while Temporal still keeps it: [reset it](#messages-and-new-starts-stand-still) as the page Incidents says |
| `runPopulationIngress` | The entrance | Only [putting back everything](#you-back-up-or-restore) helps. Until then instances go on that need no Message and no Signal |
| Another one | | Ask the maintainers, with its type and ID |

### Tasks that do not go on

#### Something should show and does not

- **You see:** a task, an incident or the end of an instance is missing in a list, and no list says that something is wrong.
- **It means, mostly:** the engine went on by itself, and the recovery Worker has not come to this instance yet. What a timer, a Message or another program moved shows only with the next round through all running instances: after seconds with few, and **after up to twenty minutes with very many** ([times](#pages-and-lists)).
- **By itself:** it appears.
- **Do:** open the page of the instance. If its state is older than about 15 seconds, this alone has the instance read before its turn, and the lists follow. If the instance itself has not come to the step, look there for what it waits for.
- **If it does not appear within the time of one round:** see [a list is old or incomplete](#a-list-is-old-or-incomplete). A task can also be missing because [somebody has claimed it](#a-task-in-the-hands-of-somebody-who-is-away), because the person is not in its group, or because [it cannot be shown](#a-task-that-nobody-can-do-here).

#### A claimed task is gone

- **Look first at Operations → Claimed tasks.** If it stands there, the person is signed in under another name, which `GET /api/v1/me` shows.
- **Otherwise open its instance.** Its tab Operator history says who completed the task, or gave it back to the group. If nobody did, a timer, a Message or a cancellation took it away, or [the engine stopped the instance](#the-engine-stopped-an-instance).
- **After a restore** claims since the backup are lost: claim it again.

#### A completed task without an answer

- **You see:** the page says that the end is still open, or a program gets 202 `indeterminate`. The task may still be in the list.
- **It means:** the completion is stored, and the engine has not confirmed it.
- **By itself:** the recovery Worker sends it again after about a minute, and goes on until it is decided.
- **Do:** press "Ask again", or wait. (If the answer is that the engine refused it, and that again and again, see [an instance that cannot go on](#an-instance-that-cannot-go-on).) While it is open, the claim stays, nobody can free the task, and a second completion gets 409 `completionUnderway`. In the history of the instance, a record with the action ID of the completion proves that it counts.
- **503 `workSnapshotUnavailable` is something else:** the instance could not be read, and nothing was stored or changed. Try again.

#### A task in the hands of somebody who is away

- **You see:** it nowhere but in Operations → Claimed tasks, with the person's name.
- **Do:** free it there. It goes back to its group. What its holder typed and did not send stands only on that person's open page. There it can be sent after the task was claimed again, as long as nobody else has it. A task that the model gives to one person by name becomes a task of its group, and that person cannot get it back unless they belong to the group.
- **When a colleague has left,** do the same for each task with that name, and [close the access at the gateway](#people-who-are-not-admitted). Nothing frees such a task by itself.

#### A task that nobody can do here

- **You see:** "Open tasks that cannot be shown here", for operators only.
- **It means:** the model asks for something that the platform does not offer, such as candidate users, several groups, a form key or several form fields. Neither a person nor a program can claim or complete it. The instance waits.
- **Do:** see in the model whether the step can end by itself, as by a boundary timer. If not, end the instance with Cancel Process, [which loses its work](#an-instance-that-cannot-go-on). Have the model changed, or every later instance waits there too. For an incident that cannot be shown there is only Cancel Process, too. Right after an update, an entry "for one person" goes by itself.

### Timers that start nothing

#### A date passed and nothing began

- **Look at Operations → Timers** for the timer of a process, and at the page of the version for a start that somebody planned.

| You see | It means | Do |
|---|---|---|
| The timer is held | Somebody held it, or the setting of the installation does for new processes. Dates meanwhile are not made up | Release it. It goes on with its next date. Start by hand what is still needed |
| "The engine has not confirmed it" | The order is stored and not taken yet. A held timer can still start an instance | See that Temporal and an engine Worker run. The order is repeated by itself |
| Dates without an instance | The start was refused, skipped after an outage, or its answer was lost | Start by hand what is still needed, then "Mark as done". For a lost answer look first whether the instance exists |
| A planned start is `missed` | Temporal was away at the date and came back more than a minute later | Plan it again or start by hand |
| "Outcome no longer known" | Nothing that Temporal still keeps tells whether it began | Search the instances of that time. Then "Remove from the list" |
| "Not confirmed" | The start in Temporal is not as it was stored | [What to do](BPM-PLATFORM-DEFINITION-SCHEDULING-SPEC.md#not-as-stored) |

- **A timer starts something that it should not:** [stop the process](#a-process-must-not-start-any-more).

### Pages and people

#### A list is old or incomplete

- **"… open Process instances were read some time ago", or "Nothing has been read from the engine since":** what stands there can be older than 30 seconds. The list does not say which entries. Everything can still be opened and done. Exports are refused. With [very many instances](#pages-and-lists) this comes and goes and is no fault. Otherwise it goes once the recovery Worker reads again, after an outage within five minutes. If it lasts longer, look at [the recovery Worker](#the-recovery-worker-stopped-hangs-or-is-too-small), then at the engine Workers, then at Temporal.
- **"This list is incomplete":** it names the instances that could not be read, and why. Those that give no answer: [one instance does not answer](#one-instance-does-not-answer). Those that Temporal does not know: [see there](#instances-that-temporal-does-not-know). Those whose record cannot be read: [damaged entries](#histories-lack-steps-or-entries-are-damaged).
- **The lists of tasks and incidents are not there at all** (503): nothing was ever read. After the first start that passes within seconds. Otherwise the recovery Worker does not run.

Owner: [how old a list is](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#how-old-a-list-is).

#### A page that is older than the server

- **You see:** "The platform was updated." The page was loaded before the update. It never reloads by itself, because that would lose what was typed.
- **Do:** copy what you need, then reload. If a start or a Message had no answer, send the same values again in the same tab: the page remembers its identifier.

#### People who are not admitted

- **You see:** one of these sentences in the page, and a line with the family `signIn` in the server's log.

| The page says | Mostly it means |
|---|---|
| Your sign-in has ended. What you entered is still here | The person signs in again in a second tab, then goes on. If it comes back at once, the gateway (the program in front of the server that signs people in) sends no secret or a wrong one |
| The platform was not told who you are, or your groups, in a form that can be read | The gateway sends no name, or its header for the groups is missing or has another form |
| Somebody else is signed in now | The page sends nothing any more, so that nothing is done under the wrong name. Reload it, or sign in as before |
| The request comes from another address, at each change | `PLATFORM_PUBLIC_ORIGIN` is not the address in the browser |

- **A person sees less than expected:** open `GET /api/v1/me` in the same browser. It shows the name and the groups that arrived. Deploying, repairing, cancelling, sending Signals and freeing tasks need the operations group.
- **To shut somebody out,** do it at the gateway. The platform keeps no list of people. Then free the tasks that the person holds.
- **Without a gateway** (`singleUser`) everybody who reaches the page is the same person and an operator. Never open such an installation to others.

Owner: [sign-in](SIGN-IN-GUIDE.md#when-people-cannot-work).

### When a part has trouble

**Who has to send again** after each outage stands in [one table](#what-happens-when-one-part-stops). An error does not prove that nothing happened.

#### Something answers 503

**Restart nothing yet, and ask `/readyz` of a server itself,** past the proxy:

| `/readyz` says | Go to |
|---|---|
| 503 | [The platform's database is away](#the-platforms-database-is-away) |
| 200, and the 503 elsewhere has a code in its body | For a whole list [the recovery Worker](#the-recovery-worker-stopped-hangs-or-is-too-small). For starts, Messages and deployments mostly [the engine Workers](#an-engine-worker-stopped-or-died) or [Temporal](#temporal-is-away). Else look up [the code](OPERATIONS-REFERENCE-GUIDE.md#codes-in-an-answer) |
| 200, and the 503 elsewhere has no code | The proxy in front of the servers |
| Nothing | [The platform server stopped](#the-platform-server-stopped) |

#### An engine Worker stopped or died

- **You see, if it was the only one:** starts and Messages get 503 after 24 seconds, tasks cannot be completed, and lists are old.
- **With another Worker running** the work moves there. What the lost one had begun waits until its time is over: a step of an instance at most 30 seconds, a Script or a service call about a minute. Then it is done again, so a service can be called twice.
- **Do:** start it. Find out why it ended, and look first whether it had reached its limit of memory. Then expect [what follows a restart](#you-restart-something).
- **It does not start:** `no process for Scripts can be started here` says that the container may not start processes or has too little memory. Otherwise look at the address, the certificates and the key of Temporal. An API key that has run out ends the Workers, while the servers run on and fail.

#### An engine Worker hangs

- **You see:** the line `Evaluation BPMN Worker hangs and ends itself`.
- **By itself:** it ends after 60 seconds without a sign of life, and Compose or Kubernetes starts it again. Until then Messages, Signals and starts can wait, **also with a healthy second Worker**.
- **Do:** nothing, unless the line comes again and again: then give the log around it to the maintainers. If the line says that the Worker **still** hangs, its container has no init process: restart the container, and add one.
- **Not noticed:** if only the inner part of the Temporal library stands still, nothing restarts the Worker. So restart one that is not ready for more than a few minutes while Temporal is healthy, or when no instance goes on and no log says why.

#### An engine Worker is too small

- **Too little processor:** after each restart the first start takes longer than 10 seconds and the first Message more than a minute, with only a hundred waiting instances. Give it a whole processor.
- **Too little memory:** the system ends the container again and again, or Scripts fail because their process is ended from outside. Give more, with 600 MB for the Scripts.

#### The recovery Worker stopped, hangs or is too small

- **You see:** lists that say they are old, next tasks that do not appear, cancellations and Retries without a result. Everything else goes on.
- **By itself:** a Worker that hangs ends after 60 seconds with the line `Recovery Worker hangs and ends itself`. After its restart it takes up everything. What it had begun is free again after 30 seconds.
- **Do:** start it. Look at the line `recoveryWorkerFailure` in its log, which says why it ended. A Worker ends itself only when the database refuses it: another release, a full disk, a database that can only be read, missing rights. It waits for a database that is slow or away, however long that lasts.
- **If an item ends it again and again,** the line with `claims` names the item that comes back each time. It is then tried more and more rarely, so that all others go on.
- **An item that it gave up for good** is never tried again. A line of the log says so, and [the database keeps the reason](../platform/apps/recovery-worker/README.md#items-given-up-for-good).
- **Too small:** lists are old while nothing else is wrong. See first whether [Temporal is slow](#temporal-is-slow).

#### The platform server stopped

- **You see:** the address does not answer, or a proxy gives an error. An open page keeps what it shows and says since when it could not be read. The engine and the recovery Worker go on.
- **Do:** start it. If it ends right after its start, its log says why, mostly the database, its release or Temporal.

#### Temporal is away

- **By itself:** servers and Workers connect again, or end and have to be started again by what watches them. What waited for a repeat comes back after five minutes at the latest. Timers fire late.
- **Do:** bring Temporal back. Then look at the planned starts and at Operations → Timers.
- **A wrong certificate or key looks the same** as a server that is away. The log of the engine Worker says at its start what was refused.

#### Temporal is slow

- **You see:** lists that are old now and then, and in the log of the recovery Worker that Temporal gives its list slowly or has no room for another question. Starts answer late but answer.
- **It means:** its database is busy, or somebody else asks its list too often. All who ask share ten questions a second.
- **By itself:** the platform waits and asks again. A Temporal that gives any sign within 5 seconds counts as there.
- **Do:** look at Temporal's database first, then at who else asks for lists. Raise `frontend.namespaceRPS.visibility` on your own server if the line comes often.
- **How slow Temporal may be** before starts and Messages suffer is not measured.

#### Temporal was emptied, or another one answers

- **You see:** under "The engine of this environment" that Temporal does not have the engine, or shows another one, and the line `engineOther` in the log. New starts and deployments would go to the wrong place.
- **Do, in this order:**
  1. Check the address, the Namespace and the Task Queue (the name under which Workers get their work) in the settings of servers and Workers. If one is wrong, correct it soon: for as long as it is wrong, nothing is read from the real engine, and histories can lose steps.
  2. If they are right, Temporal has lost its data. **Stop here,** and [put back everything](#you-back-up-or-restore), not Temporal alone.
- **Do not** run `create-population` to make a new engine for the old database. The platform does not go on with it, and no instance comes back.
- **Without a backup of Temporal** all running instances are lost. The platform's database then is an archive, and a new installation begins with empty databases.
- **At the first installation:** compare the line `engineRecorded` with the address you mean before the first deployment. From then on the database belongs to that engine for good. Until then it can be [corrected](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#an-engine-recorded-by-mistake).

#### Temporal was put back alone

- **This is not supported,** because the platform then knows more than the engine.
- **It means:** instances that began since are unknown. Instances that ended since run again and stand in no list. Messages that were answered since are undone, and their identifiers still give the old answer. Versions deployed since are lost in the engine.
- **Do:** stop the servers, the recovery Workers, the engine Workers and your handlers at once, since overdue timers fire and services are called again. Deploy and start nothing. Then [put back](#you-back-up-or-restore) a backup of the platform's database that is **older** than that of Temporal. If there is none, go through [this list](BACKUP-AND-RESTORE-GUIDE.md#if-only-temporal-was-put-back).

#### Instances that Temporal does not know

- **You see:** a section with the number, since when, and what may have happened: Temporal kept them no longer after their end, somebody deleted them there, Temporal lost data, or the address is wrong.
- **By itself:** the platform asks again, every five minutes at the latest, and goes on if Temporal knows one again.
- **Do:** check the address first. If Temporal lost data, release nothing and see [there](#temporal-was-emptied-or-another-one-answers). Otherwise find out what happened to those that are missing "too early". Then release them, an hour after they were first missed. Nothing is sent to Temporal. Their tasks and incidents leave the lists, and their history stays and is marked as incomplete.
- **That cannot be undone.** If one of them runs after all, the page says so for a month, and somebody has to end it in Temporal.

#### The platform's database is away

- **You see:** `/readyz` of the servers answers 503, pages and programs get errors (500 or 503), and the log has a line of the family `readiness`. All instances go on with their timers, services and Scripts.
- **By itself:** servers and recovery Workers wait for it and connect again. Nobody has to restart them. Instances can be read up to five minutes late after its return.
- **Do:** bring it back.

#### The platform's database is slow

- **You see:** single requests fail after some seconds, lists are old, the action history is refused as too long, and the same lines come every five minutes.
- **It means:** a server waits 5 seconds at most for each statement and 2 for a lock. What takes longer fails, and the recovery Worker tries it again after a growing pause. What was refused was not stored, or is found again under its identifier.
- **Do:** look at its processor and at the time that its disk needs [for one confirmed write](#the-two-databases), and for long statements of others, such as a report or a backup. A database that was just put back can be slow until `ANALYZE` and a first cleaning (`VACUUM`) have run.

#### The platform's database was put back

**Before you start a recovery Worker:**

1. **Stop all servers, all recovery Workers and every program that deploys, starts or sends.** The engine Workers and Temporal go on. [Keep the old database](BACKUP-AND-RESTORE-GUIDE.md#keeping-the-database-that-is-there) under another name: it alone knows what was done since the backup.
2. **Look which actions of operators were open** at the time of the backup, with [this query](../platform/apps/postgresql-migrate/README.md#if-you-go-on-all-the-same). A recovery Worker sends each of them at once, a cancellation too, however far its instance has gone on since. **Nothing takes one back. If one must not be sent, do not go on:** put back a backup from before somebody asked for it.
3. **Look which versions waited for the engine,** with [this query](BACKUP-AND-RESTORE-GUIDE.md#seeing-which-versions-waited-for-the-engine). If there are any, start only the servers, and restore the lost versions (step 6) before the first recovery Worker runs.

**Then:**

4. Start the rest, and let only operators in, by the proxy or firewall. Whoever does not find an instance starts it again, and then there are two.
5. Wait until "Instances without a record" has searched beyond the time at which you stopped. That takes about 20 to 30 minutes, and longer with very many instances.
6. Restore the lost versions. Deploy the files of the one with the highest number first: it comes back by its files alone. **For each older one choose "Restore as version …" under "Store the file as".** Otherwise it becomes a new version, and the timers of the current one end for good.
7. Look at all timers, and for [planned starts that nothing here shows](BACKUP-AND-RESTORE-GUIDE.md#single-starts-that-somebody-planned) any more. They still fire. One that was cancelled since the backup shows as "Not confirmed": cancel it again.
8. Let the others in and start the programs. They send again only what had no final answer.

- **Never comes back:** who held a task, who did what since the backup, and who started an instance.
- Owner: [all steps](BACKUP-AND-RESTORE-GUIDE.md#putting-back-product-2s-database).

#### Histories lack steps, or entries are damaged

- **"Incomplete histories", may come to lack steps:** nothing read these instances for half of Temporal's retention period. Start the recovery Worker, or see in its log why it does not get on. This is the only part of the section that can still be saved.
- **Histories that lack steps, or are no longer read:** these steps are lost for good, or contradict what is stored. The instances run on, and their tasks and incidents stay current.
- **"Is missing here, because the platform cannot read its record":** a stored row is damaged. Everything else goes on. The log names the record once after each start.
  1. Was the product updated shortly before? Then repair nothing and put nothing back. Report the line.
  2. Otherwise check the disk, and copy the database as it is now.
  3. Repair the one record as [the table of the guide](BACKUP-AND-RESTORE-GUIDE.md#if-a-single-record-cannot-be-read) says. **For a damaged file of a version,** [deploy the same files again](BACKUP-AND-RESTORE-GUIDE.md#repairing-a-stored-file). That makes a new version, which is in use at once and ends the timer of the one before. So if the file was not the newest version's, choose "Hold the timer", and **at once deploy the files of the newest again.** With the newest's files choose "Start instances by itself" if its timer was active, otherwise "Hold the timer"; hold it too if it has a fixed date that has passed and that start has already happened. "Same as the version before" would take over the hold of the old files. Until then Messages begin the old model.
  4. Put back a backup only if many records are damaged.
- **The action history is damaged:** it is kept twice, and a recovery Worker compares both once a day. The history marks what is damaged, and every action goes on. Keep the backups from before the damage. An export then has `INCOMPLETE` in its name ([more](BACKUP-AND-RESTORE-GUIDE.md#when-entries-of-the-action-history-are-damaged)). If the page says that the daily check is late, no recovery Worker has ended one for two days.

#### The disk is full

- **You see:** `No space left on device` or `53100` in a log. Actions fail, and PostgreSQL may stop. A recovery Worker ends itself. Nothing stored is damaged, so nothing has to be put back.
- **Do:** stop the programs that send, the servers, both kinds of Workers, Temporal and PostgreSQL. Enlarge the disk. Start PostgreSQL, then Temporal, the engine Workers, the recovery Workers and the servers. Then repeat what was refused ([steps](BACKUP-AND-RESTORE-GUIDE.md#when-the-disk-is-full)).
- **Do not** delete files in the directories of PostgreSQL or Temporal, least of all in `pg_wal`, and no rows. **Never** use `docker system prune` or `docker volume prune` for this: they can delete both databases.
- **Full again soon?** Mostly `pg_wal` grows, because the archiving of PostgreSQL's log fails or an old replication slot holds it. Ask `pg_stat_archiver` and `pg_replication_slots`.

#### A clock was set back

| The clock of | What follows |
|---|---|
| The platform's database | An instance waits at most five minutes longer. Other repeats (an open Message, a timer, a released instance, an open completion) come later by as much as the clock was set back. The page of an instance whose last reading now lies in the future is refused until it is read anew |
| A computer with an engine Worker | The engine asks a silent instance again, so a Message can wait ten minutes for it once more |
| A server | A planned start that is past can look as if it still lies ahead |
| Temporal | It decides when timers fire. What happens was never tried |

- **Do:** let all computers take their time from the same source, in small corrections. After a large step back wait for as long as the step was before you judge what is late.

### What you plan

#### You restart something

- **A server or a recovery Worker:** at any time. With two servers behind one address, one after the other.
- **An engine Worker** loses all instances from its memory. It rebuilds each one when something wants it, one at a time, whoever has waited two minutes first.

| After a restart of the engine Worker | Measured |
|---|---|
| First start and first Message with a hundred waiting instances, an eighth of a processor | 17 to 30 and 70 to 128 seconds |
| One instance that has done 1,600 steps | 3 to 6 seconds |
| Twelve of them at once | 47 to 78 seconds |
| A thousand of them | An hour or more (calculated) |

- **Meanwhile** the page Incidents may name instances whose turn has not come under "Steps the engine fails to carry out". Terminate none.
- **So restart engine Workers** when few Messages come, and one after the other.

#### You change a password, a certificate or a key

- **Every part reads these at its start only.** So let the old and the new one be valid side by side, exchange the file or the setting, restart one part after the other, and take the old one away last. Nothing warns before a certificate or a key runs out, so note the dates.

| What | Who has to restart |
|---|---|
| The certificates, the client key and the API key for Temporal ([settings](ARCHITECTURE.md#the-connection-to-temporal)) | Engine Workers, recovery Workers, servers, and your handlers |
| The password of the platform's database (in `PLATFORM_POSTGRESQL_RUNTIME_URL`) | Servers and recovery Workers. PostgreSQL keeps one password for a user, so what connects between the two moments fails and tries again |
| The secret of the gateway | Servers, twice: the file takes [the old and the new line](SIGN-IN-GUIDE.md) for that time |

#### You update

**No release so far takes over what another one stored, and that holds for yours too.** Each begins with empty databases, and your versions count from 1 again. Running instances do not move. You have two ways:

1. **Begin anew:** let the instances end or cancel them, and export the histories that you need.
2. [**Both versions side by side:**](../platform/apps/postgresql-migrate/README.md#two-versions-side-by-side) a second installation, with databases, Workers and handlers of its own, takes all new starts and Messages. The old one runs until its last instance has ended.

- **In the old installation, before either,** hold all timers and delete the starts that programs planned for a date, which a hold does not stop. Plan those again in the new one.
- **You can go back** as long as you keep the old databases: release the timers there and send new work there again.
- **Never let two versions of the engine Worker serve one Task Queue.** Messages can then stand still without an end.

**If you exchange the programs of one installation all the same,** which nobody tests and nobody repairs:

1. Look [which actions of operators are open](../platform/apps/postgresql-migrate/README.md#if-you-go-on-all-the-same), since the new version sends them.
2. Stop the sending programs, the servers, the recovery Workers, your handlers and **all** engine Workers. Only now back up all three stores: then nothing is newer than the backup.
3. Run the migration program. If it fails, what it did not finish changed nothing: remove the cause, which [its code names](../platform/apps/postgresql-migrate/README.md#when-the-command-fails), and run it again.
4. Start the new engine Workers and handlers, then the recovery Workers, the servers last. An engine Worker that is older than the server refuses starts for good.

**Until the first new engine Worker starts, you can go back without a loss:** put back the platform's database, since older programs refuse a migrated one and nothing migrates backwards, and start the old programs. **Afterwards** an instance that the new version has moved can stand still under the old one. Then only all three stores together with the old programs are a sure way back, and that [undoes everything since](#you-back-up-or-restore), but not what services did. So let only operators in at first.

Everybody reloads the page in the end.

#### You back up or restore

**Back up three stores, in this order:** the platform's database, Temporal's database, Temporal's list of Workflows. After a restore the platform must not be newer than Temporal. Keep apart the files of every deployed version, and the settings of PostgreSQL. Try a restore before you need it, on another server and **without starting the product on it:** it would work at the real engine.

| Lost | Only the platform's database | Temporal, alone or with the platform's database |
|---|---|---|
| Put back | Only that. Temporal goes on meanwhile | **All three,** the platform's from the older backup |
| Keep first | The old database, under another name | Both old ones. The platform's is often whole, and alone knows what was done since |
| Stop first | Servers, recovery Workers, programs that deploy, start or send | The same, the engine Workers, and **your handlers**. Leave those stopped whose services cannot bear a repeat |
| Goes out by itself afterwards | Every action of an operator that was open in the backup | The same. Timers that are overdue fire, and services are called again. Tasks are open again |
| Who sends again | Programs, only what had no final answer | Programs, **everything since the platform's backup,** in the order below |
| Steps | [Above](#the-platforms-database-was-put-back) | [In the guide](BACKUP-AND-RESTORE-GUIDE.md#putting-back-everything) |

**When Temporal was put back, programs send again under the old identifiers, in this order.** This is the exception to the first rule of this document:

1. **Starts.**
2. **Messages, each only once its instance waits for it again,** which can need people to complete its tasks anew. Sent too early, a Message gets `noReceiver`, and that answer stands for its identifier. Then it needs a new one.
3. **Signals last,** once those who should receive them wait again. Sent too early, a Signal answers 200 and reaches nobody, and that stands as well. Under a new identifier it reaches everybody who waits by then and begins its processes once more.

**If the backup is older than Temporal's retention period,** neither side knows the old identifiers any more, and the same identifier begins the work anew. Then send no start before you know from elsewhere that its instance never ran, no payment before you have looked at its instance, and no Signal at all unless everybody may get it twice. **Reload every open page** after a restore.

Owner: [backup and restore](BACKUP-AND-RESTORE-GUIDE.md#before-anything-happens).

## 5. How long things are kept

**The product itself deletes no instance, no history and no record.** The page Incidents has a section "Deletion of ended instances". It only counts, and cannot be turned on in this release: the answer is 409 `deletionNotAvailable`.

- **Who did what,** such as completing a task, stands for operators in the tab Operator history of the instance, also to download. Operations → Action history has the operators' actions, and of tasks only your own. After a restore the entries since the backup stand [in the old database alone](BACKUP-AND-RESTORE-GUIDE.md#who-acted-on-an-instance).
- **For ever, in the platform's database:** instances, histories, tasks, who did what, sent Messages, starts, and the identifiers of all of them. Plan the disk for years ([numbers](#the-two-databases)).
- **For the retention period, in Temporal:** an ended instance with its steps, and the engine's first answers.
- **For 30 days at most:** the notices of Signals that left somebody out or failed, the newest eight of each kind.
- **With Compose,** the logs: the newest five files of 10 MB for each part.
- [Everything else](OPERATIONS-REFERENCE-GUIDE.md#what-is-removed-and-when) stands in the reference.

**Once ended instances can be deleted,** which takes a later release, three things change for people and programs. Prepare programs for them now:

- **An ID can be used a second time.** For 400 days a deleted instance is answered with 410 `instanceDeleted`. After that nobody can see any more that it existed: the answer is 404, and the same start ID begins a second instance. So a program that repeats starts must use a new ID by then. Only the ID of a planned start stays used for good.
- **A Message or a Signal can be sent a second time.** A Message goes with the instance that it reached. One that reached nobody, and every Signal, goes after the number of days that you set for instances whose model names none; without such a number it stays. Once it is gone, the same one under the same identifier is sent anew, a Signal to everybody who waits by then. The names of those who did not take the Signal are gone with it.
- **Who did what is gone with the instance.** In its place the action history tells how many entries were deleted. A history that you filter, as by person, tells only that some were, and nobody can find out whether one of them belonged to your filter.

**When the database is getting large,** give it more disk. Never delete rows by hand, not even old ones: a start that is repeated would begin a second instance. When the product deletes an instance, it keeps a note of its ID for 400 days; who deletes by hand has no such note.

Owner: [deletion of ended instances](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#deletion-of-ended-instances), [growth of the database](BACKUP-AND-RESTORE-GUIDE.md#how-much-the-database-grows).
