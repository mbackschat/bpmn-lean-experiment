# PostgreSQL migration application

`@bpmn-lean/platform-postgresql-migrate` is the administrative composition root for Product 2's shared PostgreSQL schema. It requires only `PLATFORM_POSTGRESQL_MIGRATION_URL`, resolves the immutable artifact, Definitions, Operate, Work, Audit, and recovery migration catalogs from declared workspace dependencies, and applies their exact checksum-bound ordinal sequence up to the schema epoch the [shared server](../server/src/shared-readiness.ts) and the [recovery Worker](../recovery-worker/src/readiness.ts) require.

API and recovery-worker processes never import or run migrations. The migration credential is not accepted as a runtime fallback, and failure output never includes it.

## Running it

With Compose, `docker compose up` runs it by itself, as `platform-migrate`. Otherwise build it once in a checkout of the release and start it with the address of the database and the password of the role `bpmn_migration`:

```sh
./scripts/pnpm.sh run build:platform-postgresql
export PLATFORM_POSTGRESQL_MIGRATION_URL='postgresql://bpmn_migration:...@localhost:5432/bpmn_platform'
node platform/apps/postgresql-migrate/dist/main.js
```

A character of the password that has a meaning in an address, such as `@`, `:` or `/`, is written [percent-encoded](https://www.postgresql.org/docs/18/libpq-connect.html#LIBPQ-CONNSTRING-URIS). It worked if it says how many `PostgreSQL migrations are applied`.

**A new, empty database needs more than its name:** the two roles, two schemas and the rights on them. [`001_roles.sql`](../../../deploy/evaluation/postgresql/001_roles.sql) makes them. Copy it, write passwords of your own into the copy, and run it once as an administrator, after `createdb bpmn_platform`: `psql -X --dbname=bpmn_platform --set=ON_ERROR_STOP=1 --file=` with the name of the copy. On a server that has the two roles already, leave out the statements that create them.

## When the command fails

It ends with 1 and says why once: a wrong setting as a sentence, anything else as one JSON line whose `error` has the class as `name` and, where there is one, a `code`. No line quotes the address, the password or a stored value. A migration that failed changed nothing, and those before it stay applied, so the command can simply be run again. With Compose, `docker compose logs platform-migrate` shows the line and `docker compose logs postgresql` what PostgreSQL itself says.

| `code` or `name` | What it means | What to do |
|---|---|---|
| `ECONNREFUSED`, `ENOTFOUND`, `57P03`, or `Error` without a code | the server does not run, has another address, is still starting, or did not answer within ten seconds | start it, or correct the address in `PLATFORM_POSTGRESQL_MIGRATION_URL` |
| `28P01`, `28000` | the role or its password is wrong | on a new server, [make the two roles first](../../../docs/BACKUP-AND-RESTORE-GUIDE.md#the-two-roles) |
| `3D000` | there is no such database | in a restore, [put the backup back](../../../docs/BACKUP-AND-RESTORE-GUIDE.md#putting-the-backup-back) first, which creates it; for a new installation [set up an empty one](#running-it) |
| `42501` | the role may not do this | in a restore the tables were put back without their owner: [begin again](../../../docs/BACKUP-AND-RESTORE-GUIDE.md#beginning-again), with [the two roles](../../../docs/BACKUP-AND-RESTORE-GUIDE.md#the-two-roles) there first; in a new database [the schemas and rights](#running-it) are missing |
| `53100` | the disk is full | [what to do then](../../../docs/BACKUP-AND-RESTORE-GUIDE.md#when-the-disk-is-full) |
| `55P03`, `57014` | another process held a table, or one step took longer than five minutes | stop all servers and recovery Workers, then run it again |
| `P0001` | a migration refused, as it does while a recovery Worker of the version before still holds work | read its sentence in the log of the PostgreSQL server |
| `MigrationPrefixMismatchError` | the database belongs to another release | start the release that it belongs to, or run the command of a newer one |
| `MigrationChecksumMismatchError`, `MigrationCatalogError` | the installed files are not those of the release | install the release again |

## What an update replaces

**Until the first release, an update replaces everything that is stored.** The new version begins with a new engine, in an empty Temporal Namespace or on a Task Queue that no engine used before, and with an empty database of Product 2, in local mode an empty data directory. No version promises to read what another one stored in Temporal, and [what has to be decided before that changes](../../../docs/PROJECT-DESIGN.md#pre-release-evolution-policy) is still open.

**The two go together.** From its first registered version on a database [belongs to its engine](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#the-engine-of-this-environment), so a kept database beside a new engine is no working installation. This command sets up the empty database. On a database that is in use it changes the tables and loses no row, but those rows help only somebody who also goes on with the engine they belong to, [without support](#if-you-go-on-all-the-same).

**What you lose:** the running instances with their open tasks, incidents and waits, the deployed versions with their numbers, the histories, the audit, what was decided for each timer, and the starts that a program planned for a date. Keep your BPMN and DMN files, since you deploy them again and their versions begin at 1. Export the histories that you need before.

### Before you update

1. Hold the timers under Operations, Timers, and send no new starts. A hold does not stop a start that a program planned for a date: delete it, and plan it again in the new installation.
2. Let the running instances end, or end them with [**Cancel Process**](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#cancelling-an-instance).
3. If you cannot wait for them, run both versions side by side until the last one has ended.

### Two versions side by side

Set the new version up as a second installation and let the first one finish **with its own version**:

- Give the second one a Namespace and an empty database of its own. Deploy the current files there, and send new starts and Messages there.
- Hold the timers of the first one, delete the starts planned for a date there, and let it run with its own servers and Workers until its last instance has ended. Nothing moves an instance, a task or a list from one to the other.
- **Never let Workers of two versions poll one Task Queue.** That includes the queue of the Scripts and those of your own handlers. The engine names all of these after its own Task Queue, so two engines on different Task Queues, or in different Namespaces, never share one. Run your own handlers once for each of the two engines, built with its version. Workers of the version before and of this one side by side can keep every Message, Signal and Timer start waiting without an end: one tells an instance something in a way that the other does not understand.
- A Task Queue of its own in the same Namespace is enough as well, with one exception. A program that plans starts for a date must not use one `scheduleId` in both installations for the same process and version number: Temporal holds only one of them, and the later installation tells its own as [`idTaken`](../../../docs/BPM-PLATFORM-DEFINITION-SCHEDULING-SPEC.md#taken-schedule-id), and it starts nothing. Neither stops or deletes the Schedule of the other. The other one deletes its own after the date or a cancellation, if it still runs then; so let its planned starts pass or cancel them before you take it away. One that it left behind you can delete in Temporal. A Task Queue that is renamed on purpose makes the installation another one in this sense too: what the engine holds under the old name stays there, and a start that is still planned fires on the old queue and waits without a Worker, so let the planned starts pass or cancel them before you rename it.

### If you go on all the same

No test covers running instances across an update, and nobody repairs what it breaks. Single instances can stand still for good, because the new engine works out a step otherwise than their history holds it. Such an instance answers nobody, takes no completion and no Message, and Product 2 cannot cancel it. It shows on the Incidents page under ["Steps the engine fails to carry out"](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#steps-the-engine-fails-to-carry-out), with the reason that its release could not continue what an earlier one began. Others go on beside it. The [backup guide](../../../docs/BACKUP-AND-RESTORE-GUIDE.md) says how to copy both stores before.

**Look before the update which actions of operators are still open.** This version sends each of them by itself, with a shared database when its first recovery Worker starts and in local mode at the first start of the server: also those that the earlier version kept back because it could not read [an event of the action history](../../../docs/BACKUP-AND-RESTORE-GUIDE.md#if-a-single-record-cannot-be-read). A cancellation then ends its instance, also when somebody has repaired it meanwhile. Nothing takes an open action back, so not updating is the only way to stop one that nobody wants any more. These statements only read. With a shared database:

```sql
SELECT convert_from(hosting_process_instance_id, 'UTF8') AS instance, action_kind, state, convert_from(actor_id, 'UTF8') AS actor
FROM bpmn_platform.operate_incident_actions WHERE state IN ('reserved', 'submitting', 'indeterminate') ORDER BY action_id;
```

In local mode, in the root directory of the checkout with `node scripts/local-database.ts .data/platform/process-instances.sqlite`:

```sql
SELECT hosting_process_instance_id AS instance, action_kind, state, actor_id AS actor
FROM incident_actions WHERE state IN ('reserved', 'submitting', 'indeterminate') ORDER BY action_id;
```

Everything below about stored rows, versions deployed earlier and running instances is only for this case.

## Before a migration

Stop every shared server and every recovery Worker of the earlier epoch before the command runs, and start only those of the new epoch afterwards. Each process checks the epoch when it is composed, and a recovery Worker again only after something of its work failed, so a replica that already runs may not notice the migration and goes on working by its earlier rules. Across migration 0017 that harms users: an earlier server lets a user give a claim back while the engine may still take that claim's completion, so the task of the next user could be completed with the earlier user's values.

The migration cannot repair a completion whose claim had already passed on before it ran. The engine may have taken the values by then, and only the engine knows. Recovery goes on asking for such an action, and if the engine reports it as committed, the task is completed with the earlier user's values and the present holder loses the claim.

Migration 0022 refuses to run while a recovery Worker holds a snapshot item, and an earlier Worker left running after it can make a list unavailable for good. The [shared persistence proposal](../../../docs/BPM-PLATFORM-SHARED-PERSISTENCE-AND-PROJECTION-PROPOSAL.md#snapshot-items-an-earlier-worker-failed) says how to see both and where the earlier diagnoses stay.

Across migration 0027 a process left running does harm that nothing repairs. An earlier recovery Worker cannot read an open structured completion any more and fails it for good (`work-completion-integrity`), and a new Worker does the same with one that an earlier server stores after the migration, without the names of its submitted fields. No Worker takes such an action again, and its task stays claimed. So stop all servers and all Workers, not only the ones that are replaced first.

After the migration, a user who repeats a structured completion sent before it is told a conflict, while the recovery Worker [still finishes the action](../../../docs/BPM-PLATFORM-STRUCTURED-HUMAN-WORK-SPEC.md). A task page that was left open with such a completion takes the conflict for an unknown delivery: it goes on saying "Completion delivery is unknown", also once the task is completed, until the user reloads it. Tell the users to reload their open pages after the upgrade: a page loaded from an earlier version does not notice it. A page loaded from a version that has [this notice](../server/README.md#a-page-that-is-older-than-the-server) says at a later update that it is older than the server.

Across migration 0028 all of them must stop as well. An earlier recovery Worker cannot read the [release of a held step](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#held-steps) and fails that action for good, and a list that an earlier process builds leaves out the held steps without saying so.

Across migration 0029 all of them must stop too: an earlier recovery Worker cannot read the [cancellation of an instance](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#cancelling-an-instance) and fails that action for good.

After migration 0030 the incident list says for every open instance that it is not known whether a Worker has taken its steps, until the recovery Workers have read the instance again. That is no failure and passes with the next generation.

Migration 0031 takes longer the more instances an installation has ever started, because it builds an index over them. Across it all servers must stop too: an earlier one takes the new, shorter generations for incomplete, so both lists stay unavailable there. The replaced generations of the time before are not deleted by it but by migration 0052, which drops their tables.

Migration 0032 also builds an index over the instances. Across it all servers and all recovery Workers must stop first: an earlier Worker stores pages without counting them for the [step metrics](../../../docs/BPM-PLATFORM-SHARED-PERSISTENCE-AND-PROJECTION-PROPOSAL.md#stored-sums-of-the-step-metrics), so an instance that a new Worker has counted while it ran, and whose end an earlier one stores, is left out of the metrics of its version for good. No wrong number is shown.

After migration 0032 the step metrics of a definition version with instances from before it that have ended, or that were read in full, leave out each of these and say so until the recovery Workers have counted it, and are unavailable while none is counted or more than 1,000 are not. They count one instance after the other, so this takes the longer the more such instances there are, and passes by itself.

Migration 0033 stores the time of each registration from then on. An earlier server or Worker that is still running does no harm across it, since the database sets the time by itself; as with every migration it is replaced afterwards, because it cannot start again at the new epoch. The migration reads the table of the instances once and holds up every write to it meanwhile. The instances that exist have none, so one of them whose steps were never read does not count as new: the step metrics of its version leave it out and say so, and are unavailable where nothing was read of any other.

Check the address, the Namespace and the Task Queue before the first start after migration 0035: an installation that has versions already takes [the engine it then meets](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#the-engine-of-this-environment) for its own.

After migration 0036 the recovery Workers [search the engine](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#instances-without-a-record) for every instance that the platform has no record of and that Temporal still keeps, ended ones included. The first search asks each of them one Query, ten at a time, and an engine Worker may have to replay the instance for it: where the engine began 10,000 instances by itself, these are 10,000 Queries. Afterwards each is only looked up once a day. The same holds for a local server that takes over a database of an earlier version. How long this takes was not measured; start a large installation at a quiet time.

Migration 0037 lets a start end as `addressTaken`, when [the engine holds another start](../../../docs/BPM-PLATFORM-HUMAN-WORK-SPEC.md#a-start-repeated-after-the-database-was-restored) at its address. It changes no row, but reads both tables of the starts once and meanwhile holds up everyone who reads or writes them. A local data directory of the version before is brought there at its first start. Callers of the API meet three changes with it:

- The answer of a started instance has the new required field `contentCompared`, which says whether the start data of the request was compared with that of the instance.
- A start or a Message start whose address belongs to another one is answered with 409 and no longer with 500, and the message says why.
- `GET` of such a Message start is answered with 404.

Migration 0038 lets the recovery Workers [take up](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#taking-an-instance-up) the instances that the engine has and the platform lost. It changes no row, but reads the table of the direct starts once and meanwhile holds up everyone who reads or writes it. Right after it, the instances that the search has found already are taken up, up to 100 a step. The lists of tasks and incidents stay readable meanwhile and [say how many](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#instances-a-list-could-not-read) of the instances taken up they have not read yet, unless more instances run than they can hold. The step statistics of their versions can be unavailable until the history of each was read. A local data directory of the version before is brought there at its first start. Callers of the API meet three changes with it:

- A page of `GET /api/v1/process-instances` has the new required field `takenUp` with the IDs of those instances.
- The answer of `GET /api/v1/instance-search` has the new required field `takenUp` with their number.
- `contentCompared` can now be `false`, where a taken-up start is repeated and the engine compiles its version to another program than before.

Migration 0039 adds the table of the [DMN files](../../modules/definitions/README.md) deployed with a version. It changes no row and reads no existing table. A version deployed before lists no file. A server or recovery Worker of the version before that is left running does not notice it: it would register a new version without its DMN files, which can end that version as refused for good. So stop all of them first. A local data directory of the version before is brought there at its first start. Callers of the API meet two changes with it:

- `GET /api/v1/instance-search` can name the state `unconfirmed` for a version, which a strict reader of the former three refuses.
- `POST /api/v1/definitions` answers 409 `conflict` where the engine holds the version's number with other DMN files. Since [versions come back](#versions-that-come-back) only a second platform on the same engine that deploys at the same moment still leads to this; the number is used up then.

A start no longer takes the shared lists of tasks and incidents away until they are read again. No migration belongs to this. While servers of the version before still run, those answer as before. Callers of the API meet three changes with it:

- `unread` in the answers of `GET /api/v1/work-tasks` and `GET /api/v1/incidents` has a new cause, `notReadYet`, for the instances that were registered after the list was read. A caller that took an answer with 200 for a complete list has to look at `unread`, or it takes a new task for absent.
- The answer of `GET /api/v1/work-tasks` has the new optional field `unrecordedInstances`, always `true`, while the platform knows of instances in the engine that it has not taken up. Their tasks may be missing in the list, and the inbox says so.
- 503 `workSnapshotUnavailable` for a task that a list with this cause does not hold says to try again in a moment.

Migration 0040 brings the instances that [the engine began by itself](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#instances-the-engine-began-by-itself) into the lists, by a Timer, a Signal, a condition or a Message of another instance. It adds three empty tables, changes no row and reads no existing table. From then on the lists show such an instance with its User Tasks about half a minute after it began.

- After the update every such instance that Temporal still keeps is recorded, ended ones included, up to 100 a step. The lists of instances and tasks and the step metrics of its version therefore grow at once, by what was missing in them before. Where there are many, start the recovery Workers at a quiet time; how long it takes was not measured.
- These instances are in the lists of tasks and incidents from now on. The lists hold [any number of open instances](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#how-much-a-list-covers), but a round over more instances takes longer, and the lists say how old they are where that is longer than the permitted age.
- The step metrics of a version can be unavailable until the histories of its instances that were recorded now are read. An ended one that Temporal removes before its turn is left out or counted as it was read last until an operator [releases it](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#releasing-them), which migration 0041 brings.
- The recovery Workers, or the local server, ask Temporal for its list every half minute and no longer only every ten minutes.
- The answer of `GET /api/v1/instance-search` has the new required field `deployments` and no longer has `startedByEngine`. It names what the engine began by itself in versions that the platform does not have; those it has are in no number any more.

Migration 0041 lets an operator [release](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#instances-temporal-does-not-know) the instances that Temporal does not know. It adds three empty tables and a column with the value 0 to the sums of the step metrics, and reads the table of the execution histories once to check their status; meanwhile it holds up everyone who reads or writes that table. Nothing is released by the update itself. A server or recovery Worker of the version before does not know the status of a released instance, so stop all of them first. The migration refuses to begin while a recovery Worker holds a history item: the command then ends with [the code `P0001`](#when-the-command-fails), and the log of the PostgreSQL server has the sentence. It can be started again once the leases of the stopped Workers have expired. Callers of the API meet these changes with it:

- `GET /api/v1/unknown-instances` and `PUT /api/v1/unknown-instances/releases/{releaseId}` are new.
- The answer of `GET /api/v1/history-losses` no longer has `recovery.unknown`. The new route tells those instances, also in local mode.
- A page of `GET /api/v1/process-instances` has the new required field `released`.
- The population of the step metrics has the new required field `released`, whose instances `withGap` counts too.
- The last state of an instance in `GET /api/v1/process-instances/{id}/execution` and its export has the new optional field `released`, always `true`. Its `status` can still be `running`, though the platform follows the instance no more.
- The operator audit export has the new required field `release`.
- An incident action can end as `outcomeUnknown` because its instance was released.

Migration 0042 stores [the timers that start instances by themselves](../../../docs/BPM-PLATFORM-DEFINITION-SCHEDULING-SPEC.md#timers-that-start-instances-by-themselves). It adds one table with one row for each stored version that has a Timer start and that no later registered version replaced, and two empty ones beside it, and changes no other table.

- Every such version is held after the update, so that no update starts work that never ran. Somebody of the operations group releases the ones that are wanted; a release goes on with the first date after it.
- A process with a Timer start that is deployed for the first time after the update starts instances by itself unless the deployment says `held` or `PLATFORM_TIMER_START_DEFAULT` is `held`. A new version of a process deployed before inherits `held`.
- The answer of `POST /api/v1/definitions` has the new required field `timerStart`, `null` for a version without a Timer start.
- The two others keep [who is done with which dates without an instance](../../../docs/BPM-PLATFORM-DEFINITION-SCHEDULING-SPEC.md#dates-without-an-instance) and [who started an instance by hand](../../../docs/BPM-PLATFORM-DEFINITION-SCHEDULING-SPEC.md#starts-by-hand) of a version with a Timer start. Starts from before the update are not in the second one.

Migration 0043 adds five small indexes, so that the recovery Workers find what is open without passing over everything that is finished. It changes no row and no answer. It reads five tables once, among them those of the stored executions and steps, and meanwhile holds up every write to them. The time grows with the number of instances.

Migration 0044 marks the Message starts whose instance is confirmed, for the same reason, and adds a column for the mark. No answer changes. A recovery Worker of the version before goes on finding what it looks for, but nothing marks the starts it handles, so the new one looks at them once more. The migration needs the table of the Message starts for itself. It therefore waits for everyone who is using the table, also for a backup under way, which holds it until the backup ends, and everyone who comes later waits behind the migration. After five minutes of waiting the command fails and this migration has changed nothing. So run it with all servers and recovery Workers stopped and no backup under way. It reads all Message starts and confirmed instances once, and writes no row of a start whose instance is confirmed. With 73,000 starts it took 104 ms, and 128 ms when the database had to read the tables from the disk (GitHub computer, 2026-12-29); the time grows with their number.

Migration 0045 adds the empty table of the [instances somebody looks at](../../../docs/BPM-PLATFORM-SHARED-PERSISTENCE-AND-PROJECTION-PROPOSAL.md#instances-somebody-looks-at) and reads no other. In an installation with many running instances the execution page of one of them is available again after a few seconds where it was not for most of the time. A page that stays unavailable is read again every eight seconds and no longer only once a minute, so that a damaged instance whose page is left open causes more `internalFailure` lines.

### Lists after an action, and lost records

After a Retry, a Cancel, the release of a held step or the completion of a task both lists [tell the instance as not read yet](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#how-much-a-list-covers) until they have read it again, and the notice about lost records can end. Migration 0047 belongs to this.

- Stop all servers and recovery Workers, as for every migration that raises the epoch. The migration writes two numbers into every stored item of the two lists, which are at most two rounds over the open instances, and reads nothing else of size. It adds one number to the control row of each list and three views.
- What somebody did before the migration is taken as known to the stored lists. The next round replaces them.
- The task list and the incident list have a new cause in `unread`, `taskCompleted`, and the cause `notReadYet` now also stands for instances whose entries are partly shown. A program that counts the causes as missing instances counts these too.
- Entries of the two lists have the new optional field `mayBeOver`, and lines of untaken steps `mayBeOverInstances`, where [somebody acted on their instance](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#how-much-a-list-covers) since it was read. An open Incidents page now reads the lists again [every 30 seconds](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#how-a-page-keeps-up), which each open page adds to the load of the servers.
- `GET /api/v1/incidents` has the new optional field `lostTaskRecords`, the number of records that the task list lost.
- If records were lost before the upgrade, the notice stays until somebody says that [the loss is dealt with](../../../docs/BACKUP-AND-RESTORE-GUIDE.md#if-records-of-instances-are-lost).

### Versions that come back

A version that the platform lost, as after a restore, [comes back under its number](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#versions-lost-with-the-database), and no other file gets that number. No migration belongs to this, but the engine keeps something new with each deployment.

- **If you [go on all the same](#if-you-go-on-all-the-same):** deployments that an earlier trial installation registered do not say which version they are. They stay runnable, but each deployment answers that nobody can read them, and one of them that the platform loses cannot be told or restored. What a Timer, a Signal, a condition or a Message of another instance starts in such a version is taken up only if the platform had already remembered the engine's number of that version. Otherwise these instances run on in the engine and stand in no list; the page names them by the engine's number. A new deployment of the file as a new version ends that for the instances begun from then on.
- `POST /api/v1/definitions` asks the engine first. Without its answer it is 503 `engineVersionsUnavailable`, and nothing is stored; until now the version was stored and registered later.
- `POST /api/v1/definitions` takes `asVersion`, the number of a lost version to restore, and answers 409 `versionNotRestorable` where the engine has no such version of these files. A Message start name that another process has is 409 `conflict` and no longer 500.
- `GET /api/v1/definitions/lost-versions` is new. The numbers of a process can have gaps.

### After a restore

The [backup and restore guide](../../../docs/BACKUP-AND-RESTORE-GUIDE.md) says what to back up and what to do after a restore. In local mode the page of an instance now says that a complete history is not guaranteed. The log names a damaged instance among the unknown ones once and not with every reading of the page, and says of missing steps when they are given up for good.

### Long histories

The time for one reading of a stored history grew with the square of its length: a Timer that fired 2,000 times took ten seconds of processor time (measured on 2026-12-29), and the recovery Worker read the history again for each new page. It now grows with the length, and the Worker no longer reads a history to add to it. It goes on from the end of what is stored, from the steps that are open and from the stored count of the steps. Migration 0046 belongs to this.

**What the migration does.** It builds two indexes over the table of the steps, one of the open steps and one that lets no step be stored twice. It changes no row and no answer of the API. It reads all steps and meanwhile holds up every write to them; for 1.33 million steps both indexes took about 2 seconds (GitHub computer, 2026-12-29, with a slightly larger form of the second one), and each may take five minutes. Afterwards each step takes about 80 to 110 bytes more in the database (derived) and about 5 KB more in PostgreSQL's write-ahead log (measured with that form), and more than that in the time after a checkpoint. Plan for it where the log is archived or sent to a replica. Going back to the version before needs a backup from before the migration.

**If a step is stored twice,** which no recovery Worker writes, the migration fails and has changed nothing. The command ends with [the code `P0001`](#when-the-command-fails); the log of the PostgreSQL server names up to 20 such instances with the revisions of the step. This query finds them all before the upgrade; it reads every step once, and no row in its answer means that the migration finds none either:

```sql
SELECT encode(hosting_process_instance_id, 'escape') AS instance, array_agg(start_revision ORDER BY start_revision) AS revisions
FROM bpmn_platform.operate_flow_node_occurrences
GROUP BY hosting_process_instance_id, split_part(occurrence_json, ',"startRevision":', 1)
HAVING count(*) > 1;
```

Delete no row by hand. Stay with the version before, or put back a backup of the database from before the damage.

**Damage in an old part of a stored history is no longer searched for.** Until now the Worker came upon it with the next steps and gave the steps of the instance up. It now looks only at where the history goes on, and gives the steps up only for damage there. What lies before in the stored execution is found by whoever reads it: the page and the export then say that the history is not available, and never show it as right. The stored steps beside it are read by no page, they are only counted, once and with each new step. If the steps of an instance have to be counted anew, the metrics of its version leave a damaged one out and say so, but a row that somebody deleted is not missed, and the count is then too low. A count that was made before the damage stays right, since each new step is only added to it. No count on the Incidents page tells of either. [The backup guide](../../../docs/BACKUP-AND-RESTORE-GUIDE.md#if-a-stored-history-is-damaged) says what an operator can do. Steps that the version before gave up over such damage stay given up.

**The step metrics no longer read histories.** The steps of an instance are counted by the recovery Workers alone. While one of a version is not counted, the metrics of that version are not available. This concerns instances from before migration 0032 that no Worker has counted yet, and those that still run at a later migration that changes what is counted. The Workers count one instance after the other; one with 100,000 steps took the database 0.36 seconds.

Besides:

- The Incidents page now also counts an instance of which only the steps were given up, also one from before the upgrade.
- The steps of an instance that takes an input every few seconds are now read as well, up to its stored execution; until now they waited for a moment without an input.
- A statement that takes too long, or a database that is slow or away for a time, no longer ends a recovery Worker that has started: [only the item or the family is tried again](../recovery-worker/README.md#when-the-worker-ends), over a new connection, and it ends where the database refuses it. A database connection that PostgreSQL cuts in the middle of a transaction no longer ends a server or a recovery Worker either.
- A family of the recovery Worker that cannot list its items is [named by the Worker's health check](../recovery-worker/README.md#when-the-worker-ends) where `PLATFORM_RECOVERY_WORKER_HEALTH_FILE` is set, as in the evaluation distribution.

### Lists that are always there

Neither the number of open instances nor the age of a reading takes the lists of tasks and incidents away any more, and lost rows do not either. No migration belongs to this. A strict reader of the former answers of `GET /api/v1/work-tasks` and `GET /api/v1/incidents` refuses the new optional fields:

- `aged` says [how old a list is](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#how-old-a-list-is), and `omittedIncidents` and `omittedHeldSteps` how many entries [it does not show](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#how-much-a-list-covers). A caller that took an answer with 200 for a complete and recent list has to look at them.
- `lostRecords` counts [instances whose record is gone](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#instances-a-list-could-not-read) from the database, whose entries are missing. The population of the step metrics has the same optional field.
- `unread.instances` names only instances whose reading failed, at most 100 of them, and `unread.omittedInstances` counts the others. Instances with the cause `notReadYet` are only counted in `causes`.
- The tasks come in the order in which they are to be worked on, and no longer in that of their identities.
- `GET /api/v1/work-tasks` and `GET /api/v1/claimed-tasks` give [100 tasks at a time](../../../docs/BPM-PLATFORM-HUMAN-WORK-SPEC.md#pages-of-the-list). `nextPage` leads to the next ones and `allTasks` counts them up to 1,000. A program that read all tasks with one request has to follow `nextPage`, or it misses all behind the first 100.

**Instances that the version before gave up.** Its recovery Workers gave the reading of an instance up for good where its stored rows were damaged, and the lists tell such an instance as unreadable also after the rows are repaired. This makes the Workers read it again; the diagnosis stays under the other name:

```sql
UPDATE bpmn_platform.recovery_leases SET family = family || '.earlier'
WHERE family IN ('work.snapshot', 'operate.incident-snapshot') AND state = 'failed';
```

### Business keys

A start can give its instance a [business key](../../../docs/BPM-PLATFORM-HUMAN-WORK-SPEC.md#business-keys), and the list of tasks shows it. Migration 0048 adds an empty table for the keys and changes nothing else. Whoever creates a table that refers to another one locks that one for a moment, so run it with all servers and recovery Workers stopped, as always.

- `PUT /api/v1/definitions/{processId}/versions/{version}/starts/{startId}` takes the new optional field `businessKey`. A start without it is what it was, and a repeat of one from before the update is still recognized.
- A task in the answer of `GET /api/v1/work-tasks` has the new optional field `businessKeys`, which a strict reader of the former answer refuses.
- Instances that began before the update show no key, also where a Call Activity had given them one.
- A recovery Worker stores the keys of called instances with their steps, in one more statement for a page of steps that has such keys.

The operations group [searches the process instances by a business key](../../../docs/BPM-PLATFORM-PROCESS-INSTANCE-SEARCH-SPEC.md#searching-by-a-business-key). Migration 0050 builds an index over the keys for it, which reads them once and meanwhile holds up every write to them. It also gives the starts by a Message an empty column for their key. A platform with local data [changes one of its files when it opens it](../server/README.md#quick-start), and an earlier version then refuses that, so copy the data directory first.

- The new column rewrites no row, but the migration needs the table of the Message starts for itself and reads it once. It therefore waits for everyone who is using the table, also for a backup under way, which holds it until the backup ends, and everyone who comes later waits behind the migration.
- Stop every recovery Worker of the version before. One that goes on running does not know the column. It prepares a Message start that is stored but not sent yet without its business key, takes the difference from the stored start for damage and ends it for good as `integrityFailure`. Its instance never begins, no new Worker takes the start again, and a repeat under the same `publicationId` fails. Only stopping them prevents that for certain. A lease only keeps two Workers from the same start, whatever their versions. A Worker compares the schema epoch when it starts, so one that is started later refuses to run; one that runs compares it again only after something of its work failed, and ends then.

- `GET /api/v1/process-instances` takes the new optional parameter `businessKey`, and answers 403 to everybody outside that group who sends it.
- `PUT /api/v1/message-start-publications/{publicationId}` takes the new optional field `businessKey`. A start without it is what it was, and a repeat of one from before the update is still recognized; one that now names a key is answered with 409, whose message says how to retry.
- The same request and its `GET` answer 503 with the error code `startUndecided` and `Retry-After` where the engine tells nothing of a start that may have been sent, where they answered 500 `internalFailure` before. The same request again cannot start a second instance.
- For the operations group the answer of the search has the new optional field `businessKeys`, which a strict reader of the former answer refuses.

### Incidents of steps with input values

The incident of a step that was given input values now has [Retry and Cancel](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#input-values-of-a-step). It was a notice without an action before. No migration belongs to this, but replace all servers and all recovery Workers together.

- The stored list of incidents is in the former form until the recovery Workers have read each instance again, once or twice, which begins at once and takes as long as reading the list always does. Until then every instance with an incident is told as one that could not be read, the log of the server names it once with "The incidents of a Process instance cannot be read", and a Retry or Cancel of its incident is answered 503 `incidentSnapshotUnavailable`. Nothing is lost and nothing has to be done.
- While a server and a recovery Worker of different releases run side by side, this lasts. Actions taken before are finished and recognized as before.
- In the answers of `GET /api/v1/incidents` and of a single incident `effect.withheldInputs`, a number, takes the place of the empty list `effect.arguments`, and the notice reason `effectArguments` is gone. A strict reader of the former answer refuses the new one.

### Search in the lists

The lists of tasks, incidents and held steps have [a search](../../../docs/BPM-PLATFORM-HUMAN-WORK-SPEC.md#finding-a-task). No migration belongs to it.

- `GET /api/v1/work-tasks` and `GET /api/v1/incidents` take the new optional parameter `find`. An answer without it is what it was.
- In the answer to a search the tasks have the new optional field `unsearchedBusinessKeys`, always `true`, while a business key could not be read, and `businessKeys` has the new optional member `between`.
- In `GET /api/v1/incidents`, with or without a search, an incident, a held step and a notice have the new optional field `stepName`. In the answer to a search they can have `businessKeys`, and the list `unsearchedBusinessKeys`, `unsearchedStepNames` and `lostStepNames`, always `true`. A strict reader of the former answer refuses the new one.
- A look at the incidents can take up to two seconds longer, because the server reads the names of the steps from the stored BPMN files. That happens at the first look after a server started, and again while the store of the files does not answer. After a wait in vain no look waits for the next ten seconds, so names can be missing that long after the store is back.
- The operator log has the new line `StepNamesUnreadable`.

### Calls to processes of other files

Migration 0051 adds three empty tables: what a version declares and calls, with the engine's numbers of its processes and the last reason why the engine did not take it; which version of each process is the newest; and which versions in other files each version reaches. It also adds a sequence, by which the platform tells which file it stored after which: the database user of the servers and recovery Workers needs `USAGE` on it, which [the roles of the evaluation distribution](../../../deploy/evaluation/postgresql/001_roles.sql) grant for every sequence, and without which every deployment fails. A version from before the update has no row there: it calls no process of another file, and it counts as stored before every later one. It gets its row with the first later version that calls it, and the page then tells its callers as for any other version; the processes of its file are read from the file. Stop all servers and recovery Workers, as always; an earlier server refuses to run on the new epoch. A platform with local data adds the tables when it opens its file, and an earlier version of the platform then no longer reads it.

- `POST /api/v1/definitions` has the new error code `versionPending` with status 409, where it answered 500 `internalFailure` before: the version is stored, and the platform asks the engine for it again by itself. `error.definition` names its process and number.
- `POST /api/v1/definitions` answers 422 with a reason, and stores nothing, for an identifier or a Message or Signal name that is longer than the engine takes, where it stored the version and answered 500 before.
- `GET /api/v1/definitions/{processId}/versions` has the new field `pending` while the engine has not taken one of the versions listed.
- A successful deployment can hold the new notices `platform.calls` and `platform.calledHeldBack`, and `callersBehind` where processes in use call an older version of what was deployed.
- The operator log has the new line `EngineCallsUnfit` for a version that the engine does not take with the processes it calls, once for each reason.
- A recovery Worker makes two more reads for a process with pending versions, however many those are: the pending versions of all processes with what they declare and call, and the numbers stored for its own. For each version that it is about to ask for it makes one more, which reads by key whether a file stored later has one of its processes in force; one that has ends the version, with one statement more for the reason. An answer is recorded in one statement as before, which now writes one row for the version, one for each process of its file, one for each version in another file that it reaches and, for each file from before the update that it calls, one for that file and one for each called process of it. A reason that keeps a version back is one statement more, when it changes.

### Starts that wait for an operator

Starts, Message starts and planned dates have the new error code `operatorNeeded`, with the status 503 and without `Retry-After`. It means that the engine cannot take the start before whoever runs the platform acts, so a program that repeats requests by itself should stop and tell somebody. The message says what is known of the start: that it is stored and is sent once the engine takes it, that neither the platform nor the engine knows it, or only that this request stored and started nothing. No migration belongs to it.

- Without a population, or while the engine stands still, `PUT` of a start, of a Message start and of a planned date was 500 `internalFailure`, and so was `GET` of a Message start.
- A stored start that the settings of the server keep back, or whose version the engine has not registered, was 503 `startUndecided` with `Retry-After`. A stored Message start in that state was told as `pending`, by `PUT` with 202 and by `GET` with 200.

### Planned dates whose ID another installation holds

Another installation in the same Namespace, or your own from before an update, can hold a planned date with the same `scheduleId` for the same process and version number. Yours is then [stored and starts nothing](../../../docs/BPM-PLATFORM-DEFINITION-SCHEDULING-SPEC.md#taken-schedule-id). Every request about it was 500 `internalFailure` before, the list of the version's planned dates included.

- `GET` and the list have the new status `idTaken`, with the field `cancelling`: a program that reads statuses has to take it.
- `PUT` and `DELETE` answer 409 with the new error code `scheduleIdTaken`. The planned date or its cancellation is stored all the same.
- A second `scheduleId` for the same date is refused while the first one's cancellation is [not confirmed](#planned-dates-that-were-cancelled), which here is until the ID is free. Start the process by hand then, or plan another date.
- A recovery Worker asks for such a date again, where it gave it up for good before. The log names it by `PlannedStartIdTaken` and says what to do.

No migration belongs to it.

### Planned dates that the engine does not have as stored

A planned date that the engine as it is set up cannot take, or that was changed, paused or deleted in Temporal, is [told in its place](../../../docs/BPM-PLATFORM-DEFINITION-SCHEDULING-SPEC.md#not-as-stored). Every request about it was 500 `internalFailure` before, and the list of the version's planned dates showed none of the others.

- `GET` and the list have the new statuses `unserved` and `unconfirmed`, with the field `cancelling`: a program that reads statuses has to take them.
- `PUT` and `DELETE` answer 409 with the new error code `scheduleNotInForce`. The planned date or its cancellation is stored all the same.
- The log names them by `PlannedStartUnserved` and `PlannedStartUnconfirmed` and says what to do.

No migration belongs to it.

### Correlated Messages of a version

A version offers each Message once, for its channel and correlation key, however many elements wait for it. This concerns every program that publishes one through Product 2, also after an update that replaced everything. No migration belongs to it.

- **The address** is `PUT /api/v1/definitions/{processId}/versions/{version}/correlated-messages/publications/{commandId}`. The former one, with the ID of an element before `publications`, is answered 404.
- **The body** needs `channel` and `correlationKeyId` beside `payload`, as `GET …/correlated-messages` gives them for the Message.
- **In the answers** the list `catches` takes the place of `catchEventId`. Each entry has the `elementId`, and `calledProcess` where another file brought the element.
- **What became of it** is told in `resolution` by other kinds than before. `capacity` and `infrastructureIndeterminate` are gone, and a strict reader of the former answers refuses the new ones:
  - `semantic` is the engine's own answer, which it keeps for the same `commandId`. Beside `committed`, `rejectedNoMatch` and `rejectedAmbiguous`, its `outcome.kind` can be `refused`, with the engine's `refusal` and in `target` the instance that still waits (`null` where none was chosen), `rejectedNoLongerWaiting` for an instance that went on or ended first, `rejectedInstanceFull` for one that still waits but takes nothing more until a service it waits for too has answered, or for a moment where it waits for none, and `rejectedKeyUnreadable` where an instance of the version waits with a key that has no text, with that instance in `target` (`null` where nobody could tell which). In all but `committed` no instance changed.
  - `notTaken` means that the engine had no room at that moment. Nothing changed, and the same request can be sent again. It was 503 `correlationUnavailable` before.
  - `notAccepted` means that this sending changed nothing and that the engine does not accept it as things stand, also because it stands still until an operator acts or no longer exists; `code` is for whoever runs the platform.
  - `held` means that the engine took the Message and stands still, or under the `code` `host.population.receiverUnanswered` that one step of it takes more than 15 minutes, which may end by itself. It decides once when it goes on, and the same request then tells how. `code` is for whoever runs the platform.
  - `indeterminate` means that nobody knows. Send the same request again: the engine does not deliver it twice. It was 500 `internalFailure` before.
- **The status** is `200` only where the Message was delivered. `rejectedNoMatch` and `rejectedAmbiguous` were `200` too, so a program that reads the status alone took them for a delivery. The body is the publication under each status, and [the specification](../../../docs/BPM-PLATFORM-MESSAGE-INGRESS-SPEC.md#correlated-messages-of-a-version) lists them: `409` where no instance was found, several were, or the one found could not take it, `422` where the engine refused it, and `503` for `notTaken`, `notAccepted`, `held` and `indeterminate`, with `Retry-After` where the same request again helps. A request that got no answer in time is `503` with the error code `engineUnanswered`. It was `500` before.
- **A publication whose outcome was unknown** is not repeated after the update. Only the engine kept it, and [the update replaces the engine](#what-an-update-replaces), with the instance that the Message may have reached. Repeat it before the update, at the former address with the same `commandId` and body.

### Versions without a diagram

`GET /api/v1/definitions/{processId}/versions/{version}/presentation` answers 404 with the new error code `noDiagram` where the file contains no drawing and the platform cannot draw it, as for a file with more than one process or with a call activity, and where the file's own drawing leaves out a part of the process. The message says which. It was 500 `internalFailure` before, with a line in the operator log at each look. No migration belongs to it.

### Incidents in called processes

A service task or Script that failed inside a called process now has [Retry and Cancel](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#incidents-in-called-processes). It was a notice without an action before. No migration of its own belongs to this; replace all servers and all recovery Workers together, as migration 0051 asks anyway.

- An instance with such a notice is told as one that could not be read until the recovery Workers have read it again, which begins at once. The log of the server names it once with "The incidents of a Process instance cannot be read". Nothing is lost and nothing has to be done.
- In the answers of `GET /api/v1/incidents` and of a single incident an incident and a notice, and in `GET /api/v1/work-tasks` a notice, have the new optional field `calledProcess`, and the notice reason `calledProcess` is gone. `hostingInstance.processInstanceId` and `incident.id.effectId.processInstanceId` can now differ. A strict reader of the former answer refuses the new one.
- Actions taken before are finished and recognized as before.
- The pages of an incident and of a Process instance ask the new route `GET /api/v1/definitions/{processId}/versions/{version}/calls/{calledProcessId}/{calledVersion}/{sourceSha256}` for the file of a called process. A server from before does not have it, and the page then says that the file could not be read.

### Retry cycles of Manual Tasks

The engine ignores `camunda:failedJobRetryTimeCycle` at a Manual Task and at its loop, [as CIB does](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-lim-0219--cib-reads-no-retry-cycle-at-a-manual-task). No migration belongs to it.

If you [go on all the same](#if-you-go-on-all-the-same):

- A version deployed earlier whose file states such a cycle can no longer be started: the start is refused with `host.deployment.programChanged`. Deploy the same file again and start the new version. The page of the version says so too, as of every version that the engine keeps otherwise than it now reads its file, unless the engine does not answer the page within a second.
- Its running instances go on with the cycle, as do its Timer starts and the callers deployed before. A Message start sent through Product 2 is refused like any other start, and an accepted one that is repeated keeps its answer.
- `GET /api/v1/definitions/{processId}/versions/{version}/notices` has the new optional field `isRegisteredOtherwise`, always `true`, for such a version.

### Scripts in instances with much text

A Script whose variables are together longer than 64 KiB [is given those whose names are written out in it](../../../docs/CIB-SEVEN-MIGRATION-GUIDE.md), where the step that leads to it was refused before. No migration belongs to it.

If you [go on all the same](#if-you-go-on-all-the-same), look for these instances before the update and use **Cancel Process** for them. The new engine would go on where the earlier one refused, which contradicts the history of the instance, so it cannot continue that instance.

- **Held steps:** look on the Incidents page for steps that are held because going on would have passed a limit of the engine. It concerns those that a Script follows. Allowing one more attempt before the update does not help, since the refusal stays in the history until the instance begins its next Run.
- **Signals:** an instance that refused the Signal of another one is not held. The Incidents page names it under "Signals that failed at their receiver" for 30 days, with too much data as the reason. That list keeps the newest eight causes and of each the last receiver, so it can miss some.
- **Messages:** an instance that refused a Message is not held either, and no list names it. Only the sender was told, by the answer `infrastructureIndeterminate` with the phase `targetDelivery`, which names the instance and gives no reason.
- Instances whose task was refused to the person who completed it are not affected: that left nothing in their history.

### Messages for an instance without a key

A step after which an instance would wait for a correlated Message is refused while the value of the correlation key is missing, empty or no text ([the rule and its cure](../../../docs/BPM-PLATFORM-MESSAGE-INGRESS-SPEC.md#a-wait-needs-its-key)). This concerns only versions of a profile that reads modeled correlation keys, as `bpmn-2.0.2` does, also after an update that replaced everything: a model whose key is filled only while the wait is already open can no longer be started without it. Assign the number first, then wait.

If you [go on all the same](#if-you-go-on-all-the-same), use **Cancel Process** before the update for each instance that waits, or ever waited, without its key. The new engine refuses a step that the earlier one carried out, so it cannot continue that instance.

For every update:

- A held step can have the new reasons `scriptVarUnnamed`, `tooMuchForScript` and `keyUnusable`. A refused completion, start or Message and a failed Signal can have `tooMuchForScript`, `keyMissing`, `keyEmpty` and `keyNotText`. A strict reader of the former answers refuses them, so replace all servers and recovery Workers together.

### Lists read by what changed

The recovery Workers no longer ask the engine about every open instance again and again for the lists of tasks and incidents. They read [Temporal's list of running instances](../recovery-worker/README.md) and ask only for those that changed, and one question brings the tasks, the incidents, the execution and the steps of an instance. Migration 0052 adds the tables for it and drops those of the former rounds, with everything the lists had. Stop all servers and recovery Workers, as always; an earlier server refuses to run on the new epoch.

- **The lists fill anew after the update.** They are unavailable until the first look of a recovery Worker, a moment after its start. From then on they show what has been read and [tell the others as not read yet](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#instances-a-list-could-not-read). A search says meanwhile that instances are missing. Claims, completions and the history are kept, and an entry that is not in the list yet can be opened by its link.
- Both lists have the new optional field `everyInstanceAskedSinceEpochMs`, which says [since when every instance was asked itself](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#how-old-a-list-is). A strict reader of the former answers of `GET /api/v1/work-tasks` and `GET /api/v1/incidents` refuses it.
- `PLATFORM_PROJECTION_REFRESH_AFTER_MS` is now the shortest pause between two looks. A value below 5000 is refused, and the recovery Worker does not start. Raise it before the update.
- In the log of a recovery Worker the families `instances.look` and `instances.reading` take the place of `operate.incident-snapshot`, `operate.replaced-snapshots`, `work.snapshot`, `work.replaced-snapshots`, `operate.committed-execution` and `operate.flow-node-occurrence`. An alarm on one of these names has to be changed.
- The migration also writes the instance into every stored audit event of a committed action and builds two indexes over them. Both tables are read once for it.
- From then on the database refuses a committed action's event without its instance (`work_audit_outbox_hosting_check` and `operate_incident_action_audit_outbox_hosting_check`). Both rules are `NOT VALID`: they hold for every row that is written from now on, the rows of before are not checked, and nothing ever validates them. No version of the platform stored such an event without its action or deletes an action, so an old row breaks the rule only where somebody deleted from `work_completions` by hand. The update leaves it as it is. It stays in the audit history and marks no instance as acted on, as before. If its event was not delivered yet, its delivery is refused from then on: the event never gets marked as delivered, and the recovery log has a `recoveryFailure` of `work.audit` with the code 23514 again and again. Look for such rows after the update. Without a result there is nothing to do; otherwise write the instance that `event_json` names into each: `SELECT ordinal, delivered, event_json FROM bpmn_platform.work_audit_outbox WHERE action_outcome = 'committed' AND hosting_process_instance_id IS NULL`.
- Rows of instances that an earlier version gave up for the lists are deleted, so those instances are read again.
- **The histories are kept.** Until an open instance was read for the first time after the update, its page is unavailable and the step metrics of its version leave it out and say so; ended instances are there at once. Only where a version has no instance that was read or has ended are its metrics unavailable until then. From then on they no longer go away while many instances run: a look at Temporal's list confirms all that did not change.
- An execution or steps that an earlier version gave up stay given up and stay on the Incidents page. Their reason and evidence move from `recovery_leases` to the new table `operate_history_faults`. Such an instance no longer stands still in the lists: its tasks and incidents are read on.

### Services that do not answer

The Incidents page now names the steps whose service is called again and again [without an answer in time](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#steps-no-worker-has-taken). No migration belongs to it.

- In `GET /api/v1/incidents` a line of `untakenSteps` can have the new `reason` `unanswered`. A strict reader of the former three refuses the answer. The `since` of such a line is a time at which the step surely waited already, and it moves on while the service stays silent.
- Replace all servers and recovery Workers together. A server of the version before cannot read what a new recovery Worker stored of such an instance, and its list tells the instance as one whose state cannot be read, until that server is replaced.

### Starts without an answer in time

`PUT` of a start, and `PUT` and `GET` of a Message start, that get no answer within 24 seconds are answered 503 `startUndecided` with `Retry-After`. They were 500 `internalFailure` after 30 seconds before, whose message said that the start may still take effect. The same request again cannot start a second instance, so a program should send it again after the seconds of `Retry-After`. No migration belongs to it.

`GET` of a Message start whose `PUT` the same server still works on is answered 503 `startUndecided` too. It was 404 `notFound`. With several servers, a 404 can still come from one that does not know of the `PUT`: send the same `PUT` again.

### Tasks and actions without an answer in time

While the engine does not answer for an instance, opening, claiming, giving back, freeing and completing one of its tasks is answered 503 `workSnapshotUnavailable` after 24 seconds. It was 500 `internalFailure` after 30 seconds before, whose message said that it may still take effect, although nothing had been stored. Send the same request again later. A completion that is stored and has no answer yet is 202 `indeterminate` instead of that 500, and so are the actions on incidents, held steps and instances in local mode. No migration belongs to it.

- **How a program learns the end of a 202.** Send the same request again under the same identifier, as often as you like: it is never carried out twice. The answer stays 202 while the end is open, and is 200 once it is known, also where the engine refused it: `state` tells which.
- **A second completion of a task whose first one is not decided** is refused with the code `completionUnderway`, with the status 409 as before, where it was `conflict`. Nothing of it was stored or sent. Do not take a new `actionId` for the same completion: the one of the first tells how it ended. A strict reader of the former answer refuses the code.

### Other requests while Temporal does not answer

While Temporal itself gives no answer, the requests below are answered at the latest 24 seconds after they came in, in words of their own. Before, they were 500 `internalFailure` after 30 seconds, whose message left open whether anything had happened. No migration belongs to it.

- **The failing instances**, `GET /api/v1/failing-instances`: 503 `engineUnanswered` with `Retry-After`, where nobody can say whether there are any. It can come after ten seconds already, since Temporal gets no longer for its lists. A strict reader of the former answers refuses the code.
- **Holding or resuming a timer**, `PUT …/versions/{version}/timer-start`: 200 with the timer and `pending` `true`, as where the engine refuses a connection. What is wanted is stored, and the platform orders it from the engine until that confirms it. A deployment of a version with a timer is 201 with such a timer, where it was that 500 although the version was deployed. A timer that had ended is 503 `engineUnanswered` with `Retry-After` where the engine does not tell whether it runs again, as it can after it was put back: nothing was changed, and the same request can be sent again. The code is new there, so a strict reader of the former answers refuses it.
- **Planned starts**, under `…/versions/{version}/schedules` and `…/schedule-occurrences`: 503 with `Retry-After` and one of two codes that are new there. `engineUnanswered` means that nothing was planned, or that nothing could be read. `startUndecided` means that the planned start or its cancellation is stored and the engine has not confirmed it: the same request again tells how it stands and does nothing twice. The same two answers replace 500 `internalFailure` where the call of the engine failed, as while nobody can connect to Temporal. A strict reader of the former answers refuses both codes. A planned start that somebody cancels or removes while its request waits is told as it stands by then.
- **A correlated Message**, `PUT …/versions/{version}/correlated-messages/publications/{commandId}`: 503 `engineUnanswered` with `Retry-After`, as before, and now after those 24 seconds.
- **What no waiting ends** stays 500 `internalFailure` in the requests about failing instances and planned starts, as a fault of the program or credentials that Temporal refuses. The log of the server has the reason. Do not let a program repeat such a request. A planned start or a cancellation that is stored is the exception: it is 503 `startUndecided` whichever call of the engine failed, since it can still take effect. The same request again does nothing twice, but a program that gets this answer for many minutes should stop and tell whoever runs the platform. A client certificate that Temporal refuses looks like a Temporal that is away, so it is 503 as well.

### Completions of an instance that waits for a service

The `engineResult` of a refused completion with the kind `notTaken` can have the new member `waitsForService`, which is always `true`: the instance takes the completion only after all its services have answered. A strict reader of the former answer refuses it. No migration belongs to it, and refusals stored before keep their words. Replace all servers and recovery Workers together, since one of the version before takes a completion stored with the new member for damaged. So does the version before if you go back to it, which therefore needs the [backup from before the update](../../../docs/BACKUP-AND-RESTORE-GUIDE.md#taking-a-backup). Reload the pages that are open.

### Steps that are due and wait

Migration 0053 adds a column for the due steps of an instance that wait, each with why. It changes no row, and a row from before the update says that no step of its instance waits. Stop all servers and recovery Workers, as always; an earlier server refuses to run on the new epoch.

- `GET /api/v1/incidents` has the new optional field `waitingSteps`, present while it names an instance with such steps, or one of which this cannot be told. A strict reader of the former answer refuses such an answer, and so does a page that was opened before the update until it is reloaded.

### A look at the action history that cannot be answered

`GET` of the incident audit and of the Work audit answer 503 `operatorNeeded` where the history [cannot be shown](#damaged-entries-of-the-action-history-are-marked) because nobody can tell which of its records is right or because the database took too long to read it, and in local mode while an event that cannot be read waits for its delivery. That was 500 `internalFailure`. In local mode claims, releases and completions no longer get this 503. No migration belongs to it.

### Damaged entries of the action history are marked

One damaged entry no longer closes the action history, the operator history of an instance and its export. Every whole entry is shown, [each damaged or missing one is marked](../../../docs/BACKUP-AND-RESTORE-GUIDE.md#when-entries-of-the-action-history-are-damaged) and a sentence on top counts them. Entries that the recovery Worker has not copied in time are shown and marked too, where 503 came before.

Migration 0054 adds the small table `action_history_checks` for the daily check. It touches no table of the history and locks none. Stop all servers and recovery Workers, as always; an earlier server refuses to run on the new epoch. The recovery Workers begin the first check as soon as they start, and it reads the whole history once.

- `GET` of the incident audit and of the Work audit, and both lists of the operator audit export, have the new mandatory members `marks` and `completeness`. A strict reader of the former answers refuses them, and a reader that ignores them takes an incomplete history for a whole one.
- The name of an export with gaps begins with `operator-audit-INCOMPLETE-`.
- `recovery` in `GET /api/v1/history-losses` has the new mandatory member `actionHistory`.
- Reload the pages that are open, since one from before the update refuses these answers.

### Messages refused because an instance did not answer

The Incidents page names [the instance and the Message](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#steps-the-engine-fails-to-carry-out), and says what to do. No migration belongs to it.

- Replace the engine Workers first and the servers last. A new server beside an old engine Worker says that the engine gave no answer, whether Messages and new starts go on or not, until the Workers are replaced.
- `GET /api/v1/failing-instances` has new members in `engine.ingress`: `unansweredMessages`, `unansweredSince`, and `asked` and `message` where the engine waits for an instance. A strict reader of the former answer refuses the new one.

### Steps whose Worker is lost at each call

The Incidents page now names the steps whose calls end again and again [because the program behind the handler ended or hangs](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#steps-no-worker-has-taken). No migration belongs to it.

- In `GET /api/v1/incidents` a line of `untakenSteps` can have the new `reason` `workerLost`. A strict reader of the former four refuses the answer, and so does a page that was opened before the update until it is reloaded.
- The recovery Worker now [ends itself when it hangs](../recovery-worker/README.md#when-it-hangs). `compose.yaml` gives it an init process for that. A container of your own needs one too, and [more time to stop](../recovery-worker/README.md#stopping-it) than Docker's 10 seconds, or an update can cut off what the Worker has under way.
- Replace all servers and recovery Workers together. A server of the version before cannot read what a new recovery Worker stored of such an instance, and its list tells the instance as one whose state cannot be read, until that server is replaced.

### Instances and step metrics while the engine is silent

With a shared database `GET` of the execution of an instance and of the step metrics answer 200 with the last state that was read, however old it is. Above `PLATFORM_PROJECTION_MAX_AGE_MS` that was 503. No migration belongs to it.

- A program that took a 200 for a present state must now compare the three headers `Bpmn-Projection-Now-Epoch-Ms`, `Bpmn-Projection-Observed-After-Epoch-Ms` and `Bpmn-Projection-Max-Age-Ms`, which each such answer had before too ([contract](../../../docs/BPM-PLATFORM-SHARED-PERSISTENCE-AND-PROJECTION-PROPOSAL.md#projection-backed-read-contract)). An export is still refused above that age, and so is the page of an instance whose history was never read whole.
- The step metrics are no longer 503 because of one instance whose steps were not read in full, that nobody has read since an update, or whose stored steps are damaged or not counted yet: they leave it out, and `notYetCounted` in their population counts it, which until now counted new instances alone. Whoever adds up these numbers has to look at it.
- The step metrics have the new optional field `aged` in their snapshot while an instance that goes on is so old. A strict reader of the former answer refuses it, and so does a page that was opened before the update until it is reloaded.

### Planned dates that were cancelled

Migration 0055 frees the date of every planned start that was cancelled, those of before the update too: it [can be planned again](../../../docs/BPM-PLATFORM-DEFINITION-SCHEDULING-SPEC.md#planning-a-date-again) with a new `scheduleId`. That was 409 `conflict` before. It changes no row and builds one small index in the place of another. Stop all servers and recovery Workers, as always; an earlier server refuses to run on the new epoch, and in local mode on a `definitions.sqlite` that this version has opened.

- A program that plans its dates with a new `scheduleId` at each run now plans a date again that somebody cancelled. Give each date a `scheduleId` of its own: then `PUT` answers `cancelled` for it and plans nothing.
- The list of a version can hold several entries with the same `dueAt`, at most one of which is not `cancelled`. A program that looks a date up has to read `status` as well.
- The messages of 409 `conflict` now say what to do in each case. Status and code are as before.

**Instances that no list showed.** Where the timer of a process is active, it also starts the dates for which somebody had planned a start and cancelled it. Until now such an instance ran unseen: it was in no list, its tasks were in no inbox, its incidents were not told, and no page said that anything was missing. The same happened where a planned start was refused, missed or not confirmed while the timer or another planned start began the instance of its date. Now it stands in the lists about half a minute after it began, like every [instance the engine began by itself](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#instances-the-engine-began-by-itself).

If you [go on all the same](#if-you-go-on-all-the-same), such an instance that began within about the last two days gets into the lists within a day. For older ones [begin the search for instances anew](../../../docs/BACKUP-AND-RESTORE-GUIDE.md#beginning-the-search-for-instances-anew). Old tasks can appear in the inbox then. If somebody started the process by hand because the instance seemed to be missing, there are two: compare them before anybody works on their tasks, and use **Cancel Process** for the one too many.

### Finding what has to be read

With migration 0056 the recovery Workers find the open instances that have to be read by indexes, where they went through all of them before, and a whole look at Temporal's list can be stored with more than about 150,000 open instances, where the last statement of a look took longer than 2 minutes at 450,000, far above its limit. No answer, page or setting changes, and local mode has no part in it.

Stop all servers and recovery Workers, as always. The migration writes the table of the readings anew, with one short row for each open instance, and builds nine small indexes; the tables of the instances and of the audit events are not written. It holds all of them until it is done, which took 1 second with 50,000 open instances, 4.4 with 450,000 and 4.7 with 900,000 on a small machine (measured on 2027-01-01). An earlier recovery Worker that still runs then reads nothing any more and reports that `open_instances_without_part` does not exist.

If you [go on all the same](#if-you-go-on-all-the-same), every open instance is read anew after this update, as after each one. Until then the lists show what they had, and they do not count as old for it: only the last line below a list, "Every Process instance behind this list was checked by itself at … or later", tells. Once it names a time after the update, all have been read anew.

### Processes that begin with a Message

With migration 0057 a model whose Message start names its Message without an Operation can be deployed, as nearly every model made for CIB Seven. It was refused with `platform.messageStartChannel` before, so deploy such a model again. The migration lets two columns of the stored Message starts be empty and reads that table once. It changes no row, and what was stored before keeps its Interface and its Operation. Stop all servers and recovery Workers, as always; an earlier server refuses to run on the new epoch, and in local mode on a `definitions.sqlite` that this version has opened.

- `startCapabilities` of a version and `messageStart` of a publication have a second kind of `channel`, `{ "kind": "directMessage", "messageId": … }`. A program that reads `interfaceId` or `interfaceOperationId` has to look at `kind` first.
- `GET /api/v1/definitions/{processId}/versions/{version}/notices` has the new optional field `messageNames`, with the names of the Messages that start the process.
- The refusals `message.unspecified`, `message.unnamed` and `message.duplicateName` now say what to change in the model. Their codes are as before.

Stop every recovery Worker of the version before, and start servers only after that. One that goes on running cannot read a start by a Message without an Operation, nor a start by hand or a planned start of a version that begins with such a Message. It gives up the recovery of each for good as `storedCorruption`, and no new Worker takes that up again. A start that was stored and whose server then ended before it was sent, or before its answer was recorded, is then carried on only when the same request is sent again under its own identifier (`publicationId`, `startId` or `scheduleId`). In the prescribed order nothing is lost: such starts exist only once a server of this version runs, and every recovery Worker of the version before has stopped by then.

### Who started an instance

With migration 0058 the platform stores who started an instance, and its page tells the operations group. Nobody knows that of an instance from before, so its page says "Who started it is not known". That is not the same as an instance that a date or a Timer began, of which the page says so. The migration adds two columns to the stored starts and one to the stored Message starts, all empty. It reads both tables once and changes no row.

- `GET /api/v1/process-instances` has the new optional field `startedBy` for the operations group. A program that refuses fields it does not know has to learn it first.
- A start, or a Message start, that another person repeats under the same `startId` or `publicationId` is now answered with 409, also with the same details. A program whose starts are repeated by a second one has to send both under the same user. Starts from before the migration can still be repeated by anybody.

Stop all servers and recovery Workers, as always. An earlier server refuses to run on the new epoch, and in local mode on a `definitions.sqlite` that this version has opened. An earlier recovery Worker that still runs stores the instances it confirms without their starter, so their pages say that it is not known. After a [restored database](#after-a-restore) it can also leave a wrong name: it does not notice that the engine held a start already, and leaves the name of whoever repeated it.

### Tasks that an operator frees

An operator can [take a claimed task from its holder](../../../docs/BPM-PLATFORM-HUMAN-WORK-SPEC.md#who-holds-a-task-and-how-an-operator-frees-it). No migration belongs to it.

- **Replace all servers and recovery Workers before anybody frees a task.** One of the version before cannot read that entry of the action history and stops delivering the history of all tasks until it is replaced.
- The action `release` in the audit can have the new member `heldBy`, and a release that is refused while a completion is on its way has the code `completionUnderway`, with the status 409 as before, where it was `conflict`. A strict reader of the former answers refuses them.

### Tasks for which the model names no group

The operations group now [sees, claims and completes](../../../docs/BPM-PLATFORM-HUMAN-WORK-SPEC.md#a-task-for-which-the-model-names-no-group) them. Migration 0059 belongs to it. Stop all servers and recovery Workers, as always.

- Look at Work once after the update: tasks that waited unseen until now stand in the inbox of every member of the operations group. Nobody else sees them, so [check that somebody is in that group](#deploying-and-planning-need-the-operations-group).
- A task that has a form field and no group was only a notice so far. The migration takes these notices out of the stored readings, as a server of this version would take the whole instance for unreadable. The task itself appears once the recovery Workers have read its instance anew, as they do with every open instance after an update. Until then an instance that had no other task and no other notice counts among those that the list says were not read yet. Of one that had others, these stay in the list, which neither names the missing task nor counts as old. The operators' new tasks are all there once the last line below the work list, "Every Process instance behind this list was checked by itself at … or later", names a time after the update. The list of claimed tasks has no such line. Nothing is lost and nothing has to be done.
- That takes as long as reading all open instances, in the order of their identities and not by urgency. One recovery Worker reads four at a time: 300,000 take about an hour where a reading takes 50 ms, and about four hours where it takes 200 ms (derived). Another recovery Worker reads four more at a time.
- In the answers about tasks `metadata` can have a `form` without an `assignment`, and the notice reason `formWithoutGroup` is gone. A strict reader of the former answer refuses the new one.

### A look at the action history no longer compares all of it

A look compares the newest 10,000 entries and those that it shows, and the daily check all others. Before, every look compared everything and was refused from about 900,000 entries on. The sentence on top of each history says [what was compared and when](../../../docs/BACKUP-AND-RESTORE-GUIDE.md#how-long-the-action-history-takes).

`completeness` of the incident audit, of the Work audit and in the operator audit export has the new optional member `older`. It is there once a history has more than 10,000 entries. The new optional member `incompleteIndexes` is there once the daily check found an index that lacks entries. A strict reader has to accept both. `recovery.actionHistory` in `GET /api/v1/history-losses` is never null any more and has the new mandatory members `unmarked`, `indexLosses`, the indexes that lack entries, and `uncountedTables`, the tables whose indexes could not be counted. Before the first check of both histories has ended, its `checkedAt` is null and only `isLate` stands beside it. Reload the pages that are open.

Migration 0060 adds the small table `action_history_damage` with the numbers of the damaged and missing entries that the daily check of the action history found, and seven indexes on the tables of that history. They are built while the migration runs, which reads each of these tables once per index, and take room on the disk. With 13 million entries of task actions and 1.3 million of operator actions, the largest index took 37 seconds and the whole migration 108 to 138 (hosted runner with 4 processors, 2027-01-01). Each index may take five minutes, which gets tight from about 80 million entries on (derived). If one takes longer, the command fails and this migration has changed nothing. [Build the indexes before the update](#building-the-indexes-of-the-action-history-before-the-update) then. Stop all servers and recovery Workers, as always; an earlier server refuses to run on the new epoch. No entry is changed. The recovery Workers check the whole history anew as soon as they start.

**Note the numbers that the page Incidents shows for the action history before you update.** The results of the earlier checks are deleted, since they did not say which entries are damaged, and the page tells nothing of that damage until the first new check of both histories has ended.

#### Building the indexes of the action history before the update

With about 80 million entries or more, build the indexes while the version from before the update still runs. Nobody has to wait for that, no limit of time applies, and the migration leaves out those that it finds. Run this with `psql`, as the role that runs the migrations and not in one transaction. Each statement may take many minutes:

```sql
SET statement_timeout = 0;
CREATE INDEX CONCURRENTLY IF NOT EXISTS audit_work_actor_kind_ordinal_idx ON bpmn_platform.audit_work_events (actor_id, action_kind, ordinal);
CREATE INDEX CONCURRENTLY IF NOT EXISTS audit_incident_actor_kind_ordinal_idx ON bpmn_platform.audit_incident_events (actor_id, action_kind, ordinal);
CREATE INDEX CONCURRENTLY IF NOT EXISTS audit_incident_kind_ordinal_idx ON bpmn_platform.audit_incident_events (action_kind, ordinal);
CREATE INDEX CONCURRENTLY IF NOT EXISTS audit_work_task_process_ordinal_idx ON bpmn_platform.audit_work_events (task_process_instance_id, ordinal);
CREATE INDEX CONCURRENTLY IF NOT EXISTS audit_incident_process_ordinal_idx ON bpmn_platform.audit_incident_events (incident_process_instance_id, ordinal);
CREATE INDEX CONCURRENTLY IF NOT EXISTS work_audit_outbox_host_ordinal_idx ON bpmn_platform.work_audit_outbox (hosting_process_instance_id, ordinal);
CREATE INDEX CONCURRENTLY IF NOT EXISTS operate_incident_action_audit_outbox_host_ordinal_idx ON bpmn_platform.operate_incident_action_audit_outbox (hosting_process_instance_id, ordinal);
```

Then ask for those that are not finished, since a statement that was interrupted leaves its index behind, which nothing uses:

```sql
SELECT indexrelid::regclass FROM pg_index WHERE NOT indisvalid;
```

Drop each of these seven that the answer names with `DROP INDEX CONCURRENTLY`, and run its statement again. Update once the answer is empty. The update looks at all seven: if one is unfinished or has other columns, it ends with [the code `P0001`](#when-the-command-fails) and migration 0060 has changed nothing. The log of the PostgreSQL server names the index. Drop it, build it again and run the update again.

A database from before migration 0052 lacks the column of the last two, so these two statements fail there. The update builds both, and if that takes too long, it ends at migration 0060 with all before it carried out. An update that ended there goes on the same way: run the statements, now with the platform stopped, and then the update again.

### Messages and Signals sent by their names

With migration 0061 a program can send a Message by its name, to an instance that waits for it or to a process that begins with it ([`PUT /api/v1/messages/{commandId}`](../../../docs/BPM-PLATFORM-MESSAGE-INGRESS-SPEC.md#messages-sent-by-their-names)). An operator or a program of the operations group can send a Signal to everybody who waits for it ([`PUT /api/v1/signals/{commandId}`](../../../docs/BPM-PLATFORM-MESSAGE-INGRESS-SPEC.md#signals-sent-by-their-names)). The migration adds one empty table for both with two indexes and is done at once, whatever else is stored. Stop all servers and recovery Workers, as always; an earlier server refuses to run on the new epoch, and in local mode on a `process-instances.sqlite` that this version has opened.

- A Message or a Signal that is sent while the servers are stopped gets no answer, and its sender sends the same again under the same identifier. What the engine took before the stop is delivered once all the same.
- The recovery Workers have one more family, `operate.sent-messages`. It asks the engine for Messages and Signals whose sending told no answer.
- The table grows by one row for each Message and Signal and is not cleaned up yet: plan about 1 GB for a million, with its indexes (calculated). A Signal that many did not take needs more, since its row names each of them: about 192 KB before PostgreSQL compresses it where 870 instances with UUIDs failed, and 384 KiB at most. One such Signal an hour is about 1.7 GB a year (calculated). The rows hold the names of Messages, Signals and variables, business keys, who sent them, the identifiers of the instances that a Message reached or that did not take a Signal, and no value.
- The service failures in the log have two more families, `sentMessage` and `sentSignal`.

### Deploying and planning need the operations group

Only the operations group now [deploys a model, plans or cancels a start for a date and sends a Message to a waiting instance](../../../docs/BPM-PLATFORM-HUMAN-WORK-SPEC.md#current-actor-and-authorization). No migration belongs to it.

- **An installation that sets `PLATFORM_OPERATIONS_GROUP_ID` or `PLATFORM_FAKE_ACTOR_GROUPS_JSON`, or both,** checks before the update that the group of the first stands in the list of the second. Neither follows the other: without a setting the group is `operators` and the list `["reviewers","operators"]`, so an installation that sets only the first one is concerned too. Where the group is missing, nobody can deploy any more: `POST /api/v1/definitions` answers 403 `forbidden`, and so do `PUT` and `DELETE` of a planned start and the `PUT` of a correlated Message. An instance that waits for such a Message then goes on waiting, nobody sees a task for which the model names no group, and nobody can free a task that somebody else has claimed. With neither setting there is nothing to do.
- **After the update** `GET /api/v1/me` must answer `"isOperator": true`. A server whose person is outside the group says so at its start with the line `nobodyIsOperator` on standard error.
- Starts that are planned already still run on their dates, whoever planned them.

### Tasks for one person

A task with an assignee now [belongs to that person](../../../docs/BPM-PLATFORM-HUMAN-WORK-SPEC.md#a-task-whose-model-names-a-person) from its beginning: they see and complete it, and nobody could before. Migration 0062 of [the next section](#processes-that-ask-who-started-them) belongs to it too: after a new epoch the recovery Workers read every open instance anew, which is how these tasks appear. Stop all servers and recovery Workers, as always.

- Look at **Claimed tasks** once after the update. Tasks for people who have left, or for a name that nobody has, stand there and wait until an operator frees them.
- Until the recovery Workers have read an instance anew, which takes as long as for the tasks without a group, its task still stands among those that cannot be shown, with the note that it was not read since the update. Change no model for it.
- The notice `platform.taskWithoutGroup` has the `detail` `assignee` where the task is for a person. The notice `platform.taskForOnePerson` is new, and so are the optional members `lostByRelease` of a task and `beforeUpdate` of an entry that cannot be shown. A program that refuses what it does not know has to learn them first.

### Processes that ask who started them

A model whose start Event has `camunda:initiator="starter"` now finds [the name of whoever started the instance](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-ext-0062--a-processs-camundainitiator-variable-holds-the-starting-user) in that variable, for a start by hand and for a published Message start. It was empty before, and models without the attribute work as before. Migration 0062 belongs to it. It changes no stored row, and only raises the epoch.

- **Stop every recovery Worker of the version before, and start servers only after that.** One that goes on running takes a stored start that holds the name for damaged, ends it for good as `integrityFailure` and never sends it, and a repeat with the same `startId` or `publicationId` starts nothing either. The new epoch keeps such a Worker from starting, also after a crash or from an old container, but one that runs compares the epoch only after something of its work failed. In the prescribed order nothing is lost, since such starts exist only once a server of this version runs.
- **Do not go back to the version before.** It refuses to run on the new epoch, and in local mode on a `definitions.sqlite` that this version has opened. Changing the epoch by hand would let it end such starts.
- **Check before the update whether programs start such processes.** A program behind a gateway is signed in under its own name, and that name is then the starter. Where a portal or an interface starts a process whose task has `camunda:assignee="${starter}"`, each such task belongs to the program: nobody signs in under its name, the group sees nothing of the task, and an operator has to free each one under **Claimed tasks**. Before the update the whole group saw them, since the name was empty. So first change the model in one of two ways. Leave the assignee out, and the group sees the tasks as before. Or let the program send the person in a variable of its own, such as `requestedBy`, and write `camunda:assignee="${requestedBy}"`. Instances that run already are not affected.
- **A start that itself gives a value to that variable is refused** with `startStarterGiven` and the advice to leave the value out. Change programs that do so before the update.
- **A task for the starter, `camunda:assignee="${starter}"`, belongs to that person** from its beginning. So far the name was empty and the whole group of the task saw it; now its colleagues see it only after the person or an operator has freed it. Instances from before the update keep the empty name.
- A start that was stored before the update is sent as it was accepted, without the name, and its repeat is answered as before.
- The notice `engine.starterNotGiven` is new. It names a start at which the variable stays empty all the same, and what to change in the model.
- The name is a value of the start like any other. So it also stands in the Event History of the instance in Temporal, for everybody who may open Temporal, and for as long as Temporal keeps that history.

### People who sign in

A shared server can now take from a web server in front of it who sends each request, so that people work under their own names. The [sign-in guide](../../../docs/SIGN-IN-GUIDE.md) says how to set that up, how to check it, and in which order an installation changes to it. No migration belongs to it.

- **A shared server does not start any more without `PLATFORM_IDENTITY`.** Set `PLATFORM_IDENTITY=singleUser` before the update, and everybody is the one configured person as before. The project's `compose.yaml` has the setting.

### How long ended instances are kept

The page of each version now says how long its model lets [ended instances](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-ext-0081--product-2-reads-the-days-of-history-that-a-process-names) be kept. Nothing is deleted yet. Migration 0063 belongs to it. It adds one table about the stored versions and changes no other. Stop all servers and recovery Workers, as always.

- **Ask everybody to reload the pages that are still open from before the update.** Such a page cannot read the answer to a deployment any more. It shows an error although the version is stored, and whoever tries again has two versions.
- The recovery Workers read the file of every stored version once after the update. Until then the page says that nobody has read it yet. It goes on saying that the files cannot be read where the engine refuses them as it is set up now; those are tried again once a day.
- **Look at the versions whose page says that their days were not understood.** They were accepted under the profile `bpmn-2.0.2` with a value such as `P1Y`. Write whole days into the file, such as `P365D`, and deploy it again, so that new instances have days. Those of the old version will stay.
- **Look at the versions with days too,** above all at `0`, which means that an instance may go as soon as it has ended, and at 180, which many models carry only because CIB Seven demands a value. The days of a stored version cannot be changed later: another number needs a new version, and the instances of the old one keep theirs.
- The answers to a deployment and of `GET /api/v1/definitions/{processId}/versions/{version}/notices` have the new field `historyDays`, and the notices `reader.historyDaysNotUnderstood`, `reader.historyDaysNameNotRead` and `reader.historyDaysOfOtherProcess` are new. A program that refuses what it does not know has to learn them first.

The page Incidents now tells the operations group [how many ended instances are past those days](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#deletion-of-ended-instances) and which ones stay because their days were not understood or not read. Migration 0064 belongs to it. Nothing is deleted yet, and nobody can turn that on.

- **The days count from the update for every instance that ended before it.** Nobody noted until now when an instance ended, so a recovery Worker gives each of them the time at which it finds it. None is kept shorter for that, and all are kept longer than their model says. The time is that of the database's clock.
- **The migration holds up every start and every step while it looks at all instances,** which took 2 seconds beside 1,450,000 (measured on 2027-01-02).
- The page names the last 20 changes of the setting. All of them stay in the database, with who made them: `SELECT revision, convert_from(actor_id, 'UTF8') AS actor, to_timestamp(changed_at_epoch_ms / 1000.0) AS changed, is_on, default_days FROM bpmn_platform.operate_history_deletion_changes ORDER BY revision;`
- The page shows its first numbers only after that, and the database does more for that while. Each of these instances has its row written once anew, a thousand at a time. For a million of them that took 5 minutes and added about 6 GB to PostgreSQL's write-ahead log (hosted runner with 4 processors, 2027-01-02). Plan for it where the log is archived or sent to a replica.
- The operations group can already set a default for models that name no days. It has no effect but on these numbers.

Migration 0065 prepares the lists and the starts for [instances that were deleted](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#deletion-of-ended-instances). No version can delete one yet, so nothing looks different.

- **It holds up every start and every step while it looks at all instances,** like migration 0064, and builds the index of the ended ones anew.
- Each [released instance](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#releasing-them) is asked for once more, also where the release is years old, since nobody noted until now when the engine last answered. One that runs in Temporal after all is then named on the page Incidents.
- Nine answers of the interface can be 410 with the new code `instanceDeleted` once an instance was deleted: those to a start, a Message that starts, a task, a claim, a completion, an incident, an operator's action, the execution and the waiting steps. A program that refuses a code it does not know has to learn it before the first release that deletes.

Migration 0066 adds an index of the leases of items of which an attempt settled nothing. After an outage of the engine the recovery Workers find those at once, however many others were listed meanwhile. It holds up the recovery Workers while it builds the index, and no start and no step.

### Open tasks and who holds them

Migration 0067 stores beside each open task who may see it, who holds it, where it stands in the list and what a search looks at, so that the list of open tasks can be read page by page. It fills nothing in: every open instance counts as not read yet.

- **Until the recovery Workers have read an instance anew, its tasks are missing in the lists,** and each list says how many instances were not read yet. With very many open instances that takes long, so plan the update for a time at which nobody works. A task itself, its claim and its completion stay reachable by its address.
- **Stop every server and recovery Worker of the version before, as always.** A server that goes on running would claim and free tasks without writing beside them who holds them, until the next reading of the instance. A recovery Worker that goes on running can store no open task any more.

Migration 0068 adds one column, in which the recovery Workers keep up to when they asked Temporal what has ended. It changes no stored row and holds up nobody.

### A Retry beside a cancellation

While [a cancellation of an instance has no final result](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#a-cancellation-comes-first), Product 2 takes no new Retry and no new permission for one more attempt of that instance any more. No migration belongs to it.

- The answer is 409 with the new code `cancelUnderway`, where such an action was taken before. Nothing of it is stored or sent. A program that repairs incidents reads in the history of operator actions whether the cancellation has its end, and then gives the action under a new action ID. A strict reader of the former codes refuses the new one.
- Ask everybody to reload the pages that are still open from before the update, since they cannot read that code.

### The step time of the ingress

The one Workflow through which every start and every Message passes may take 30 seconds for a step, no longer 10, so a small Worker gets on after a restart. That holds for an engine that is set up with this version. One that was set up before [keeps its 10 seconds](../../../docs/TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#workflow-chain-capacity) for good, and there the cure stays [a whole processor for each Worker](../../../docs/ARCHITECTURE.md).

## Tests

The ordinary package loop is database-free:

```sh
./scripts/pnpm.sh --filter @bpmn-lean/platform-postgresql-migrate test
```

The explicit PostgreSQL 18 witness is separate:

```sh
./scripts/with-postgresql-18.sh ./scripts/pnpm.sh --filter @bpmn-lean/platform-postgresql-migrate test:postgresql
```

[The architecture](../../../docs/ARCHITECTURE.md#applications) owns the application boundary, and [the shared persistence proposal](../../../docs/BPM-PLATFORM-SHARED-PERSISTENCE-AND-PROJECTION-PROPOSAL.md#schema-and-migration-contract) owns migration semantics and exclusions.
