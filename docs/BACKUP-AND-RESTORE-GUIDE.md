# Backup and restore

This guide is for whoever operates Product 2. It says what to back up, what may be put back together, and what to do after a restore, in the order in which one acts. The rules behind it are in the linked specifications.

Two stores belong together. **Temporal** has the engine: every running instance with its state, and the versions they run. **Product 2's database** has what people see and do: the files of the definitions, the lists, the histories read so far, the claims of tasks and the records of who did what. Product 2 can find again in Temporal much of what it lost. Temporal can find nothing again in Product 2.

## Before anything happens

1. **Back up all of these databases, not only Product 2's:** the one of Product 2, the one of Temporal, and the one of Temporal's Workflow list, which is often separate. Without a backup of Temporal, a lost Temporal is the end of every running instance: [Product 2 does not go on with a new engine](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#the-engine-of-this-environment).
2. **Take them in this order: Product 2, then Temporal, then the Workflow list.** After a restore, Product 2 must not be newer than Temporal, and the list must not be older than Temporal. Each backup has to be consistent in itself. That of Product 2 is one snapshot of the whole database, not one of each schema.
3. **Set the retention period of the Namespace to at least twice the age of the oldest backup you would still put back, and to no less than 30 days.** Temporal deletes an instance that long after its end. What ended after the backup and is deleted before Product 2 has read it again is lost here for good. The [quick start](../README.md) sets 7 days, which are for trying out. Change it with `temporal operator namespace update --retention`, and do so before a loss: [the new period holds only for instances that end after the change](https://docs.temporal.io/temporal-service/temporal-server#retention-period).
4. **Keep the files of every deployed version outside Product 2 as well:** the BPMN file, its source overlay and its DMN files, byte for byte, with the semantic profile it was deployed under. The engine tells their checksums, not the files.
5. **Give each Product 2 database a Task Queue of its own.** Of two databases at one Task Queue, each takes the instances of the other for its own.
6. **Try a restore before you need one,** and again after each new release, which [begins with an empty database](../platform/apps/postgresql-migrate/README.md#what-an-update-replaces). Put the last backup back on a second PostgreSQL server that has nothing yet, with [the commands](#the-commands) below up to “Seeing that it is back”, and note how long it takes. Do not start Product 2 on it: it would work at the engine of the real one.
7. **Note where PostgreSQL keeps its files,** with [this block](#copying-postgresqls-files), and keep the note outside the database. It answers only while the server runs, and you need it when the server no longer starts.

## How much the database grows

Product 2's database only grows. Temporal deletes an instance some time after its end, Product 2 never does: the instance, its whole history and the records of who did what stay for good, also those of a [released](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#releasing-them) one. Nothing removes old instances yet: [the setting for it](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#deletion-of-ended-instances) cannot be turned on in this release, and there is no command.

| What runs | Space it takes, derived from the size of the rows (2026-12-29) |
|---|---|
| one input to an instance, such as a start, a completed task or a fired Timer, that passes two steps | about 2.5 KB; more with more steps or large variables |
| 200 instances a day with 10 such inputs each | about 5 MB a day, 1.8 GB a year |
| one instance with a Timer every minute | about 1.3 GB a year |
| one [Message or Signal that a program sends](BPM-PLATFORM-MESSAGE-INGRESS-SPEC.md#how-a-sent-message-is-kept), beside the input that it is to each instance | about 1 KB with its indexes (calculated 2027-01-01). A Signal that hundreds did not take has [up to 384 KiB](../platform/apps/postgresql-migrate/README.md#messages-and-signals-sent-by-their-names) |

- **Watch the size and plan the disk for years.** `SELECT pg_size_pretty(pg_database_size(current_database()));` tells it. Measure your own growth over a few weeks, since the numbers above are only a guide. Each backup and each restore takes longer with it.
- **Never delete rows by hand,** not even those of instances that ended long ago. Rows of several tables belong together, and sums of them are stored beside them. A missing one makes the pages of the instance or the numbers of its version unavailable or wrong, and can let a repeated start begin a second instance.
- **The write-ahead log of PostgreSQL grows faster than the database,** by 5 to 9 KB for each step (measured on 2026-12-29). Plan for it where you archive it.
- **A Timer or loop that runs often in one instance** costs the most. A longer interval saves the space.

### How long the action history takes

The platform keeps each recorded action twice. A look at **Action history** compares the newest 10,000 entries of its kind in both records, and the entries that it shows. All others are compared by the [daily check](#the-daily-check). So a look takes about as long after years as on the first day. A task that somebody claims and completes is two actions, and two actions are about three entries.

- **The sentence on top says what was compared and when:** “all others up to number 99,000 on 2 January 2027 at 06:10”. Entries that are recorded after that check and no longer among the newest 10,000 wait for the next one.
- **While you filter by person, the sentence goes on: “An entry lost since 2 January 2027 at 06:10 would not show here yet.”** The list of a person is found through the second record. If that record or its index lost an entry after the last check, the list cannot know of it, and the next check finds it. Your own task actions are such a list, and so is one of a kind of action. Without a filter a lost entry shows as a mark in its place. The history of one process instance and its export are read from both records, so an entry that only one of them lost shows there at once.
- **If the sentence says that the older ones were not checked yet,** no daily check has ended since the update or the installation, or the last one could not compare the two records. Then the page **Incidents** [says more](#the-daily-check).
- **Your own task actions in one process instance take longer if that instance has very many.** So that an entry which only one record lost shows there at once, a look goes through all entries of the instance. With 150,000 of them in one instance, somebody who did little or nothing there waited 1.7 seconds after a restart of the database and 0.2 later (measured on 2027-01-01, with 13 million entries in all). From about 400,000 in one instance on such a look can be refused after a restart (derived). Nobody else waits for it.
- **While the daily check knows of many damaged entries,** the history of one instance reads each of them, since nobody can say whose it was. With 1,000 known ones that took 0.65 seconds after a restart of the database and 0.07 later (measured there too), and it ends with the damage.
- **If one of the two records lost many entries in a row,** a look at one person or one instance has to find out which they are, one small question to the database after the other, and then shows them from the other record. That can take 16,000 questions at worst, so it depends on how far away the database is: with a millisecond for each they would take 16 seconds. Each question that the database refuses is also a line in its log. The look stops finding out which they are 20 seconds after it began, or from about 2,000 lost entries around those that the page shows. It then reads the other record alone, which the next paragraph describes, and the sentence on top says so. If its time was over and the other record cannot be shown alone either, the page says that the database took too long. It stays so until the disk is repaired, for everybody whose page lies beside the lost entries.
- **If only one of the two records can be used,** a look still reads all of that one and takes longer with every action ever recorded. Once a question to the database takes more than five seconds, the look is refused, which has to be expected from about a million entries. The page then says that the database took too long. Nothing is lost and everything else goes on. Then ask the database: `SELECT event_json FROM bpmn_platform.audit_work_events ORDER BY ordinal DESC LIMIT 100;` for tasks, and the same from `bpmn_platform.audit_incident_events` for what operators did. [Who acted on an instance](#who-acted-on-an-instance) asks for one instance. If PostgreSQL answers with an error, [ask the other table of the pair](#when-the-database-cannot-read-one-of-the-two).
- **An action stands in both records a moment after it was taken,** once the recovery Worker has copied it. A look waits up to two seconds for that. Then it shows what is not copied yet from the first record. Such an entry is safe and its place is kept: the recovery Worker takes each only behind the one before it. The look marks it and says so on top, and the server's log names the delay once: the recovery Worker does not run, or reports why it fails. In local mode the look copies what is missing itself.

## What may be put back

| What was lost | What to put back |
|---|---|
| only Product 2's database | Only that one. Temporal goes on meanwhile. |
| only Temporal's Workflow list | Only that one. Temporal and Product 2 stay as they are, since the engine does not run from the list. An instance that began after the list's backup and that Product 2 had not recorded yet may not be found, and the notice of failing steps can be incomplete for a time. |
| Temporal | All of them, each from the backup that the order above gives. Product 2 loses what it recorded since, and it has to: it would otherwise show what the engine no longer knows. |
| Temporal, of which there is no backup | Nothing helps. Do not make a new engine for the old database of Product 2. |

**Putting back Temporal alone is not supported,** because Product 2 is then newer than the engine. If it has happened, put back a backup of Product 2 that is older than that of Temporal. If there is none, see [below](#if-only-temporal-was-put-back).

## Putting back Product 2's database

The links lead to the commands. With Compose, take [the ones that have “with Compose” in their name](#with-compose). Outside Compose, how to stop and start a server or a Worker stands in the settings of whatever starts them on your computers, such as `systemctl`.

1. **Stop every server and every recovery Worker of Product 2,** and every program that deploys to it, starts instances or sends Messages or Signals by itself. Note the time. The engine Workers and Temporal go on. If a copy of the old database still runs somewhere with its servers, stop those too: two of them at one engine do harm that nothing here notices. [Look that nobody is connected any more](#seeing-that-nobody-is-connected).
2. **Keep the database that is there now, damaged or not:** [rename it](#keeping-the-database-that-is-there). It can hold what no backup has: the operator history, the claims, and the files of the versions deployed since. Never start a server on it. If it cannot be renamed, or you no longer trust the disk, [copy the files of PostgreSQL](#copying-postgresqls-files) while it is stopped.
3. **Put the database back** with [these commands](#putting-the-backup-back), after creating [the two roles](#the-two-roles) on a new server. [Look that it is back](#seeing-that-it-is-back) before you go on. Use the release that the backup belongs to. Going on with a later one is [not supported](../platform/apps/postgresql-migrate/README.md#what-an-update-replaces); whoever does it all the same [runs its migrations](../platform/apps/postgresql-migrate/README.md#before-a-migration) first.
4. **Check the address, the Namespace and the Task Queue** in the settings of Product 2. They have to be the ones from before. Step 6 shows whether they are. Then [look once more that nobody is connected](#seeing-that-nobody-is-connected): whoever is by now is a server or Worker that was forgotten in step 1.
   - **Look which actions of operators were still open** at the time of the backup, with [this query](../platform/apps/postgresql-migrate/README.md#if-you-go-on-all-the-same). Step 5 sends each of them without a question, and an open cancellation ends its instance, however far that has gone on since. Nothing takes one back. If one must not be sent, do not go on: put back a backup from before somebody asked for it.
5. **Start the recovery Workers and the servers, and let only operators in until step 9 is done.** Product 2 has no setting for that: open its address to the operators alone, in the proxy or firewall before it. If you cannot, tell the others to start and deploy nothing until then. An instance that is still missing looks like one that was never started, and whoever starts it again gets a second one. Leave the programs of step 1 stopped.
   - **If a version waited for the engine at the time of the backup, start only the servers for now,** [with Compose like this](#starting-only-the-servers-with-compose). [This query](#seeing-which-versions-waited-for-the-engine) names such versions. The recovery Workers bring them into use, and one can then replace a process that a lost file has in a newer version. So do step 8 first, choose there the number of every version, also of the one with the highest, and then start the recovery Workers and go on with step 6.
6. **Open Operations, Incidents, and look at “The engine of this environment”.** It has to name no fault. If it does, [its table](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#the-engine-of-this-environment) says what to do, and nothing else comes before that.
7. **Wait until “Instances without a record” names a time after the one you noted.** [How long that takes](#how-long-the-search-takes) stands below. The versions it names can be brought back meanwhile. If the time still stands still after an hour, the recovery Worker does not do its work: look whether it runs, whether it is `healthy` where a health check is set up, and what its log names as [`recoveryFailure`](../platform/apps/recovery-worker/README.md#what-the-worker-writes). An engine Worker has to run too.
8. **Bring back the versions that were lost.** That section and “Add BPMN definition” name each with its number and its checksum. If you do not have a file, [get it out of the old database](#getting-the-file-of-a-lost-version), which also tells [its name](#the-names-of-the-files-in-the-old-database). Restore them before you deploy anything new of the same process, for the reason under [Timer starts](#timer-starts). Begin with the one that has the highest number, which comes back by its files alone. Choose “Hold the timer” with a version that must start nothing by itself for now. For each older one choose the version to restore: without that choice its file becomes a new version, and the Timer starts of the current one end for good. [The specification](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#versions-lost-with-the-database) has every case, also that of a version the engine had refused.
9. **Wait for the next round,** at most ten minutes. It takes the instances of those versions up, and “Instances without a record” names no version any more, except one that it tells as not showable, and one whose files nobody has.
10. **Look at the timers under Operations, Timers,** in the order given [below](#before-the-users-come-back), and for [planned starts](#single-starts-that-somebody-planned) that nothing here shows any more. Then let everybody in and start the programs of step 1 again. A program that sent a [Message](BPM-PLATFORM-MESSAGE-INGRESS-SPEC.md#how-a-sent-message-is-kept) or a [Signal](BPM-PLATFORM-MESSAGE-INGRESS-SPEC.md#signals-sent-by-their-names) and got no answer sends the same one again under the same identifier: the engine gives its first answer, for as long as Temporal keeps ended Workflows. What was already answered need not be sent again where this database alone was put back; `GET` answers `404` for it where it is younger than the backup. Where everything was put back, [much more has to be sent again](#what-programs-send-again). Where the backup is older than Temporal keeps ended Workflows, [repeat no payment](#what-comes-back-by-itself-and-what-never-does) before you have looked at its instance, and no Signal at all.
11. **Look at “Instances Temporal does not know”.** An instance that ran at the time of the backup, ended since and was deleted by Temporal stands there after a while. An hour after it was first missed an operator can [release it](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#releasing-them), which cannot be undone. What was released after the backup stands there again and is released again.
12. **Some days later, when everything is back, [remove what was kept](#removing-what-was-kept).** It takes room until then, but it is the only place that has the files, claims and histories from after the backup.

A list can be unavailable right after the start until it was read once, and the step metrics of a version until one of its instances was read; they leave out the others and say so.

### How long the search takes

The search goes on from the time in the backup, in a round every ten minutes. With a backup older than that the first round begins as soon as a recovery Worker runs, else when the ten minutes are over. An instance that somebody started in the last ten minutes before a round is left to the next one, since its record may just be on its way. So everything is found at the latest 20 minutes after the start, and is in the lists soon after, unless its version is missing. The time that “Instances without a record” names stays 20 minutes behind the last round, to be certain, so it passes the time you noted within half an hour.

**Until then an instance can be missing without a word in the task list.** The task list says that something may be missing from the first instance found until the last one is taken up, but not before. With a backup less than half an hour old the section on the Incidents page does not say that it is still looking either. The time it names is always right, so go by that time and not by the clock.

## Putting back everything

1. **Stop all of Product 2, every program that deploys to it, starts instances or sends Messages or Signals, all engine Workers and all Workers that carry out service tasks,** and then Temporal. Note the time. Never point Product 2 at a copy of Temporal while the original still runs: both have the same identity, so Product 2 cannot tell them apart.
2. **Find out which services cannot bear to be called again, and leave their Workers stopped until that is settled.** The instances go on from the state in Temporal's backup. Whatever was done after it is undone in the engine and not in the world: a task completed since is open again, a service that was called since can be called again, and a timer that is overdue fires as soon as the engine Workers run. This includes the [timers that start processes](#when-everything-was-put-back), so count the services that such a process calls among them.
3. **Keep what is there now, damaged or not,** by [another name](#keeping-the-database-that-is-there) or as [a copy of its files](#copying-postgresqls-files), Product 2's database above all: it is often whole and newer than its backup, and has the operator history, the claims and the files of the versions deployed since. Never start a server on it. Find out from it, or from whoever operated Product 2, which timers were held or released and which versions were deployed since the backups. [This query](#what-the-copy-tells-of-the-timers) reads both from the copy.
4. **Put back Temporal and its Workflow list,** then [Product 2's database](#putting-the-backup-back), each with the backups that the order above gives, and look that [it is back](#seeing-that-it-is-back). For a Temporal that keeps its state in PostgreSQL there are [commands of its own](#temporal-in-postgresql), and [with Compose](#putting-back-temporal-with-compose) others. What else Temporal needs stands in [its own guide](https://docs.temporal.io/self-hosted-guide).
5. **Choose the releases.** The engine Workers get the release that ran when Temporal's backup was made: another one may be unable to [carry on the instances](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#steps-the-engine-fails-to-carry-out). They must [never be older than the server](../platform/apps/server/README.md) of Product 2, which else accepts starts that they refuse for good. Product 2's database gets the release its backup belongs to. Going on with a later one, after its migrations, is [not supported](../platform/apps/postgresql-migrate/README.md#what-an-update-replaces).
6. **Check the address, the Namespace and the Task Queue** in the settings of Product 2.
   - **Look which actions of operators were still open** at the time of Product 2's backup, with [this query](../platform/apps/postgresql-migrate/README.md#if-you-go-on-all-the-same). Step 7 sends each of them without a question, and an open cancellation ends its instance, however far that has gone on since. Nothing takes one back. If one must not be sent, do not go on: put back a backup from before somebody asked for it.
7. **Start Temporal, then the engine Workers, then the Workers of the services that can bear it, then Product 2,** and go on with step 6 of [the list above](#putting-back-product-2s-database), again with operators alone. Start the Workers left out in step 2 as soon as their case is settled: until then every step that needs one of them waits.

“The engine of this environment” must not speak of an older state here. If it does, the backup of Product 2 is newer than that of Temporal: stop, and put back an older one. A start that was planned for a time between the backup and now is told as missed and does not happen any more. If the timer of the process is active, it can still start an instance for that time, so look in the list of Process instances before you start one by hand.

**Reload every page of Product 2 that is still open.** An open history can otherwise mix steps from before and after, and tells of damage in old steps only once it is reloaded.

### What programs send again

**Everything that programs sent since Temporal's backup is undone in the engine, also what it had answered:** each [Message](BPM-PLATFORM-MESSAGE-INGRESS-SPEC.md#messages-sent-by-their-names) that was `delivered` or `started`, each [Signal](BPM-PLATFORM-MESSAGE-INGRESS-SPEC.md#signals-sent-by-their-names), and each start. Product 2's older database knows nothing of it either. So when the programs of step 1 run again:

1. Let each program send again what it sent since Product 2's backup, starts, Messages and Signals, each under its old identifier and in the order below. What the restored engine still knows is not done twice: it gives the first answer.
2. Starts come first. A Message reaches an instance only once that waits for it again, with every task before it completed anew. Sent too early it is answered with `noReceiver`, and that answer stands for its identifier. So look at the instance before you send a payment, and take a new identifier where the old one has such an answer.
3. Signals come last. A Signal goes once to everybody who waits at that moment, and is kept for nobody. Sent before those who should receive it wait again, it is answered with `200` and nobody reached, and that answer stands for its identifier. Under a new one it reaches everybody who waits by then, also whoever took the old one, and every process that begins with it begins once more.

A program that keeps no record of what it sent cannot do this. Look then at the instances that wait, and compare them with what the program's own system knows.

## If only Temporal was put back

Product 2 [says so](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#the-engine-of-this-environment) if it notices, which it does only while Temporal shows less than it saw before.

- **An instance that began after Temporal's backup** is unknown there. It can be released, and the release asks for the confirmation that Temporal was put back on purpose and that no other copy of it runs.
- **An instance that went on after that backup** has a history here that the engine no longer knows. It can stay wrong, and Product 2 can give it up.
- **An instance that has ended here and runs again in the older Temporal stands in no list,** neither with its open tasks nor with its incidents, and neither list says so. It goes on in the engine all the same. Compare what runs there with what is shown here: `temporal workflow list --query 'WorkflowType = "runProcess" AND ExecutionStatus = "Running"'`, with your address and Namespace, names every running instance of the engine, and `temporal workflow describe --output json --workflow-id` with one of them tells in its memo, as `processInstanceId`, which ID it has here. If its page here says that it has ended, nobody can carry it on here. If there are such instances, put back Product 2's database too, from a backup older than Temporal's. One whose data was [deleted here](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#deletion-of-ended-instances) after its end stands in no list either, and where a step of it fails again and again, the page of failing instances names it as a start that is not confirmed.
- **A Message that was answered after that backup** is undone in the engine, and its row here still says `delivered` or `started`. The same request gets that old answer and sends nothing, so only a new identifier helps. Look at the instance first, and send it where that waits again. A Signal is undone for everybody whom it reached since, and its row still says how many those were. Send it under a new identifier once they wait again; it begins every process that begins with it, too. A start is the same: its old `startId` or `publicationId` still gives the old instance, and only a new one begins another.
- **A version that was deployed after that backup** stands here and is not known to the engine. Deploy its files again; they get a new number. Until then nothing starts this process by a timer. A timer with a fixed date that has passed starts at once then, so read [this](#before-the-users-come-back) first.
- **A timer** goes on from its state in that backup until Product 2 has read it, also one that was held since. [Below](#when-temporal-alone-was-put-back) is what follows.

## Processes that call processes of other files

A version holds the processes of other files that it calls, as they were when the engine took it. So an instance and a new start of it need nothing but that version, whatever else is missing. What is different after a restore:

- **Product 2 lost a caller.** Bring it back like any other version, before or after the files that it calls. The engine still has it with the versions that it called then, also where newer ones were deployed since.
- **Product 2 lost a called version.** The callers go on. Their pages name the called version and say that this platform does not know it, and its open tasks are shown without their form, priority and texts until its file is back.
- **A caller is deployed anew before everything is back.** It calls the newest versions that the engine has, also those that Product 2 lost. The answer names them.
- **Temporal lost a called version and still has its callers.** They start and run as before. A new version of a caller is refused with the name of the missing process until that one is deployed again.
- **Temporal lost both.** Deploy the called file first, then its callers, up the chain. They get new numbers, and the callers then call the newest versions, which can be others than before.

## If a stored history is damaged

A failing disk, or rows deleted by hand, can damage the stored history of an instance. Nothing searches for that. The page of the instance and its export say that the history is not available as soon as somebody reads the damaged part, and never show it as right. With the shared database the export is sent in parts: where only a later part is damaged, the download breaks off instead, and the reason is in the server's log. They say the same for a short time where the history was not read yet, so look again after some minutes. A failing disk mostly shows itself as an error in the log of the PostgreSQL server, and a backup with `pg_dump` can then fail at the same place.

The instance itself runs on, with its tasks and incidents, since the engine does not need this history. You have two choices:

- **Accept it as it is.** The history of this instance and its export are missing. If the Incidents page names the instance among those given up, the step metrics of its version count it as it was read last, or leave it out and say so. So they do where its stored steps are damaged and have to be counted anew, and the log of the recovery Workers then names it. If rows of its steps were deleted, these metrics can later count too few of them.
- **[Put back Product 2's database](#putting-back-product-2s-database)** from a backup from before the damage. This is for the whole database and loses what the backup lacks, so it is worth it only where many instances are damaged. Then check the disk first, too.

## If a single record cannot be read

A page says that something “is missing here, because the platform cannot read its record”, or a line in the log names the title of this section. Then Product 2 has a row that it cannot read. Everything else goes on. The log of the server or of the recovery Worker names each such record once after its start. The names are in `entry`, with the kind of the record, the process, the version, the checksum of a file, the planned start, the release or the number of an audit event, as far as they can be read, or in `processInstanceId`. A page only counts them.

**In local mode, a line of the log can say that a file is damaged, with its name in `file`,** and has `errcode` 11 or 26 beside it. Then go on [there](#if-a-file-of-the-local-mode-is-damaged-or-missing) and not here.

A failing disk can be the reason, and a mistake in a new release as well. From inside the two mostly look the same, so keep to this order. Only where the line says that the record may be sound, a mistake is the likely reason: then repair nothing and put nothing back, as the table says.

1. **Was Product 2 updated shortly before?** Then the records are probably whole, above all when many are named at once. Repair nothing and put nothing back. Report the line, or go back to the former release. That one reads the database only as it was before the update, so it needs [the copy from then](#taking-a-backup), and what happened since is lost.
2. **Otherwise check the disk, and [copy the database](#taking-a-backup) as it is now.** A failing disk mostly shows itself in the log of the PostgreSQL server too. An administrator of PostgreSQL can look for more damage in all tables and indexes with [`pg_amcheck`](https://www.postgresql.org/docs/18/app-pgamcheck.html), which repairs nothing: `pg_amcheck --install-missing --heapallindexed` with the name of the database.
3. **Repair the one record,** as the table says. Begin with [what comes before every repair](#before-every-repair), also where the table only says to deploy a file again: it can be all that is needed. The statements run in `psql -X --dbname="$DATABASE"`, with Compose in `docker compose exec postgresql psql -X --username=bpmn_admin --dbname=bpmn_platform`. Write the names from the log line in place of those here.
4. **[Put back Product 2's database](#putting-back-product-2s-database)** only where many records are damaged. This is for the whole database and loses what the backup lacks.

| The log line names | What does not go on meanwhile | What to do |
|---|---|---|
| `definitionVersion`, and the version was in use | The version cannot be opened here. If it is the newest one, its process is missing from the list, and an older version is opened by its address only. Its instances run on. | Deploy its file again. It becomes the next version, and the process is in the list again. Its timer goes on as the engine had it. Where the engine cannot be asked about the damaged version, the new timer is held: release it under Operations, Timers, if it should run. |
| `definitionVersion`, and the engine had not taken the version yet | Neither this version nor a later one of the process comes into use, nor a version of another process that calls it. A caller of another process in the same file can be told that this process is not deployed. | [Bring the version on](#bringing-a-waiting-version-on). |
| `definitionVersion` without its process or without its version | The version is missing from the lists or stands there under a name that is not its own, and an older one can stand there as the newest. Its instances run on. If the engine had not taken it yet, neither it nor a later version of its process comes into use. Where the process is missing, then no waiting version of any process does, nor a file deployed meanwhile, which is stored and waits. In local mode a new file of its process can be refused with an internal error. | What comes [before every repair](#before-every-repair) can give it its process back, and tells what to do where it cannot. |
| `definitionFile`, and the line says that a file is missing or does not fit its checksum | Nobody can start the version here, and its page shows no diagram. What runs goes on in the engine, with the timer of the version. | [Deploy the same files again](#repairing-a-stored-file). |
| `definitionFile`, and the line says that the file is repaired | Nothing. | Do step 2 above: the file did not change by itself. |
| `timerStart` | The timer goes on in the engine as it was. Nobody can hold or release it here. A newer version takes over from the engine whether it was active or held, and is held where the engine cannot tell. **Where the entry lacks the process or the version, a newer version does not know that the timer was held, and can start instances.** So as long as the record lacks one of them, deploy a process with a timer only with “Hold the timer” or “Start instances by itself” chosen, never with “Same as the version before”. | [Have the timer read anew](#having-a-timer-read-anew), if the record is not whole after what comes [before every repair](#before-every-repair). |
| `plannedStart` | The start can still start its instance on its date. Nobody can see or cancel it here. | [Take it away](#taking-a-planned-start-away), and plan it again under another ID if it is still needed. |
| `callsOfVersion` | Nothing. The page of a called process counts this caller without its name, or cannot say what to deploy. | Deploy the file of the caller again. Its older version stays counted among the older ones. |
| `processInstanceId`, and the line speaks of the record for the operations or for the tasks, or of the stored record | Nothing changes for the instance in the engine, whether it runs or has ended. Tasks or incidents of a running one can be missing here, and its history and the step metrics of its version may not be available. Each list that would name it counts it without its name, and an unknown one cannot be released. | Nothing here repairs such a record alone. Report the line, which names the instance. |
| `processInstanceId`, and the line says that its incidents or open tasks cannot be read | Nothing changes for the instance in the engine, whose answer can be the reason as well as something damaged here. The list of incidents or of tasks counts the instance as one that could not be read, and nobody can retry or cancel its incidents, or work on its tasks, here. | Repair nothing in the database and put nothing back for this line alone. Right after an update, wait until the recovery Workers have read every instance again. With a shared database an instance is also read again when something happens in it, and in local mode with each look at the list. If the list counts it still, do step 2 above and report the line, which names the instance, with the BPMN file of its version. |
| `processInstanceId` or `instanceRelease`, and the line says that the program could not read a record that may be sound | Nothing changes for the instance in the engine, and a release that is named took place. Each list that would name the instance or the release counts it without its name, and an unknown instance cannot be released. An instance that the search found is not taken up. The page of the instance, or a search for exactly this one, may fail. In local mode an instance named at the start of the server stays out of the lists until a later start can read its record. | Repair nothing in the database and put nothing back. Report the line with the class of the error, which stands under `cause`. If Product 2 was updated shortly before, going back to the former release helps too, as step 1 says. |
| `processInstanceId`, and the line speaks of step counts | Nothing. The instance was released, and the step metrics of its version are right. | Nothing is left to repair. Only step 2 above matters: something damaged the database. |
| `instanceRelease` | Nothing. The release took place and its instances stay released. The Incidents page counts it among the last releases without telling who released them and when. The export of the operator history of these instances may not be available. | Nothing here repairs it. Report the line. |
| `workAuditEvent`, `incidentAuditEvent` | With a shared database the action history [marks](#when-entries-of-the-action-history-are-damaged) the entry as one that cannot be read, and shows every later one of its kind as not copied yet. In local mode the action history cannot be shown, with the operator history of each instance and its export. Everything else goes on, and whatever people do reaches the engine. If the event tells that the outcome of an action was not known, that action stays undecided until the engine answers it, for which nobody has to do anything. Nothing of the history is lost: the event and all behind it wait in their order. | Repair nothing in the database: the platform never passes an event over, since the second record would then lack it without a word. Go on working and report the line. With a shared database put back no backup for this: the engine has carried out the actions since, and Product 2 would have no record of them any more. In local mode [who acted on an instance](#who-acted-on-an-instance) can be asked meanwhile, and [the whole data directory](#local-mode) from before the damage brings the history back, and the engine goes back with it: a task completed since is open again, and an instance cancelled since runs again. **Keep what you put aside for as long as somebody may have to prove who did what.** Going back to the former release after an update loses the same, and that release holds actions back again when it cannot read an event. |
| no record, and the line says that entries of the action history are damaged or missing | Nothing. The action history is shown, with a mark in the place of each such entry and a sentence on top. | What stands [below](#when-entries-of-the-action-history-are-damaged). |
| no record, and the line says that the action history does not agree with the stored actions | Where a page or an export says that it cannot be shown, more than 1,000 entries of its two records differ and the shorter is not just the beginning of the longer, or neither record can be used, or in local mode the one that it reads. Otherwise the recovery Worker met an entry that says something else than the one it was to copy, or cannot use the second record, so it copies none of that kind any more: the history marks that one, and later ones as not copied yet. Neither passes by itself. Everything else goes on. The line does not say which record is right, so neither is sure to be whole. | Repair nothing in the database, go on working and report the line. [Who acted on an instance](#who-acted-on-an-instance) can be asked meanwhile, with a shared database of [the second record](#the-second-copy-of-who-acted) too. A backup from before brings the history back, but not the actions since. With [Product 2's database](#putting-back-product-2s-database) the engine has carried them out, and Product 2 has no record of them any more. In local mode [the whole data directory](#local-mode) goes back, and the engine with it. **Keep what you put aside for as long as somebody may have to prove who did what.** |
| `processInstanceId`, and the line speaks of the search | An instance found without a record is not taken up. The lists go on saying that instances are missing. | [Begin the search anew](#beginning-the-search-for-instances-anew). |

In local mode, stop the server first and copy the data directory. The statements run in the root directory of the checkout with `node scripts/local-database.ts .data/platform/definitions.sqlite`: paste them, then press Enter and Ctrl-D. The tables have no `bpmn_platform.` before their names there, and that of the search is `instance_search` in `process-instances.sqlite`. Write `0` for `false`, and for whatever stands in place of `x` here: `x` for `convert_to(x, 'UTF8')`, `convert_from(x, 'UTF8')`, `encode(x, 'escape')` and `decode(x, 'escape')`, and `lower(hex(x))` for `encode(x, 'hex')`.

If the log still names the record after its repair, when you started the server and the recovery Workers again, repair nothing more by hand and report the line.

### Repairing a stored file

The platform keeps each file of a version, the BPMN file, a source overlay and the DMN files, under its checksum. If one is missing or damaged, deploying the same file puts the right one in its place, for every version that has it.

1. **Find the files as they were deployed,** byte for byte. `sha256sum` with the name of the file must show the checksum that stands in `sha256` of the log line; on an older macOS it is `shasum -a 256`. If nobody has the file, [get it from a backup](#getting-the-file-of-a-lost-version) that was put back as a database of its own, beside the one in use. In local mode the copy of the data directory has it.
2. **Deploy them together, with the same profile.** The files are repaired as soon as they are stored, and the log says so once for each damaged one. One that was missing is stored again without a line.
3. **The deployment also makes a new version, and that is then the one in use.** If the named version is not the newest, deploy the files of the newest again right afterwards. Until then new instances follow the old model. Each of the two deployments [ends the timer of the version before](#timer-starts). So deploy the old files with “Hold the timer”. With the files of the newest, also where only they are damaged, choose “Start instances by itself” if its timer was active and “Hold the timer” if it was held; “Same as the version before” would take over the hold of the old files. Its dates count from then on, and a fixed date that has passed starts one instance at once. Where that start has already happened, choose “Hold the timer”.

If the log says that a recovery Worker gave up an item of this version because of `missingArtifact`, the repair does not bring that item back. Plan a planned start again under another ID, and repeat any other start in the same way. **If the deployment fails and the log shows the code `XX001`,** PostgreSQL itself cannot read that part of the table and refuses to replace it. Then only [putting back the database](#putting-back-product-2s-database) helps.

### Before every repair

A failing disk can hide a record that is whole, or take its process or its version from it. No statement finds it by its name then. These steps are the same with a shared database and in local mode:

1. **Stop every server and every recovery Worker of Product 2,** with Compose by `docker compose stop platform-api platform-recovery-worker`. The engine Workers and Temporal go on. Nothing warns you if one still runs. In the published bundle set [its three names](#with-compose) first, in the same shell.
2. **Have the database note anew where each record stands.** This changes no record, and PostgreSQL has [a statement for it](https://www.postgresql.org/docs/18/sql-reindex.html). Paste the statements into `psql -X --dbname="$DATABASE"`, with Compose into `docker compose exec postgresql psql -X --username=bpmn_admin --dbname=bpmn_platform`. If one of them fails, it has changed nothing. Report what it said, and leave out steps 4 and 5, since the query can then read what is damaged. Until that is solved, a list can show an entry twice.

```sql
REINDEX TABLE bpmn_platform.definition_versions;
REINDEX TABLE bpmn_platform.definition_processes;
REINDEX TABLE bpmn_platform.definition_engine_registrations;
REINDEX TABLE bpmn_platform.definition_timer_starts;
REINDEX TABLE bpmn_platform.definition_schedules;
REINDEX TABLE bpmn_platform.definition_history_days;
```

In local mode, which has no record of the days of history, paste these, into `node scripts/local-database.ts .data/platform/definitions.sqlite`, then Enter and Ctrl-D:

```sql
REINDEX definition_versions;
REINDEX definition_processes;
REINDEX definition_engine_registrations;
REINDEX definition_timer_starts;
REINDEX definition_schedules;
```

3. **Look for records without their process or version,** in the root directory of the checkout or of the bundle. The [query](../deploy/repair/find-damaged-records.sql) only reads. If `psql` runs on another computer, copy this one file there, under the same path. With the settings [from below](#what-to-set-first):

```sh
psql -X --expanded --dbname="${DATABASE:?}" --file=deploy/repair/find-damaged-records.sql
```

With Compose:

```sh
docker compose exec -T postgresql psql -X --expanded --username=bpmn_admin --dbname=bpmn_platform < deploy/repair/find-damaged-records.sql
```

In local mode:

```sh
node scripts/local-database.ts .data/platform/definitions.sqlite < deploy/repair/find-damaged-records.local.sql
```

| It shows | What that is |
|---|---|
| `database` | the one that was asked. **It has to be the one in use:** a restore keeps an old one, with a time in its name. |
| `record` | the table, or nothing if no damaged record was found |
| `stored`, `version` | what stands there now, the process as the hexadecimal digits of its bytes |
| `repair` | the statement that writes the right process and version back |
| `answer` | what the database has to answer to it |

A `repair` is there only if one single record is damaged and another record proves what belongs there. That is mostly a process, and hardly ever a version.

4. **Copy what the query showed into a file, then run the `repair` as it stands,** where you pasted the statements of step 2. The old process and version stand behind its `WHERE`, and nothing else keeps them. If the answer is not the one under `answer`, run nothing more and report it. **If the process in the `repair` is not the one that the log or the page lacks, do not run it, and report it:** where several bytes of a record, more than two records or also another part of a record are damaged, the query can still name the wrong one.
5. **Run the query again.** Repeat step 4 if it shows another `repair`.
6. **Write nothing for a record without a `repair`, and report it.** With several damaged records none has one, and whole records that belong to a damaged one are shown too. Even all can be whole: a version that has waited since before an update can look the same, and as long as it waits, no other record has a `repair`. If the log names one and other versions wait for it, only [putting back Product 2's database](#putting-back-product-2s-database), in local mode [the whole data directory](#local-mode), from a copy from before the damage ends the wait. That loses what happened since.
7. **Start the servers and the recovery Workers again,** with Compose by `docker compose up --no-build --wait`. What waited comes into use by itself, which can take five minutes.
8. **Open the page of the record.** Go on with the repair in the table if the page still lacks it or the log names it again.

If the servers went on after the damage, a version that waited can have come into use too early. Its page can then show that it calls an older version of another process than it should: deploy its file again. Or it stands in the list under a wrong number, such as 130 after 2: nothing here repairs that, so report it.

If the query shows no record, that does not prove that nothing is damaged. It cannot see a name or a number that became that of another record.

### Bringing a waiting version on

First write anew what the version's BPMN file says. Open that file in a text editor. In `declared_json` stand the IDs of all its processes, first that of the version itself and then the others in the order of the file, also where it has only one, as `["Check", "Check_2"]` for two. In `called_json` stand the IDs of the processes that it calls in other files: what `calledElement` of each `callActivity` names, without the processes of the file itself, and `[]` where there is none. Leave none out. If another version of a called process waits as well, this one waits for it only by that name, and would else call the older one for good. The rest is known again as soon as the engine is asked:

```sql
UPDATE bpmn_platform.definition_processes SET declared_json = '["Check"]', called_json = '["Score"]'
WHERE process_id = convert_to('Check', 'UTF8') AND version = 2;
```

The version then comes into use by itself, and the later ones and its callers after it. That can take five minutes. With a shared database this pause can also come at the beginning, since how often a version of the process was tried is remembered for a day after it. If the version is still not in use after a new start of the servers and recovery Workers, and the log names it again, give it up:

```sql
INSERT INTO bpmn_platform.definition_engine_registrations (process_id, version, state, refusal_code)
VALUES (convert_to('Check', 'UTF8'), 2, 'refused', 'platform.version.unreadable');
```

It is in no list any more, its number is not given out again, and the later versions go on. If there is no later version, change something in its file, if only a comment, and deploy it as a new version. Do not deploy the very same file. The engine may have taken it before the damage, and then the file counts as the version that was given up: the page answers “deployed” or with an error, but the process never gets the version.

### Having a timer read anew

This has the state and the dates of the timer read from the engine again, and starts nothing twice. The next reading comes by itself soon after. Look at the timer on its page then: if somebody released it while the engine did not answer, that release is lost, and the timer is held until somebody releases it again. A hold is never lost:

```sql
UPDATE bpmn_platform.definition_timer_starts
SET engine_state = NULL, engine_timer_json = NULL, next_due_epoch_ms = NULL, read_at_epoch_ms = NULL, confirmed = false, writes = writes + 1
WHERE process_id = convert_to('Nightly', 'UTF8') AND version = 1;
```

If the page of the timers still says that one is missing, the words of its dates are what cannot be read, such as “every hour”. They are lost with the next statement, since the engine does not tell them, and the page then says of them that they are not known, as of a version older than the page. Use it only then. The timer itself goes on:

```sql
UPDATE bpmn_platform.definition_timer_starts SET schedule_json = NULL, writes = writes + 1
WHERE process_id = convert_to('Nightly', 'UTF8') AND version = 1;
```

### Taking a planned start away

This query only reads. It names the start's Schedule, what had become of the start and its date, as far as they can be read:

```sql
SELECT convert_from(host_schedule_id, 'UTF8'), state, due_at FROM bpmn_platform.definition_schedules
WHERE process_id = convert_to('Order', 'UTF8') AND version = 3 AND schedule_id = convert_to('evening', 'UTF8');
```

Delete that Schedule in Temporal first, or it still starts its instance on its date and nothing here names it any more. If it is not there, look at the state. With `creating` or `creatingHost` the start may never have been placed in Temporal, as while the engine was away: nothing starts then, so plan it again if it is still needed. With `scheduled` its date has passed and it was made or missed, or somebody deleted the Schedule. A closed Workflow of the type `runTimerStartFiring` from that time shows in Temporal that it was made; an instance that it began runs on. Then delete the row. Unless another entry has the date by now, it can be planned again, under another ID:

```sql
DELETE FROM bpmn_platform.definition_schedules
WHERE process_id = convert_to('Order', 'UTF8') AND version = 3 AND schedule_id = convert_to('evening', 'UTF8');
```

### Who acted on an instance

These statements only read, so nothing has to be stopped, and they answer also where the action history cannot be shown. The first names who retried, cancelled or released something in one instance, the second who [released the instance itself](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#releasing-them), the third who claimed, gave back or completed its tasks. Ask a database that you put aside in the same way. With a shared database:

```sql
SELECT encode(action_id, 'escape') AS action, encode(actor_id, 'escape') AS actor, action_kind, state, event_json
FROM bpmn_platform.operate_incident_actions AS asked LEFT JOIN bpmn_platform.operate_incident_action_audit_outbox USING (action_id)
WHERE asked.hosting_process_instance_id = convert_to('the ID of the instance', 'UTF8') ORDER BY ordinal;

SELECT encode(actor_id, 'escape') AS actor, recorded_at_epoch_ms
FROM bpmn_platform.operate_released_instances JOIN bpmn_platform.operate_instance_releases USING (release_id)
WHERE process_instance_id = convert_to('the ID of the instance', 'UTF8');

SELECT ordinal, action_outcome, event_json
FROM bpmn_platform.work_audit_outbox WHERE strpos(event_json, '"the ID of the instance"') > 0 ORDER BY ordinal;
```

In local mode, the first two with `node scripts/local-database.ts .data/platform/process-instances.sqlite`:

```sql
SELECT action_id AS action, actor_id AS actor, action_kind, state, event_json
FROM incident_actions AS asked LEFT JOIN incident_action_audit_outbox USING (action_id)
WHERE asked.hosting_process_instance_id = 'the ID of the instance' ORDER BY ordinal;

SELECT actor_id AS actor, recorded_at_epoch_ms
FROM released_instances JOIN instance_releases USING (release_id)
WHERE process_instance_id = 'the ID of the instance';
```

The third with `node scripts/local-database.ts .data/platform/work.sqlite`. If the answer is `database is locked`, repeat it:

```sql
SELECT ordinal, action_outcome, event_json
FROM work_audit_outbox WHERE instr(event_json, '"the ID of the instance"') > 0 ORDER BY ordinal;
```

- **The first gives one action several rows,** one for each of its events, all with the same `action` and the same `state`. The state is what became of the action: only `committed` was certainly carried out. `cancelInstance` cancelled the whole instance, `cancelIncidentProcess` a step with an incident.
- **The third names the person in `event_json`,** as `actorId`. Only `claimed`, `released` and `committed` were certainly carried out. An event that is so damaged that it lost the ID of the instance is missing there.
- **None of them answers anything for an instance that was [deleted](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#deletion-of-ended-instances),** since who acted on it is deleted too. With a shared database `SELECT state, deleted_at_epoch_ms FROM bpmn_platform.confirmed_process_instances WHERE process_instance_id = convert_to('the ID of the instance', 'UTF8')` tells it for 400 days at least: `deleted`, and when, in milliseconds since the beginning of 1970.
- **The time** is `recordedAt` in `event_json`, unless that event is the damaged one. The second statement tells it in milliseconds since the beginning of 1970.
- With a shared database a letter such as `ü` stands in `action` and `actor` as `\303\274`.

### The second copy of who acted

With a shared database the action history holds each event a second time, until its instance is deleted, which removes both. The first statement is for what people did with tasks, the second for what operators did to steps and instances, but not for a release of the instance itself:

```sql
SELECT ordinal, event_json
FROM bpmn_platform.audit_work_events WHERE strpos(event_json, '"the ID of the instance"') > 0 ORDER BY ordinal;

SELECT ordinal, event_json
FROM bpmn_platform.audit_incident_events WHERE strpos(event_json, '"the ID of the instance"') > 0 ORDER BY ordinal;
```

Compare them with the third and the first answer [above](#who-acted-on-an-instance), event by event. What both say alike is certain. An event that only one of them has was lost in the other, or it is so new that the history has not taken it over.

### When the database cannot read one of the two

Where the disk lost a part of a table, PostgreSQL refuses every statement that reads that part, with an error such as “invalid page in block”. All other entries are still there. So ask the other table of the pair: `work_audit_outbox` and `audit_work_events` hold the same actions with tasks, `operate_incident_action_audit_outbox` and `audit_incident_events` the same of operators. If both refuse, ask in parts, here for tasks:

```sql
SET enable_seqscan = off;

SELECT ordinal, event_json
FROM bpmn_platform.work_audit_outbox
WHERE ordinal BETWEEN (SELECT 1) AND (SELECT 1000000) AND strpos(event_json, '"the ID of the instance"') > 0 ORDER BY ordinal;
```

Go on with other numbers in place of 1 and 1000000 until you have asked for all. `SELECT head FROM bpmn_platform.work_audit_source_head;` names the last one, and `operate_incident_action_audit_source_head` that of operators. Halve each part that is refused and ask for both halves, until what is left is small. Ask the other table for that in the same way. What both refuse can be read only in a backup from before.

Leave the `SELECT` beside each number. Without it PostgreSQL reads the last entry to plan the statement, and if that is a lost one, it refuses whole parts near the end.

### When entries of the action history are damaged

The platform keeps each entry twice and compares both, the newest at every look and all others [once a day](#the-daily-check). An entry that is damaged keeps nothing else from being shown. The sentence on top of **Action history** says how many entries of the whole history are known to be damaged or missing. An older one that the daily check has not found yet is counted only in a look that shows it. On top of the operator history of an instance it counts only those that concern this instance or may concern it, so the same damage can show there with a smaller number or not at all. Each entry that concerns what you look at, or may, is marked in its place:

| The mark says | What it means |
|---|---|
| damaged in one of its two records | The entry is shown from the other record, which is whole. Nothing is lost. |
| in doubt | Both records can be read and say something else. Both versions are shown, and nobody can tell which is right. In the list of their own actions people see none that could be somebody else's. |
| cannot be read | Neither record can be read there, or the only one that has the entry. Nobody can tell whose it was, so the mark stands in every selection. |
| missing | Neither record has the entry any more. It is known by its number alone, so the mark stands in every selection. |
| not copied yet | The entry is safe and keeps its place. The recovery Worker has not copied it into the second record yet, and takes no later one before it. |

- **If only one of the two records can be used,** everything is shown from that one, and the sentence on top says so and that nothing could be compared. Entries that only the other one had are not shown, and their number stands there. Nothing else tells of a damaged entry then, so the number on top can be too small:
  - A damaged entry whose text still begins as an entry and names what you filter by, such as the person, is marked and counted only in a look whose page shows it. On the next page the number can be smaller again.
  - One that names another person, instance or kind of action than you filter by is left out without a mark, and is not counted.
- **If more than 10,000 entries are not copied yet,** both records can be used and are compared, but the same two kinds of damage behind the first 10,000 such entries show only in the same way, or not at all. So “not copied yet” does not say there that each of them is whole. The [daily check](#the-daily-check) reads every one of them and tells such damage.
- **If the first record alone was put back from an older backup,** it is exactly the beginning of the second one. Everything is then shown from the second, with the same sentence. So put back the whole database, never one of its tables. The first new action ends that state, since it takes the number of an older one:
  - **If more than 1,000 of the newest entries differ,** the history is not shown any more. Otherwise the new action stands marked in doubt at the place of the old one, below newer ones, with both versions. People who look at their own actions see the mark there without their new action if the old one was somebody else's.
  - **No later action of that kind is copied any more,** and the log of the recovery Worker says so. Both records keep what they have.
  - **Stop every server and every recovery Worker before anybody acts,** and [keep the database as it is](#putting-back-product-2s-database) before you put back the whole one. The second record in it is the only one that holds the actions since the backup.
- **Such looks take longer.** With 1,050,000 entries in memory and only the first record usable each look took 1.2 to 1.4 seconds, with only the second 2.0 to 2.6, where the first was put back from an older backup 4.4 to 5.1, and with 400,000 entries not copied yet 1.3 to 1.4 (measured on 2027-01-01). The page says that it is loading meanwhile, and every **Load more** takes as long again. Only after 30 seconds does the server give up a request.
- **After a restart of the computer that the database runs on, the first look can be refused,** since everything comes from the disk then. At 1,050,000 entries that happened with only the second record usable. With only the first it took 3.8 seconds, and 7.6 to 8.2 where the first was put back from an older backup. Ask again: the next look can succeed if the memory of the database computer holds what the refused one read. That was not measured.
- **An export that damage concerns has `INCOMPLETE` in its name.** `marks` inside it names the places, `completeness` the numbers and whether the two records could be compared. An entry without a mark agrees in both records where they could. `older` in it says when the older entries were checked.
- **Check the disk of the database first.** A damaged entry means that something changed stored data, and it need not be the only one.
- **Repair nothing by hand, and put back no backup for a single entry:** that would lose every action since. **Keep the backups from before the damage** instead. The entry can be read in one of them: restore it as a database of its own beside the one in use, start no server and no recovery Worker on it, and ask it [who acted on an instance](#who-acted-on-an-instance).
- **In local mode** the history is read from one record alone. It marks what cannot be read or is missing, and does not notice an entry that was changed into another sound one.

#### The daily check

With a shared database a recovery Worker reads both records whole once a day, whether or not somebody looks, so that damage is noticed while there are still backups from before it. If it finds any, the page **Incidents** says so under “Incomplete histories” with the numbers, and the log of the recovery Worker repeats the line every day, since nothing repairs the damage by itself.

- **If the page says that the check is late, or that none has ended yet,** two days went by without one, after an update or an installation only one. Check that a recovery Worker runs and what it reports. It says so too if no check ever began, but never of a history without entries. Local mode has no such check.
- **It takes minutes and holds nobody up.** With 13 million entries of tasks and 1.3 million of what operators did, it took 5.3 minutes. In a database that was just put back and that PostgreSQL has not cleaned yet (`VACUUM`), its last part alone, the counting through the indexes, took 14.3 minutes instead of less than one. Looks at the history meanwhile took 22 milliseconds, the slowest 65 (hosted runner with 4 processors, 2027-01-01).
- **The check can count more than the history marks.** It names 1,000 damaged or missing entries of each of the two histories and only counts the others. Such an entry is marked only where a page reaches it. The page Incidents and the sentence on top of each history say how many there are. Once the disk is repaired, the next check marks and counts what is left. What the check names is marked from then on, and an entry that you repaired loses its mark at once. It is still counted until the next check has ended, by the page Incidents always and by the sentence on top where the page does not reach the entry. Where the second record names another person, instance or kind of action beside an entry than the entry itself does, a look among the newest entries notices that before the check only if it selects by it. The check also compares the instance that the first record names beside each entry, by which the lists find what to read again. Where only that is damaged, the entry is marked in doubt with its one version. A list may then show what an action changed in its instance some time later than usual.
- **The sentence on top names what nobody has compared yet.** Where more than 10,000 entries came since the last check began, it says for example that numbers 99,001 to 120,500 are not checked yet. The next check compares them.
- **If the page Incidents says that an index lacks entries,** no entry is lost, but a history that shows a selection can leave some out without a mark. The sentence on top of such a history says so. Stop all servers and recovery Workers, since nothing can be written to a table meanwhile, and run the command that the page names, such as `REINDEX TABLE bpmn_platform.audit_work_events;`. It builds all indexes of that table anew from its entries. If it fails, the table itself is damaged. It does not bring back an index that is gone altogether, as one can be after you put back a backup that was made while the index was unfinished. If the page still names an index as one that cannot be used after the next check, build it [with its statement in the README of the updates](../platform/apps/postgresql-migrate/README.md#building-the-indexes-of-the-action-history-before-the-update). Where the database cannot read an entry of a table, the check may be unable to count the indexes of that table. The page then names the table instead, and until a check after the repair nobody knows whether one of its indexes lacks entries. Both pages repeat what the last check found until the next one has ended.
- **To have everything checked again at once,** as after a repair of the disk, stop the recovery Workers, since a check under way would go on where it was. Run `UPDATE bpmn_platform.action_history_checks SET began_at_epoch_ms = floor(extract(epoch FROM now()) * 1000)::bigint - 86400000, through_ordinal = NULL, checked_ordinal = NULL, found_damaged = NULL, found_missing = NULL, counting = NULL;`, then start them again. The pages repeat what the last check found until the new one has ended. Do not delete the rows of this table: then the page says at once that no check has ended.

### Beginning the search for instances anew

The search forgets what it found and looks through the engine's instances from the beginning. Nothing is lost, since it finds each of them again. Until it is through, the page Incidents says that the platform is still looking and that some instances may be missing in the lists. The task list says so once the first of them is found:

```sql
DELETE FROM bpmn_platform.operate_instance_search;
```

## If records of instances are lost

A failing disk, or rows deleted by hand, can also take the record of an instance itself. Each instance has two such records, one for the open tasks and one for the operations. Where records for the tasks are gone, the Work page says that the platform lost its record of so many instances. The Incidents page says it of both, each with its own number. The server's log has a line about it. The lists go on with all other instances. The instances themselves run on in the engine.

Meanwhile a task or an incident of a lost instance can be missing in these lists, and an entry that somebody looks for and that is not there is never told as certainly done: the answer names the lost record as a possible cause. The history of a lost instance is not available. The step metrics of every version say that they may be wrong by as many instances as lost their record for the operations.

1. **Check the disk and [copy the database](#taking-a-backup) as it is now** before anything else. The two statements below then run in `psql -X --dbname="$DATABASE"`.
2. **Have the instances recorded again.** Product 2 keeps the confirmed start of each instance in a table of its own and makes both records from it. The first statement below asks for that again wherever one of the two is gone, and names the instances. The recovery Workers then record and read them like new ones, and their open tasks and incidents are in the lists again. An instance that has ended is recorded too, and its history is read as far as Temporal still keeps it. Repeat the statement after some minutes. When it returns nothing, every instance with a confirmed start is recorded again. An instance that it names each time cannot be recorded, and the log of the recovery Worker [says why](../platform/apps/recovery-worker/README.md#items-given-up-for-good).
   - Do not wait for all of them to show in the lists: one without an open task or incident is in no list, and one that has ended leaves them as soon as its end is read.
   - Of an instance that ended and whose history is lost here, and that Temporal has deleted too, nobody can tell the end any more. Both lists stay incomplete until an operator [releases it](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#releasing-them) on the Incidents page.
3. **Decide about the rest.** Where nothing is left of the start either, the statement does not name the instance. If it began within about the last two days, the [search for instances without a record](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#instances-without-a-record) finds it by itself within a day and takes it up as after a restore. It does not find an instance that a Message began and whose Message is still stored here, since that counts as a record. Such a one, and an older one, is brought back only by [a backup from before the loss](#putting-back-product-2s-database), which is for the whole database and loses what the backup lacks. An instance that a planned start began needs none of this while the row of that start is stored here: it is recorded again by itself, however old it is.
4. **Say that the loss is dealt with.** Product 2 only knows how many records were lost and not whose, so it cannot see that they were made again. Run the second statement below when the first one returns nothing and you have decided about the rest.
   - Look at the last table that it prints, with the columns `settled_for_operations` and `settled_for_tasks`. The two locks before it also print a row each, whatever becomes of the rest.
   - **That table has one row:** the loss is dealt with. The two numbers are how many records are settled in all, for the operations and for the tasks, those of earlier losses and the [deleted instances](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#deletion-of-ended-instances) included. Both pages then stop telling of these records, and the server says of an entry that is not in its lists that it is gone, as before the loss. Records that are lost later are told again.
   - **It has no row:** nothing was changed, and both pages go on telling of the loss, because an instance with a confirmed start still lacks a record. Go back to step 2. An instance that just started lacks its records for a moment too, so where many start, run it again, if need be at a quiet time.
   - What it cannot check is an instance without a start, so step 3 comes first: nobody is told any more of one that is still missing then.
   - If you put lost rows back into these tables by hand afterwards, run it again. Otherwise as many later losses are not told.

The step metrics can count an instance twice that had ended before the loss and is recorded again. A version whose numbers still hold instances without a record goes on saying so after step 4. The other versions stop.

```sql
UPDATE bpmn_platform.confirmed_process_instances AS started
SET operate_pending = true, work_pending = true
WHERE started.state = 'confirmed' AND (
  NOT EXISTS (SELECT 1 FROM bpmn_platform.operate_process_instances AS known WHERE known.process_instance_id = started.process_instance_id)
  OR NOT EXISTS (SELECT 1 FROM bpmn_platform.work_processes AS known WHERE known.process_instance_id = started.process_instance_id)
)
RETURNING convert_from(started.process_instance_id, 'UTF8');
```

This is the second statement, for step 4. It locks both counters first, so that no instance is registered between the count and the change, and it looks for missing records and counts in one step, so that a record lost at that moment is not settled with the others:

```sql
BEGIN;
SELECT 1 FROM bpmn_platform.operate_incident_snapshot_control FOR UPDATE;
SELECT 1 FROM bpmn_platform.work_snapshot_control FOR UPDATE;
WITH kept AS (
  SELECT
    (SELECT count(*) FROM bpmn_platform.operate_process_instances WHERE observation <> 'deleted') AS for_operations,
    (SELECT count(*) FROM bpmn_platform.work_processes WHERE observation <> 'deleted') AS for_tasks
  WHERE NOT EXISTS (
    SELECT 1 FROM bpmn_platform.confirmed_process_instances AS started
    WHERE started.state = 'confirmed' AND (
      NOT EXISTS (SELECT 1 FROM bpmn_platform.operate_process_instances AS known WHERE known.process_instance_id = started.process_instance_id)
      OR NOT EXISTS (SELECT 1 FROM bpmn_platform.work_processes AS known WHERE known.process_instance_id = started.process_instance_id)
    )
  )
), operations AS (
  UPDATE bpmn_platform.operate_incident_snapshot_control AS control
  SET settled_losses = control.population_head - kept.for_operations FROM kept
  RETURNING control.settled_losses
), tasks AS (
  UPDATE bpmn_platform.work_snapshot_control AS control
  SET settled_losses = control.population_head - kept.for_tasks FROM kept
  RETURNING control.settled_losses
)
SELECT operations.settled_losses AS settled_for_operations, tasks.settled_losses AS settled_for_tasks
FROM operations, tasks;
COMMIT;
```

## If the engine waits for one instance without an end

The Incidents page names an instance that the engine waits for and that does not answer. If the page says that the instance does not confirm a Message, a Signal or its start, this section is not for you: go on [here](../platform/apps/server/README.md#an-instance-that-does-not-answer). Of the others the engine gives most up by itself, after at least ten minutes. It does not give up Signals that this instance sent itself and that only the instance can still name. To go on without them would lose them, and nobody would hear of it. Until this is settled nothing goes on for anybody: no Message, no Signal, no Timer start and no new deployment. It is rare, since the release has to change in the moment in which the instance sends.

It is this case if the page still names the same instance, and no other beside it, after an hour, and the log of the engine Worker has the line “an instance does not say which Signals it threw; its history is read for them”. The line names the Workflow of the instance.

1. **Let the release that the instance ran under before serve it once.** Stop all engine Workers of the present release first, then start those of the one before, and never run both at once. As soon as the page names the instance no more, its Signals are on their way, and you can change back in the same order. If the page says instead that the engine gave no answer, its server is newer than these Workers and cannot tell. Then look in Temporal: the Signals are on their way once the Workflow `runPopulationIngress` has no pending Activity `readPopulationIntents` any more. Nothing is lost so.
2. **Only if that is not possible, delete the instance in Temporal.** What is lost for good: the instance with its open tasks and its history in Temporal, and the Signals that it still owes. Whoever waits for them goes on waiting. To terminate it is not enough, since the engine then still finds what is left of it and waits on. Delete no other Workflow, above all none of the engine's own, since [nothing takes their place](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#what-the-ingress-says-of-itself).

   - Take the Workflow ID from that line of the log, and the address and the Namespace that the engine Workers use. With TLS, an API key or Compose the commands need [a little more](../platform/apps/server/README.md#a-start-whose-outcome-stays-unknown).
   - See that it is the instance that the page names, since the log can name others too. The page shows another ID: `temporal workflow describe --output json` with the options below tells it in the memo, as `processInstanceId`.
   - The command asks once, `Delete Workflow "…"? y/N`. This is the last look at the Workflow ID: compare it with that line, and type `y` only if it is the same. Without a `y` nothing is deleted.

   ```sh
   temporal workflow delete --address ADDRESS --namespace NAMESPACE --workflow-id 'WORKFLOW ID'
   ```

   Temporal takes the order at once and carries it out later, mostly within a minute. It is done once this answers that the Workflow was not found:

   ```sh
   temporal workflow describe --address ADDRESS --namespace NAMESPACE --workflow-id 'WORKFLOW ID'
   ```

   The engine goes on within some minutes after that, and its log says that Temporal holds the instance no more. In Product 2 it is then one that [Temporal does not know](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#instances-temporal-does-not-know), and can be released there.

## Timer starts

A version with a Timer start [begins instances by itself](BPM-PLATFORM-DEFINITION-SCHEDULING-SPEC.md#timers-that-start-instances-by-themselves) at each date of its timer, unless the timer is held. The engine keeps the dates and makes the starts. Product 2 keeps what is wanted of each timer and shows it under Operations, Timers. So it depends on what was put back whether a timer is right afterwards.

A new version of a process [ends what the current one had scheduled](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#versions-lost-with-the-database), also where the current one is a lost one, and restoring that version later does not bring it back. This is why lost versions come back before new ones, and why nobody else deploys until then.

### When Product 2's database alone was put back

The engine did not stop, so every timer went on as it was, active or held, and no date is started twice.

- **A timer that was held or released since the backup** keeps that state. Product 2 takes it over from the engine within about five minutes. One case differs: a hold that the engine had not confirmed yet when the backup was taken is kept, also where the timer was released later.
- **A version that was lost** goes on starting instances, stands in no list, and nobody can hold it here. Bring it back first if that does harm, with “Hold the timer”. Without that choice it takes the state that its timer has in the engine. “Start instances by itself” is not followed for it, since a date long past would start an instance at once.
- **A new version deployed in place of a lost one** is held, since nobody can tell what was wanted of the lost one. Only a version deployed with “Start instances by itself” is active.

The page can show an old timer as “Replaced. A later version starts the process now.” and “Decided after this platform had lost a version of the process or could not read its record”. That version was replaced by a lost one: bring the lost one back, or deploy the process again and release its timer.

### When everything was put back

The timers go on from Temporal's backup as soon as the engine Workers run, which is before Product 2 can show or hold one.

- **An active timer whose date has passed since that backup starts one instance at once,** for the first such date, also if that date had its instance before the loss. The other dates up to now are not made up and stand under “Dates without an instance”.
- **What was held, released or deployed after both backups is forgotten on both sides.** A timer that was held since runs again, and nothing holds it by itself. Where a version was deployed since, the timer of the version before it runs again.

So nobody can hold a timer here before it has had its chance to start one instance. What protects you is step 2: as long as the Workers of the services stand still, such an instance calls none of them. Once Product 2 runs, hold again what was held, deploy again what was deployed, end the instances that are one too many, and only then start those Workers. The dates of a version count from its new deployment, and a fixed date that has passed starts one instance at once. Where that start has already happened, deploy with “Hold the timer”.

#### What the copy tells of the timers

This query only reads. Run it on the database that was kept, with `psql -X --dbname="${DATABASE}_$BEFORE"`, with PostgreSQL alone running on it and no server or Worker of Product 2. If what you kept is a copy of PostgreSQL's files, [start PostgreSQL on it](#copying-postgresqls-files) in a directory of its own; the copy itself stays as it is.

```sql
SET default_transaction_read_only = on;
SELECT convert_from(definition.process_id, 'UTF8') AS process, definition.version,
  timer.wanted, timer.confirmed, timer.engine_state, timer.set_by, timer.set_by_actor,
  to_timestamp(timer.set_at_epoch_ms / 1000.0) AS set_at
FROM bpmn_platform.definition_versions AS definition
LEFT JOIN bpmn_platform.definition_timer_starts AS timer
  ON timer.process_id = definition.process_id AND timer.version = definition.version
ORDER BY process, definition.version;
```

It names every version that was deployed. `wanted` tells whether its timer was to be `active` or `held`, `set_by` and `set_by_actor` who decided that, and `set_at` when. It is empty for a version without a Timer start. Only the newest version of a process that the engine registered runs its timer; an earlier one mostly has `replaced` as its `engine_state`. Where `confirmed` is false, the engine had not confirmed the state yet. A copy from a release before the timers started instances by themselves has no such table.

### When Temporal alone was put back

- **An active timer whose date has passed since that backup starts one instance at once,** as above.
- **A timer that was held since** runs until Product 2 has read it and held it again. That takes up to five minutes from the moment the engine Workers and the recovery Workers run, in local mode the server, and longer with [more than about 1,500 timers](BPM-PLATFORM-DEFINITION-SCHEDULING-SPEC.md#after-a-restored-database).
- **A version that was deployed since** is told as “The engine has lost this version”. The engine has an earlier version for the current one and goes on with that one's timer until the same reading. Product 2 then holds it, and nothing starts by itself until the process is deployed again.

### Where to hold a timer before

If you can choose the time, as before a move of Temporal or an exercise, **hold every timer that must not run, wait until its state is “Automatic starts are paused”, and take the backups after that.** The hold is then in all of them and stays until somebody releases it. Before a restore of Product 2 alone the hold is enough without a new backup, since the engine keeps it and Product 2 takes it over. A hold made after Temporal's backup is not in the engine any more once that backup is put back.

### Before the users come back

Do this under Operations, Timers, in this order. The page shows 100 timers at most: first those that the engine has not confirmed or whose version it has lost, then those with dates without an instance. It says when there are more, but not whether one of the others is in the wrong state. With more than 100 timers, ask for each version that the page does not show: `GET /api/v1/definitions/{processId}/versions/{version}/timer-start` answers with the same state to whoever belongs to the operations group.

1. **Wait until the page tells the present state.** No row says “As it was on” with a date any more, and none says that the engine has not confirmed it, except a version that the engine has lost. That takes about five minutes after the recovery Workers were started. “Refresh timers” reads the list again.
2. **Deploy each process again whose version the engine has lost.** The new version takes over what was wanted of the lost one, and its dates count from the new deployment. A fixed date that has passed starts one instance at once. Where that start has already happened, choose “Hold the timer”.
3. **Compare each state with what you want,** and hold or release the timer. A release goes on with the first date after it and makes up none. If a hold is not confirmed, “Ask the engine again” tries it at once.
4. **Look at “Last starts”** where a date may have started twice. “Open instance” leads to the instance, and “Cancel Process” there ends it.
5. **Go through “Dates without an instance”.** Start by hand what is still needed, then choose “Mark as done”. Marks made after the backup are lost, so old entries can stand there again.

### Single starts that somebody planned

A single start that a user planned for a time stands in two places: as a Schedule in Temporal, and as a row in Product 2's database. One planned after the backup of Product 2 still fires, and nothing here shows it or can cancel it. Look in Temporal's Schedules for those that Product 2 no longer shows, and delete there what must not fire. A paused one was cancelled, or its firing failed, and fires no more.

#### A start that was cancelled since the backup

The database that was put back still has such a start as waiting, while Temporal has its Schedule stopped. The page of its version lists it as “Not confirmed” beside the others. Choose “Cancel” there: the cancellation is confirmed at once. Never do that for a start that is to fire.

Somebody may have planned its date again since the backup, under another ID. That start is one of those that nothing here shows, and it still fires. So look in Temporal's Schedules for one that is not paused and runs next at this date, at the first whole second not before it. If there is one, plan nothing: its instance gets into the lists about half a minute after it began.

If you cannot tell, plan the date again: it begins one instance, however many starts are planned for it, and the entry you made ends as started with that instance. Where two are planned, this can take some minutes longer than usual, so wait for it before you start anything by hand.

If you do not know which versions have such starts, this query only reads; run it on the database that was put back, with `psql -X --dbname="$DATABASE"`. It names every start that waits:

```sql
SELECT convert_from(process_id, 'UTF8') AS process, version, convert_from(schedule_id, 'UTF8') AS schedule, due_at
FROM bpmn_platform.definition_schedules
WHERE state = 'scheduled'
ORDER BY process, version, due_at;
```

`due_at` is the planned time in UTC, by which you recognize the start. A program can cancel it by a `DELETE` to its [HTTP route](BPM-PLATFORM-DEFINITION-SCHEDULING-SPEC.md#http-surface), which answers with `cancelled`. In local mode, stop the server, ask a copy of the file `definitions.sqlite` without `bpmn_platform.` and `convert_from`, and start the server again.

## What comes back by itself, and what never does

After Product 2's database alone was put back:

| Comes back by itself | Comes back with your help | Never comes back |
|---|---|---|
| each instance that Temporal still has, with its open tasks, its incidents and its state, [once its version is here](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#taking-an-instance-up) | the versions deployed since, by their files | who started such an instance and when; its page says that it was found in the engine |
| the history of such an instance, as far as Temporal still has it, with [a marked gap](kernel/semantics/PUBLICATION-AND-OBSERVATION-SEMANTICS-SPEC.md#steps-that-can-no-longer-be-reached) for the rest | the releases made since, once more | the claims of tasks, the operator history and the action history since the backup |
| the state of each timer, active or held, as [the engine has it](#when-product-2s-database-alone-was-put-back) | the timer of a version deployed since, with that version | who held or released a timer since, who started an instance by hand beside it, and which dates without an instance were marked as done |
| the end of a planned start that fired since, and its instance, if Temporal still has that; otherwise it is told as [“Outcome no longer known”](BPM-PLATFORM-DEFINITION-SCHEDULING-SPEC.md#unknown-outcome) once its date has passed, and can be removed. One cancelled since, whose stopped Schedule Temporal still has, is listed as “Not confirmed” until you [cancel it once more](#a-start-that-was-cancelled-since-the-backup) | a start planned since: it fires all the same, unless you [delete it in Temporal](#single-starts-that-somebody-planned) | the row of a start planned since |
| the end of an instance that ended meanwhile, if Temporal still has it | a start that is [sent again with the same `startId`](BPM-PLATFORM-HUMAN-WORK-SPEC.md#a-start-repeated-after-the-database-was-restored): it finds its instance, as long as Temporal still has that | an instance that began after the backup and that Temporal has deleted by now: nothing here ever names it |

Where the backup is older than the retention period, send no start again before you know from elsewhere that its instance never ran. The old `startId` finds an instance that Temporal still has, and begins a second one where Temporal has none any more. A new `startId` always begins another one.

The same holds for a Message: under its old identifier the engine gives its first answer as long as Temporal still has that, and delivers it a second time after that. So where the backup is older than the retention period, repeat no payment before you have looked at its instance.

**A Signal is worse, since it goes to everybody.** Once neither side knows it any more, the same request reaches everybody who waits by then a second time, and every process that begins with it begins once more. So where the backup is older than the retention period, send no Signal again, under the old identifier or a new one, unless everybody may receive it twice.

## The commands

They are for PostgreSQL 18 and need its own programs in that version, and an administrator of the server (a superuser). Run them on any computer that has these programs and reaches the server, all in one shell; a query that stands in a sentence of this guide runs in `psql -X --dbname="$DATABASE"`. Only [copying the files](#copying-postgresqls-files) is done on the server's own computer. With the Compose file of this repository use [those further below](#with-compose) instead.

**A block worked if it prints no line with `error` and, where the text names one, the last line.** A block in brackets stops at its first error, and its last line then does not appear. Stop as well, and read [what to do then](#when-a-command-fails). **No command here deletes a database or writes over one:** a block that changes something stops if one of its settings is missing, or if what it would make is there already. So a block that is pasted twice, or into a shell without the settings, changes no data.

### What to set first

```sh
export PGHOST=localhost PGPORT=5432 PGUSER=postgres
export DATABASE=bpmn_platform BACKUPS=/var/backups/bpmn
export MIGRATION_PASSWORD='' RUNTIME_PASSWORD=''
export BEFORE="before_$(date -u +%Y%m%d_%H%M%S)" && echo "$BEFORE"
```

| Name | What it is |
|---|---|
| `PGHOST`, `PGPORT`, `PGUSER` | the server and its administrator |
| `DATABASE` | Product 2's database |
| `BACKUPS` | a folder that exists, on another disk than the database's |
| `MIGRATION_PASSWORD`, `RUNTIME_PASSWORD` | the passwords of the two roles, as they stand in the settings of Product 2, each written between its quotes; needed only on a server without the roles |
| `BEFORE` | goes into the name of everything that this restore keeps. **Write it down.** In another shell set the same value again and not a new one, or the commands do not find what was kept. |

PostgreSQL asks for the administrator's password, unless it stands in a [password file](https://www.postgresql.org/docs/18/libpq-pgpass.html). **On Debian and Ubuntu the administrator `postgres` mostly has no password** and gets in only on the server's own computer, under the system's user of the same name. Open a shell of that user there with `sudo -u postgres -i` and leave out `PGHOST=localhost`. Whoever runs the commands has to be allowed to write to the folder of the backups: `sudo install -d -o postgres -m 700 /var/backups/bpmn` makes it for that user.

### Taking a backup

Product 2 goes on meanwhile.

```sh
(
  set -eC
  file="${BACKUPS:?}/${DATABASE:?}-$(date -u +%Y-%m-%dT%H%M%SZ).dump"
  pg_dump --format=custom "$DATABASE" > "$file"
  pg_restore --file=/dev/null "$file"
  ls -l "$file"
  echo "The backup is complete."
)
```

While `pg_dump` runs, PostgreSQL cannot use the space of rows again that are deleted or changed meanwhile, so the database grows. In this release that is little. Once ended instances can be [deleted](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#deletion-of-ended-instances), do not let the first large number of them go during a backup that takes hours, and watch the disk.

`pg_restore` reads the backup once from end to end here, and says so if it is cut or damaged. Then take the backup of Temporal, [with these commands](#temporal-in-postgresql) if it keeps its state in PostgreSQL too.

### Seeing that nobody is connected

```sh
psql -X --dbname=postgres --set=ON_ERROR_STOP=1 --command="SELECT application_name, client_addr, backend_start FROM pg_stat_activity WHERE datname = '${DATABASE:?}'"
```

It has to end with `(0 rows)`, and again a minute later, since a server that has nothing to do can be without a connection for a while. Each other line is a program that still runs, with the address of its computer: stop it there. **A server or recovery Worker that you forget comes back by itself** as soon as a database of this name is there again, and lets people in before you are done.

### Keeping the database that is there

This gives it another name, `bpmn_platform_` and the value of `BEFORE`, and copies nothing. It works only while nobody is connected.

```sh
(
  set -e
  : "${DATABASE:?}" "${BEFORE:?}"
  psql -X --dbname=postgres --set=ON_ERROR_STOP=1 --command="ALTER DATABASE \"$DATABASE\" RENAME TO \"${DATABASE}_$BEFORE\""
  echo "The database that was there is kept."
)
```

On a new, empty server there is nothing to keep, and it says that the database does not exist.

### The two roles

`bpmn_migration` owns the tables and changes them, `bpmn_runtime` is the one the servers and recovery Workers use. **A backup does not contain them,** and without them it cannot be put back. `psql -X --dbname=postgres --command='\du bpmn_*'` names those that the server has. Only where they are missing, as on a new server:

```sh
(
  set -e
  : "${MIGRATION_PASSWORD:?}" "${RUNTIME_PASSWORD:?}"
  psql -X --dbname=postgres --set=ON_ERROR_STOP=1 --single-transaction --file=- <<'SQL'
\getenv migration_password MIGRATION_PASSWORD
\getenv runtime_password RUNTIME_PASSWORD
CREATE ROLE bpmn_migration LOGIN PASSWORD :'migration_password';
CREATE ROLE bpmn_runtime LOGIN PASSWORD :'runtime_password';
SQL
  echo "The two roles are there."
)
```

If your installation has other names in its settings, use those, since the backup names them.

### Putting the backup back

Set the backup first: `export BACKUP=` with the name of its file, not of one that you took after the loss. The database gets the name that it had when the backup was taken.

```sh
(
  set -e
  : "${DATABASE:?}"
  pg_restore --create --exit-on-error --dbname=postgres "${BACKUP:?}"
  psql -X --dbname="$DATABASE" --set=ON_ERROR_STOP=1 --command="ANALYZE"
  echo "The backup is put back."
)
```

### Seeing that it is back

This asks as the role of the servers:

```sh
psql -X --dbname="${DATABASE:?}" --set=ON_ERROR_STOP=1 <<'SQL'
SET ROLE bpmn_runtime;
SELECT convert_from(process_id, 'UTF8') AS process, max(version) AS newest_version FROM bpmn_platform.definition_versions GROUP BY 1 ORDER BY 1;
SELECT count(*) AS instances FROM bpmn_platform.operate_process_instances;
SELECT epoch AS schema FROM bpmn_platform_meta.schema_epoch;
SQL
```

It has to name your processes and about as many instances as there were. Then run the [migration command](../platform/apps/postgresql-migrate/README.md#running-it) of the release you are going to start. It ends with the number of migrations that are applied; if it changes nothing, that is the number in `schema`.

### Seeing which versions waited for the engine

```sh
psql -X --dbname="${DATABASE:?}" --set=ON_ERROR_STOP=1 <<'SQL'
SELECT convert_from(process_id, 'UTF8') AS process, version FROM bpmn_platform.definition_versions
EXCEPT SELECT convert_from(process_id, 'UTF8'), version FROM bpmn_platform.definition_engine_registrations
ORDER BY 1, 2;
SQL
```

`(0 rows)` means none.

### Getting the file of a lost version

Set the checksum that the page names: `export CHECKSUM=` with its 64 characters. A version can have several files, each with its own.

```sh
(
  set -eC
  old="${DATABASE:?}_${BEFORE:?}"
  file="$(psql -X --dbname="$old" --set=ON_ERROR_STOP=1 --tuples-only --no-align --command="SELECT encode(bytes, 'base64') FROM bpmn_platform.exact_artifacts WHERE sha256 = '${CHECKSUM:?}'")"
  if [ -z "$file" ]; then echo "error: the database $old is there and does not have this file"; exit 1; fi
  sum="$(printf '%s\n' "$file" | base64 -d | sha256sum | cut -d ' ' -f 1)"
  if [ "$sum" != "$CHECKSUM" ]; then echo "error: the database $old has this file with a damage"; exit 1; fi
  printf '%s\n' "$file" | base64 -d > "$CHECKSUM"
  echo "The file is there."
)
```

It stands in the folder where you ran this, with its checksum for a name. Without `sha256sum`, as on an older macOS, write `shasum -a 256` instead. **If it says that the database does not have the file,** look in each of [the databases that were kept](#removing-what-was-kept), with `BEFORE` set to the end of its name: after a second restore the file can be in the older one. If it says that the database does not exist, `BEFORE` is not the value that you wrote down. In local mode the copy of the data directory has each file as `artifacts/sha256/` and its checksum.

### The names of the files in the old database

The file that you got has its checksum for a name. This tells the name that each BPMN file, source overlay and DMN file was deployed under:

```sh
psql -X --dbname="${DATABASE:?}_${BEFORE:?}" --set=ON_ERROR_STOP=1 <<'SQL'
SELECT convert_from(source_id, 'UTF8') AS file, source_sha256 AS checksum FROM bpmn_platform.definition_versions
UNION SELECT convert_from(source_overlay_id, 'UTF8'), source_overlay_sha256 FROM bpmn_platform.definition_versions WHERE source_overlay_id IS NOT NULL
UNION SELECT name, sha256 FROM bpmn_platform.definition_decision_files
ORDER BY 1, 2;
SQL
```

### Temporal in PostgreSQL

Temporal has [two databases](https://docs.temporal.io/self-hosted-guide/small-deployment): `temporal` with the instances and `temporal_visibility` with the Workflow list. Yours can have other names: they stand as `databaseName` below `persistence` in [the configuration of its server](https://docs.temporal.io/references/configuration#persistence), and the role as `user` and its password as `password`. If the list is in Elasticsearch or OpenSearch, back that up with its own means, and take the instances' database alone, [as below](#one-database-of-temporal-alone). If the two databases are on another server than Product 2's, set `PGHOST` for it first, and set it back afterwards.

```sh
export TEMPORAL_DATABASE=temporal VISIBILITY_DATABASE=temporal_visibility
export TEMPORAL_ROLE=temporal TEMPORAL_PASSWORD=''
```

**The backup.** Temporal goes on meanwhile. Write the password between its quotes first, if you are going to need it. Take the backup after that of Product 2:

```sh
(
  set -eC
  : "${BACKUPS:?}" "${TEMPORAL_DATABASE:?}" "${VISIBILITY_DATABASE:?}"
  taken="$(date -u +%Y-%m-%dT%H%M%SZ)"
  for name in "$TEMPORAL_DATABASE" "$VISIBILITY_DATABASE"; do
    pg_dump --format=custom "$name" > "$BACKUPS/$name-$taken.dump"
    pg_restore --file=/dev/null "$BACKUPS/$name-$taken.dump"
    ls -l "$BACKUPS/$name-$taken.dump"
  done
  echo "The backup of Temporal is complete."
)
```

**To put it back,** first stop Temporal and set the two files: `export TEMPORAL_BACKUP=` with that of the instances and `export VISIBILITY_BACKUP=` with that of the list, both with the same time in their names. This looks whether both can be read and then keeps what is there, either both databases or none; on a new server leave it out:

```sh
(
  set -e
  : "${TEMPORAL_DATABASE:?}" "${VISIBILITY_DATABASE:?}" "${BEFORE:?}"
  pg_restore --file=/dev/null "${TEMPORAL_BACKUP:?}"
  pg_restore --file=/dev/null "${VISIBILITY_BACKUP:?}"
  psql -X --dbname=postgres --set=ON_ERROR_STOP=1 --single-transaction \
    --command="ALTER DATABASE \"$TEMPORAL_DATABASE\" RENAME TO \"${TEMPORAL_DATABASE}_$BEFORE\"" \
    --command="ALTER DATABASE \"$VISIBILITY_DATABASE\" RENAME TO \"${VISIBILITY_DATABASE}_$BEFORE\""
  echo "What Temporal had is kept."
)
```

Only on a server without Temporal's role, make it with the password that Temporal uses:

```sh
(
  set -e
  : "${TEMPORAL_ROLE:?}" "${TEMPORAL_PASSWORD:?}"
  psql -X --dbname=postgres --set=ON_ERROR_STOP=1 <<'SQL'
\getenv temporal_role TEMPORAL_ROLE
\getenv temporal_password TEMPORAL_PASSWORD
CREATE ROLE :"temporal_role" LOGIN PASSWORD :'temporal_password';
SQL
  echo "The role of Temporal is there."
)
```

Then:

```sh
(
  set -e
  : "${TEMPORAL_DATABASE:?}" "${VISIBILITY_DATABASE:?}" "${VISIBILITY_BACKUP:?}"
  pg_restore --create --exit-on-error --dbname=postgres "${TEMPORAL_BACKUP:?}"
  pg_restore --create --exit-on-error --dbname=postgres "$VISIBILITY_BACKUP"
  psql -X --dbname="$TEMPORAL_DATABASE" --set=ON_ERROR_STOP=1 --command="ANALYZE"
  psql -X --dbname="$VISIBILITY_DATABASE" --set=ON_ERROR_STOP=1 --command="ANALYZE"
  echo "Temporal is put back."
)
```

**It is back** if this names the Namespace of Product 2 and about as many running Workflows as there were. The tables are Temporal's own, so another release of it can have others:

```sh
psql -X --dbname="${TEMPORAL_DATABASE:?}" --set=ON_ERROR_STOP=1 --command="SELECT name AS namespace FROM namespaces ORDER BY 1"
psql -X --dbname="${VISIBILITY_DATABASE:?}" --set=ON_ERROR_STOP=1 --command="SELECT count(*) AS running FROM executions_visibility WHERE status = 1"
```

Once Temporal runs again, `temporal operator namespace describe --namespace` with that name has to answer.

**If it stopped halfway,** this keeps whatever stands under the two names now and changes nothing else. Then repeat the block that puts back:

```sh
(
  set -e
  : "${TEMPORAL_DATABASE:?}" "${VISIBILITY_DATABASE:?}"
  psql -X --dbname=postgres --set=ON_ERROR_STOP=1 <<'SQL'
\getenv temporal TEMPORAL_DATABASE
\getenv visibility VISIBILITY_DATABASE
SELECT format('ALTER DATABASE %I RENAME TO %I', datname, datname || to_char(now() AT TIME ZONE 'UTC', '"_unfinished_"YYYYMMDD_HH24MISS'))
FROM pg_database WHERE datname IN (:'temporal', :'visibility') \gexec
SQL
)
```

#### One database of Temporal alone

As when only the Workflow list was lost, or the list is not in PostgreSQL: use [the commands for Product 2's database](#taking-a-backup) with another value. Set `DATABASE` to that database and `BACKUP` to its file, keep what is there, put the backup back, and set `DATABASE` to Product 2's again.

### Copying PostgreSQL's files

This is for a server that no longer starts, a database that `pg_dump` cannot read any more, and a move to a larger disk. The copy has every database of the server in it, damage included. [A part of the files is of no use, and neither is a copy made while the server runs.](https://www.postgresql.org/docs/18/backup-file.html)

**Look up where they are while the server still runs,** and keep the answer outside the database:

```sh
psql -X --dbname=postgres --set=ON_ERROR_STOP=1 <<'SQL'
SHOW server_version;
SHOW data_directory;
SHOW config_file;
SELECT spcname AS tablespace, pg_tablespace_location(oid) AS directory FROM pg_tablespace WHERE pg_tablespace_location(oid) <> '';
SQL
```

If it is too late for that, look at the settings of the service that starts PostgreSQL. On Debian and Ubuntu `pg_lsclusters` names the directory also while the server is stopped. If the last table has rows, those directories belong to the database too. Then what follows is not enough, and it stops by itself.

**On Debian and Ubuntu the settings lie elsewhere,** in `/etc/postgresql/18/main`: `postgresql.conf`, `pg_hba.conf` and others. `SHOW config_file` tells it. The copy lacks them then, so for another computer copy that folder too.

**First, stop everything that uses this server,** also Temporal if its databases are there, and then PostgreSQL itself, with the service manager of the computer: on Debian and Ubuntu `sudo systemctl stop postgresql`. `pg_isready` then says `no response`.

**Second, open a shell as `root` on the server's computer,** with `sudo -i`, since nobody else may read the files. Set the directory that you looked up, and a file for the copy on another disk with as much room:

```sh
export DATA_DIRECTORY=/var/lib/postgresql/18/main
export COPY="/var/backups/bpmn/postgresql_$(date -u +%Y%m%d_%H%M%S).tar"
```

**Third, copy the files and compare the copy with them.** It needs GNU `tar`, which Linux has:

```sh
(
  set -eC
  : "${COPY:?}"
  cat "${DATA_DIRECTORY:?}/PG_VERSION"
  links="$(find "$DATA_DIRECTORY/" -type l)"
  if [ -n "$links" ]; then printf 'error: a part of the files lies elsewhere: %s\n' "$links"; exit 1; fi
  tar -C "$DATA_DIRECTORY" -cf - . > "$COPY"
  tar -C "$DATA_DIRECTORY" --compare --file="$COPY"
  ls -l "$COPY"
  echo "The copy is whole."
)
```

**If it says that a part lies elsewhere,** the write-ahead log (`pg_wal`) or a tablespace is on another disk, and the directory has only a link to it. A copy would lack that part, and a server started on the copy would write into the original one. Then follow [PostgreSQL's own text](https://www.postgresql.org/docs/18/backup-file.html): copy every directory that a link points to as well, and in the copy let the links point to the copies before anything starts.

If it names files that differ or changed, PostgreSQL still ran: stop it and copy again. If it names files that cannot be read, the disk is failing. The copy then lacks something that nobody can bring back, so keep the disk as well.

**To start on the copy,** as `root` too, set a directory that does not exist yet, and unpack it there. The files keep their owner and rights:

```sh
export NEW_DIRECTORY=/srv/postgresql-copy
(
  set -e
  ls -l "${COPY:?}"
  mkdir "${NEW_DIRECTORY:?}"
  tar -C "$NEW_DIRECTORY" -xpf "$COPY"
  echo "The copy is unpacked."
)
```

Write the new directory as `data_directory` into the file that `SHOW config_file` named, or into the settings of the service if that file lies in the data directory itself. Then start PostgreSQL, in the same main version as before. `SHOW data_directory` has to name the new one. It goes on where the old server stopped.

### When a command fails

| What it says | What to do |
|---|---|
| `is being accessed by other users` | [Look who is still connected](#seeing-that-nobody-is-connected), stop it, and repeat the command. |
| `role "…" does not exist`, from `pg_restore` | Create [the two roles](#the-two-roles), or [that of Temporal](#temporal-in-postgresql). If it is another name, it is the administrator that owned the database: `CREATE ROLE` with that name. Then [begin again](#beginning-again). |
| `database "…" already exists`, from `pg_restore` | It changed nothing. [Keep the one that is there](#keeping-the-database-that-is-there) first, then repeat it. |
| `database "…" already exists`, from the renaming | `BEFORE` is that of another restore. [Set it anew](#what-to-set-first) and repeat the command. |
| `parameter null or not set` behind a name, or the same in other words | This shell lacks that setting, and nothing was changed. [Set it](#what-to-set-first), and `BEFORE` to the value you wrote down. |
| `cannot overwrite existing file`, `file exists`, or `is there already` | What the block would make is there, and nothing was changed. It has run before, or `BEFORE` is that of another restore. |
| `permission denied for table` or `for schema` | The tables were put back without their owner. [Begin again](#beginning-again), as an administrator and with the roles there first. |
| `No space left on device` | [The disk is full](#when-the-disk-is-full). |
| `server version mismatch` | Use the programs of the server's own version. |
| `pg_dump` or the renaming fails on a damaged database, or PostgreSQL does not start | [Copy its files](#copying-postgresqls-files), then put the backup back on a new server. |

### Beginning again

Only after `pg_restore` stopped halfway. This gives the half-filled database another name, `bpmn_platform_unfinished_` with the time, so nothing is lost even if it was the wrong one:

```sh
(
  set -e
  : "${DATABASE:?}"
  psql -X --dbname=postgres --set=ON_ERROR_STOP=1 --command="ALTER DATABASE \"$DATABASE\" RENAME TO \"${DATABASE}_unfinished_$(date -u +%Y%m%d_%H%M%S)\""
  echo "The unfinished database has another name."
)
```

Then repeat [the block that puts back](#putting-the-backup-back).

### Removing what was kept

**Not on the day of the restore.** Wait some days, until somebody has seen that everything is back and that nobody needs the old files, claims and histories any more. After a restore because of a damaged action history that is as long as [who did what](#who-acted-on-an-instance) may have to be proved. This names what restores have kept and how large each is:

```sh
psql -X --dbname=postgres --set=ON_ERROR_STOP=1 --command="SELECT datname AS database, pg_size_pretty(pg_database_size(datname)) AS size FROM pg_database WHERE datname ~ '_(before|unfinished)_[0-9]{8}_[0-9]{6}\$' ORDER BY 1"
```

PostgreSQL's own program [`dropdb`](https://www.postgresql.org/docs/18/app-dropdb.html) removes one of them for good, and does not ask before. Give it one full name from this list, typed out, with the time in it. A name without a time is a database in use.

### With Compose

In the published bundle set these first, in its folder and in each new shell. They need [Docker Compose 2.23](https://github.com/docker/compose/releases/tag/v2.23.0) or newer, which `docker compose version` tells. They stand for the options with which `deploy/evaluation/demo` starts it, and every `docker compose` here then means that installation:

```sh
export COMPOSE_PROJECT_NAME=bpmn-lean-evaluation-published
export COMPOSE_ENV_FILES=deploy/evaluation/published-images.env
export COMPOSE_FILE=compose.yaml:deploy/evaluation/published-images.compose.yaml
```

Run these in the folder of `compose.yaml`, with the options that you start it with. Each stands for the one above with the same name, and [the table of failures](#when-a-command-fails) holds here too. A query that this guide prints alone runs in `docker compose exec postgresql psql --username=bpmn_admin --dbname=` with the name of the database behind it.

#### Taking a backup of both

Product 2 and the engine stand still for a moment, since the file of Temporal can be copied only while nothing writes to it. The backup gets a new folder outside the repository:

```sh
(
  set -eC
  folder="../bpmn-backups/$(date -u +%Y-%m-%dT%H%M%SZ)"
  mkdir -p ../bpmn-backups
  mkdir "$folder"
  docker compose exec -T postgresql pg_dump --username=bpmn_admin --format=custom bpmn_platform > "$folder/platform.dump"
  docker compose exec -T postgresql pg_restore --file=/dev/null < "$folder/platform.dump"
  docker compose stop platform-api platform-recovery-worker bpmn-worker temporal
  docker compose run --rm -T --no-deps --entrypoint sh temporal -c 'cd /var/lib/temporal && tar -cf - temporal.db*' > "$folder/temporal.tar"
  tar -tf "$folder/temporal.tar" temporal.db
  docker compose up --no-build --wait
  ls -l "$folder"
  echo "The backup is complete."
)
```

If the last line does not appear, this is no backup: remove its folder, [start everything again](#starting-with-compose) and repeat it.

#### What to set first with Compose

Only for putting back. This names the backups that there are, each with its time in UTC and its files:

```sh
export BEFORE="before_$(date -u +%Y%m%d_%H%M%S)"
ls -l ../bpmn-backups/* && echo "$BEFORE"
```

**Choose the backup yourself:** `export BACKUPS=../bpmn-backups/` with the name of its folder behind it. It is not the newest one if somebody took a backup after the loss, as one should. Its folder has to have `platform.dump` and `temporal.tar`, neither with the size 0. **Write the last line down:** it goes into the name of everything that this restore keeps, and in another shell you set `BEFORE` to it again.

#### On a new computer, or where the volumes are gone

On a new computer first check out the release that made the backup, and run `docker compose build` there. Then start the two databases once, so that they are there empty:

```sh
docker compose up --no-build --wait postgresql temporal
```

After that put back Temporal, then Product 2's database, and start, each with its commands below.

#### Putting back Temporal with Compose

Only when [everything is put back](#putting-back-everything), and then before Product 2's database. The first block looks for the backup and then keeps what is there, in the same volume in a folder with the name `BEFORE` has:

```sh
(
  set -e
  : "${BEFORE:?}"
  ls -l "${BACKUPS:?}/temporal.tar"
  test -s "$BACKUPS/temporal.tar"
  tar -tf "$BACKUPS/temporal.tar" temporal.db
  docker compose stop platform-api platform-recovery-worker bpmn-worker temporal
  docker compose run --rm -T --no-deps -e BEFORE="$BEFORE" --entrypoint sh temporal -c 'cd /var/lib/temporal && mkdir "$BEFORE" && mv temporal.db* "$BEFORE"/'
  echo "What Temporal had is kept."
)
```

The second one unpacks the backup into a new folder and then moves it to its place. It stops if a state of Temporal is there: then the first block has not run, or Temporal was started since. In that case set [a new `BEFORE`](#what-to-set-first-with-compose) and begin with the first block. If it stops for another reason, repeat it alone. **Do not start Temporal before its last line has appeared:** it would begin empty.

```sh
(
  set -e
  test -s "${BACKUPS:?}/temporal.tar"
  docker compose run --rm -T --no-deps --entrypoint sh temporal -c '
    set -e
    cd /var/lib/temporal
    if ls temporal.db* 2> /dev/null; then echo "error: a state of Temporal is there already"; exit 1; fi
    new="$(mktemp -d ./incoming_XXXXXX)"
    tar -C "$new" -xf -
    mv "$new"/temporal.db* .
    rmdir "$new"
  ' < "$BACKUPS/temporal.tar"
  echo "Temporal is put back."
)
```

#### Putting back Product 2's database with Compose

The first block looks whether the backup can be read, stops Product 2 and keeps the database as `bpmn_platform_` with the value of `BEFORE`:

```sh
(
  set -e
  : "${BEFORE:?}"
  ls -l "${BACKUPS:?}/platform.dump"
  test -s "$BACKUPS/platform.dump"
  docker compose stop platform-api platform-recovery-worker
  docker compose up --no-build --wait postgresql
  docker compose exec -T postgresql pg_restore --file=/dev/null < "$BACKUPS/platform.dump"
  docker compose exec -T postgresql psql -X --username=bpmn_admin --dbname=postgres --set=ON_ERROR_STOP=1 --command="ALTER DATABASE bpmn_platform RENAME TO bpmn_platform_$BEFORE"
  echo "The database that was there is kept."
)
```

The second one puts the backup back. The roles are there already.

```sh
(
  set -e
  docker compose exec -T postgresql pg_restore --username=bpmn_admin --create --exit-on-error --dbname=postgres < "${BACKUPS:?}/platform.dump"
  docker compose exec -T postgresql psql -X --username=bpmn_admin --dbname=bpmn_platform --set=ON_ERROR_STOP=1 --command="ANALYZE"
  echo "The backup is put back."
)
```

#### Seeing that nobody is connected with Compose

```sh
docker compose exec -T postgresql psql -X --username=bpmn_admin --dbname=postgres --set=ON_ERROR_STOP=1 --command="SELECT application_name, client_addr, backend_start FROM pg_stat_activity WHERE datname = 'bpmn_platform'"
```

It has to end with `(0 rows)`. `docker compose stop platform-api platform-recovery-worker` stops the two that use it.

#### Beginning again with Compose

Only after the second block for Product 2's database stopped halfway. The half-filled database gets another name, then repeat that second block:

```sh
docker compose exec -T postgresql psql -X --username=bpmn_admin --dbname=postgres --set=ON_ERROR_STOP=1 --command="ALTER DATABASE bpmn_platform RENAME TO bpmn_platform_unfinished_$(date -u +%Y%m%d_%H%M%S)"
```

#### Seeing that it is back with Compose

```sh
docker compose exec -T postgresql psql -X --username=bpmn_admin --dbname=bpmn_platform --set=ON_ERROR_STOP=1 <<'SQL'
SET ROLE bpmn_runtime;
SELECT convert_from(process_id, 'UTF8') AS process, max(version) AS newest_version FROM bpmn_platform.definition_versions GROUP BY 1 ORDER BY 1;
SELECT count(*) AS instances FROM bpmn_platform.operate_process_instances;
SQL
```

It has to name your processes and about as many instances as there were.

#### Getting the file of a lost version with Compose

Set the checksum that the page names: `export CHECKSUM=` with its 64 characters. What it can say stands [above](#getting-the-file-of-a-lost-version).

```sh
(
  set -eC
  old="bpmn_platform_${BEFORE:?}"
  file="$(docker compose exec -T postgresql psql -X --username=bpmn_admin --dbname="$old" --set=ON_ERROR_STOP=1 --tuples-only --no-align --command="SELECT encode(bytes, 'base64') FROM bpmn_platform.exact_artifacts WHERE sha256 = '${CHECKSUM:?}'")"
  if [ -z "$file" ]; then echo "error: the database $old is there and does not have this file"; exit 1; fi
  sum="$(printf '%s\n' "$file" | base64 -d | sha256sum | cut -d ' ' -f 1)"
  if [ "$sum" != "$CHECKSUM" ]; then echo "error: the database $old has this file with a damage"; exit 1; fi
  printf '%s\n' "$file" | base64 -d > "$CHECKSUM"
  echo "The file is there."
)
```

#### Starting only the servers with Compose

For [the case](#putting-back-product-2s-database) in which the recovery Worker has to wait:

```sh
docker compose up --no-build --wait platform-api
```

#### Starting with Compose

```sh
docker compose up --no-build --wait
docker compose ps
```

Every service has to be `healthy`; `docker compose logs` with its name tells why one is not. **`docker compose down --volumes` deletes both databases,** so never use it here. [Free no space with Docker's own commands](#when-the-disk-is-full) either.

#### Copying PostgreSQL's files with Compose

For the cases [above](#copying-postgresqls-files). The copy goes to a folder beside the backups, better on another disk:

```sh
(
  set -eC
  file="../bpmn-copies/postgresql_$(date -u +%Y%m%d_%H%M%S).tar"
  mkdir -p ../bpmn-copies
  docker compose stop platform-api platform-recovery-worker postgresql
  docker compose run --rm -T --no-deps --user root --entrypoint sh postgresql -c '
    set -e
    cd /var/lib/postgresql
    links="$(find 18 -type l)"
    if [ -n "$links" ]; then echo "error: a part of the files lies elsewhere: $links" >&2; exit 1; fi
    tar -cf - 18
  ' > "$file"
  docker compose run --rm -T --no-deps --user root --entrypoint tar postgresql -C /var/lib/postgresql --compare --file=- < "$file"
  ls -l "$file"
  echo "The copy is whole."
)
```

To start on the copy, set [a new `BEFORE`](#what-to-set-first-with-compose), and `export COPY=` with the name of its file. The copy is unpacked into a new folder first. Then what is there is kept in the volume, in a folder with the name `BEFORE` has, and the copy takes its place. If it stops, set `BEFORE` anew and repeat it:

```sh
(
  set -e
  : "${BEFORE:?}"
  ls -l "${COPY:?}"
  test -s "$COPY"
  docker compose stop platform-api platform-recovery-worker postgresql
  docker compose run --rm -T --no-deps --user root -e BEFORE="$BEFORE" --entrypoint sh postgresql -c '
    set -e
    cd /var/lib/postgresql
    if [ -e "$BEFORE" ]; then echo "error: $BEFORE is there already"; exit 1; fi
    new="$(mktemp -d ./incoming_XXXXXX)"
    tar -C "$new" -xpf -
    mkdir "$BEFORE"
    mv 18 "$BEFORE"/
    mv "$new"/18 .
    rmdir "$new"
  ' < "$COPY"
  echo "The copy is put back."
)
```

Then [start everything](#starting-with-compose). If the last line did not appear, do not start: PostgreSQL would set up an empty database where none is.

#### Removing what was kept with Compose

Days later, as [above](#removing-what-was-kept). The first command names the databases, the other two the folders with the state of Temporal and with PostgreSQL's files, and what a restore that stopped has left as `incoming_`. They say `No such file` where there is none:

```sh
docker compose exec -T postgresql psql -X --username=bpmn_admin --dbname=postgres --set=ON_ERROR_STOP=1 --command="SELECT datname AS database, pg_size_pretty(pg_database_size(datname)) AS size FROM pg_database WHERE datname ~ '_(before|unfinished)_[0-9]{8}_[0-9]{6}\$' ORDER BY 1"
docker compose exec -T temporal sh -c 'du -sh /var/lib/temporal/before_* /var/lib/temporal/incoming_* || true'
docker compose exec -T postgresql sh -c 'du -sh /var/lib/postgresql/before_* /var/lib/postgresql/incoming_* || true'
```

In `docker compose exec --user root postgresql`, `dropdb --username=bpmn_admin` with one full name removes a database and `rm -r` with one full path a folder, both without asking; for the folders of Temporal it is `docker compose exec --user root temporal`. A database or a folder named here is in nobody's use, and everything else is.

## When the disk is full

The logs say `No space left on device`, or `53100` as the `code`. Actions fail, and PostgreSQL may stop. [A full disk damages none of its data](https://www.postgresql.org/docs/18/diskusage.html), so there is nothing to put back.

1. **Stop everything that writes:** every program that starts instances, the servers and recovery Workers of Product 2, the engine Workers, then Temporal and PostgreSQL. With Compose, `docker compose stop` does all but the first.
2. **Delete nothing in the directories of PostgreSQL and Temporal,** least of all in `pg_wal`, and delete no rows. PostgreSQL then does not start any more, or something is lost for good. What may go are files of other programs, and backups of which you have a copy elsewhere. **With Docker, never use `docker system prune` or `docker volume prune` for this:** the first removes the containers that you have just stopped, and `docker volume prune -a` then takes the volumes of both databases for unused and deletes them.
3. **Enlarge the disk,** or copy the whole data directory to a larger one while its server is stopped, for PostgreSQL [like this](#copying-postgresqls-files). With Compose it is the disk on which Docker keeps its volumes.
4. **Start PostgreSQL and wait until `pg_isready` says `accepting connections`.** Then start Temporal, the engine Workers, the recovery Workers and the servers, in this order. With Compose, `docker compose up --no-build --wait` does it.
5. **Open Operations, Incidents.** “The engine of this environment” has to name no fault, and the lists have to say nothing of their age after some minutes. Then repeat what was refused.

If PostgreSQL does not start although there is room, [copy its data directory](#copying-postgresqls-files) as it is and put back the backup.

**A restore needs room too:** as much again as the database has, since the old one stays beside it, and the backup itself on another disk. `SELECT pg_size_pretty(pg_database_size(current_database()));` tells the size. Leave a good part more for PostgreSQL's log. [Remove the old database](#removing-what-was-kept) only when nobody needs its files and histories any more.

## Local mode

**The local Temporal keeps the running instances only if it was started with a file:** `temporal server start-dev --db-filename .data/temporal.db`, as in the [quick start](../platform/apps/server/README.md#quick-start). The path counts from the directory in which you start it, so do that in the root directory of the checkout, and name the same file as before: elsewhere it begins with a new, empty one and names that. Without the option every running instance and every version is lost when Temporal stops, and there is nothing to back up. What it prints at its start tells: `Temporal Persistence:` names the file, or says `in-memory`. Nothing can be saved out of one that is in memory. Let its instances end first, then start anew with a file and an empty data directory.

Local mode keeps everything of Product 2 in its data directory. With the quick start both that and the file of Temporal are in `.data`. **Stop the server, the Worker and Temporal first,** since a file copied while it is written to can be broken. Then copy the whole directory, in the root directory of the checkout:

```sh
(
  set -e
  ls -d .data/temporal.db .data/platform
  folder="../bpmn-local-$(date -u +%Y%m%d_%H%M%S)"
  mkdir "$folder"
  cp -R .data "$folder"/
  ls -d ../bpmn-local-*
  echo "The copy is complete."
)
```

To put it back, stop the three as well. Set the copy, `export COPY=` with one of the names that the block above lists, and keep what is there now:

```sh
(
  set -e
  ls -d .data "${COPY:?}/.data/temporal.db" "$COPY/.data/platform"
  folder="../bpmn-local-before_$(date -u +%Y%m%d_%H%M%S)"
  mkdir "$folder"
  mv .data "$folder"/
  echo "What was there is kept."
)
```

If there is no `.data` any more, leave that block out. Then put the copy in its place. This stops if a `.data` is there:

```sh
(
  set -e
  ls -d "${COPY:?}/.data/temporal.db" "$COPY/.data/platform"
  mkdir .data
  cp -R "$COPY/.data/." .data
  echo "The copy is put back."
)
```

If this one stops halfway, repeat both.

**Before you start the server, look which actions of operators were still open** in the copy, with [this query](../platform/apps/postgresql-migrate/README.md#if-you-go-on-all-the-same). The server sends each of them at its start without a question, and an open cancellation ends its instance.

**Never replace a single file of it:** the files belong together, and with one that is older or missing the server may refuse to start, or can never show the action history again. Make such a copy before every update too, although an update [replaces everything that is stored](../platform/apps/postgresql-migrate/README.md#what-an-update-replaces): a new version may change the files when it opens them, and the version before then refuses them. The steps above hold with the server in the place of the recovery Workers: it searches at its start and then every ten minutes. For [the query of the timers](#what-the-copy-tells-of-the-timers) take a second copy of the directory. In the file `definitions.sqlite` both tables have no `bpmn_platform.` before their names, `process_id` is plain text, and `datetime(timer.set_at_epoch_ms / 1000, 'unixepoch')` gives the time. The history of a long instance is [not guaranteed to be complete](../platform/apps/server/README.md#what-local-mode-does-not-promise) there, with or without a restore.

### If a file of the local mode is damaged or missing

The server names the file in its log, in `file`. If one is missing or empty while others hold data, it does not start, since a new one does not fit the others: beside a new history, for one, the action history could never be shown again.

1. **Stop the server, the Worker and Temporal, and check the disk.** Replace or delete no single file.
2. **Copy `.data` as it is now,** with the first block [above](#local-mode).
3. **Check all five files,** in the root directory of the checkout. This changes nothing in them:

```sh
(
  sound=yes
  for name in definitions.sqlite process-instances.sqlite work.sqlite audit.sqlite incident-audit.sqlite; do
    file=".data/platform/$name"
    found="it is missing or empty"
    if [ -s "$file" ]; then found="$(echo "PRAGMA integrity_check;" | node scripts/local-database.ts "$file" 2>&1)"; fi
    case "$found" in
      *"integrity_check | ok"*) ;;
      *) sound=no; printf '%s:\n%s\n' "$file" "$found" ;;
    esac
  done
  if [ "$sound" = yes ]; then echo "All five files are sound."; fi
)
```

4. **If all are sound,** start the three again. If the line comes back, report it.
5. **If each line about a file speaks of an index,** as `row 3 missing from index` or `wrong # of entries in index` do, its records are whole. Run `node scripts/local-database.ts` with the name of that file, type `REINDEX;`, then press Enter and Ctrl-D. Then check again.
6. **Otherwise put back the whole of `.data`** from a copy that is sound, with the two other blocks [above](#local-mode). What happened since is lost.

**Without such a copy the other files cannot go on either.** Then move `.data/platform` out of the checkout, keep it, and leave `.data/temporal.db` where it is. Start the three again: the server makes a new directory, and the running instances go on in the engine. Lost are the versions, which can be deployed again, who had claimed which task, the action history, the list of the planned starts, and the history of the instances that Temporal has deleted. Go on with step 6 of [putting back Product 2's database](#putting-back-product-2s-database), as after a backup that had nothing in it. The files of the versions are in the directory that you kept, as `artifacts/sha256/` and their checksum.
