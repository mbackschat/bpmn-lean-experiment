# Backup and restore

This guide is for whoever operates Product 2. It says what to back up, what may be put back together, and what to do after a restore, in the order in which one acts. The rules behind it are in the linked specifications.

Two stores belong together. **Temporal** has the engine: every running instance with its state, and the versions they run. **Product 2's database** has what people see and do: the files of the definitions, the lists, the histories read so far, the claims of tasks and the records of who did what. Product 2 can find again in Temporal much of what it lost. Temporal can find nothing again in Product 2.

## Before anything happens

1. **Back up all of these databases, not only Product 2's:** the one of Product 2, the one of Temporal, and the one of Temporal's Workflow list, which is often separate. Without a backup of Temporal, a lost Temporal is the end of every running instance: [Product 2 does not go on with a new engine](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#the-engine-of-this-environment).
2. **Take them in this order: Product 2, then Temporal, then the Workflow list.** After a restore, Product 2 must not be newer than Temporal, and the list must not be older than Temporal. Each backup has to be consistent in itself. That of Product 2 is one snapshot of the whole database, not one of each schema.
3. **Set the retention period of the Namespace to at least twice the age of the oldest backup you would still put back, and to no less than 30 days.** Temporal deletes an instance that long after its end. What ended after the backup and is deleted before Product 2 has read it again is lost here for good. The [quick start](../README.md) sets 7 days. Change it with `temporal operator namespace update --retention`, and do so before a loss: [the new period holds only for instances that end after the change](https://docs.temporal.io/temporal-service/temporal-server#retention-period).
4. **Keep the files of every deployed version outside Product 2 as well:** the BPMN file, its source overlay and its DMN files, byte for byte, with the semantic profile it was deployed under. The engine tells their checksums, not the files.
5. **Give each Product 2 database a Task Queue of its own.** Of two databases at one Task Queue, each takes the instances of the other for its own.

## What may be put back

| What was lost | What to put back |
|---|---|
| only Product 2's database | Only that one. Temporal goes on meanwhile. |
| only Temporal's Workflow list | Only that one. Temporal and Product 2 stay as they are, since the engine does not run from the list. An instance that began after the list's backup and that Product 2 had not recorded yet may not be found, and the notice of failing steps can be incomplete for a time. |
| Temporal | All of them, each from the backup that the order above gives. Product 2 loses what it recorded since, and it has to: it would otherwise show what the engine no longer knows. |
| Temporal, of which there is no backup | Nothing helps. Do not make a new engine for the old database of Product 2. |

**Putting back Temporal alone is not supported,** because Product 2 is then newer than the engine. If it has happened, put back a backup of Product 2 that is older than that of Temporal. If there is none, see [below](#if-only-temporal-was-put-back).

## Putting back Product 2's database

1. **Stop every server and every recovery Worker of Product 2,** and every program that deploys to it or starts instances by itself. Note the time. The engine Workers and Temporal go on. If a copy of the old database still runs somewhere with its servers, stop those too: two of them at one engine do harm that nothing here notices.
2. **Copy the database that is there now, damaged or not, and keep the copy.** It can hold what no backup has: the operator history, the claims, and the files of the versions deployed since. Never start a server on it.
3. **Put the database back,** and use the release that the backup belongs to. For a later release, [run its migrations](../platform/apps/postgresql-migrate/README.md#before-a-migration) first.
4. **Check the address, the Namespace and the Task Queue** in the settings of Product 2. They have to be the ones from before.
5. **Start the recovery Workers and the servers, and let only operators in until step 9 is done.** If you cannot keep the others out, tell them to start and deploy nothing until then. An instance that is still missing looks like one that was never started, and whoever starts it again gets a second one. Leave the programs of step 1 stopped.
6. **Open Operations, Incidents, and look at “The engine of this environment”.** It has to name no fault. If it does, [its table](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#the-engine-of-this-environment) says what to do, and nothing else comes before that.
7. **Wait until “Instances without a record” names a time after the one you noted.** [How long that takes](#how-long-the-search-takes) stands below. The versions it names can be brought back meanwhile.
8. **Bring back the versions that were lost.** That section and “Add BPMN definition” name each with its number and its checksum. Restore them before you deploy anything new of the same process, for the reason under [Timer starts](#timer-starts). Begin with the one that has the highest number, which comes back by its files alone. For each older one choose the version to restore: without that choice its file becomes a new version, and the Timer starts of the current one end for good. [The specification](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#versions-lost-with-the-database) has every case, also that of a version the engine had refused.
9. **Wait for the next round,** at most ten minutes. It takes the instances of those versions up, and “Instances without a record” names no version any more.
10. **Look for [planned starts](#timer-starts) that nothing here shows any more.** Then let everybody in and start the programs of step 1 again.
11. **Look at “Instances Temporal does not know”.** An instance that ran at the time of the backup, ended since and was deleted by Temporal stands there after a while. An hour after it was first missed an operator can [release it](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#releasing-them), which cannot be undone. What was released after the backup stands there again and is released again.

A list can be unavailable right after the start until it was read once, and the step metrics of a version until the histories of its instances were read.

### How long the search takes

The search goes on from the time in the backup, in a round every ten minutes. With a backup older than that the first round begins as soon as a recovery Worker runs, else when the ten minutes are over. An instance that somebody started in the last ten minutes before a round is left to the next one, since its record may just be on its way. So everything is found at the latest 20 minutes after the start, and is in the lists soon after, unless its version is missing. The time that “Instances without a record” names stays 20 minutes behind the last round, to be certain, so it passes the time you noted within half an hour.

**Until then an instance can be missing without a word in the task list.** The task list says that something may be missing from the first instance found until the last one is taken up, but not before. With a backup less than half an hour old the section on the Incidents page does not say that it is still looking either. The time it names is always right.

## Putting back everything

1. **Stop all of Product 2, every program that deploys to it or starts instances, all engine Workers and all Workers that carry out service tasks,** and then Temporal. Note the time. Never point Product 2 at a copy of Temporal while the original still runs: both have the same identity, so Product 2 cannot tell them apart.
2. **Find out which services cannot bear to be called again, and leave their Workers stopped until that is settled.** The instances go on from the state in Temporal's backup. Whatever was done after it is undone in the engine and not in the world: a task completed since is open again, a service that was called since can be called again, and a timer that is overdue fires as soon as the engine Workers run.
3. **Copy what is there now, damaged or not, and keep it,** Product 2's database above all: it is often whole and newer than its backup, and has the operator history, the claims and the files of the versions deployed since. Never start a server on it.
4. **Put back Temporal and its Workflow list,** then Product 2's database, each with the backups that the order above gives. What Temporal itself needs for that stands in [its own guide](https://docs.temporal.io/self-hosted-guide).
5. **Choose the releases.** The engine Workers get the release that ran when Temporal's backup was made: another one may be unable to [carry on the instances](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#steps-the-engine-fails-to-carry-out). They must [never be older than the server](../platform/apps/server/README.md) of Product 2, which else accepts starts that they refuse for good. Product 2's database gets the release its backup belongs to, or a later one after its migrations.
6. **Check the address, the Namespace and the Task Queue** in the settings of Product 2.
7. **Start Temporal, then the engine Workers, then the Workers of the services that can bear it, then Product 2,** and go on with step 6 of [the list above](#putting-back-product-2s-database), again with operators alone.

“The engine of this environment” must not speak of an older state here. If it does, the backup of Product 2 is newer than that of Temporal: stop, and put back an older one. A start that was planned for a time between the backup and now is told as missed and does not happen any more.

## If only Temporal was put back

Product 2 [says so](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#the-engine-of-this-environment) if it notices, which it does only while Temporal shows less than it saw before.

- **An instance that began after Temporal's backup** is unknown there. It can be released, and the release asks for the confirmation that Temporal was put back on purpose and that no other copy of it runs.
- **An instance that went on after that backup** has a history here that the engine no longer knows. It can stay wrong, and Product 2 can give it up.
- **A version that was deployed after that backup** stands here and is not known to the engine. Deploy its files again; they get a new number.

## Timer starts

What a version has scheduled by a Timer start stands in the engine. A new version of a process [ends what the current one had scheduled](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#versions-lost-with-the-database), also where the current one is a lost one, and restoring that version later does not bring it back. This is why lost versions come back before new ones, and why nobody else deploys until then.

A single start that a user planned for a time stands in two places: as a Schedule in Temporal, and as a row in Product 2's database. One planned after the backup of Product 2 still fires, and nothing here shows it or can cancel it. Look in Temporal's Schedules for those that Product 2 no longer shows, and delete there what must not fire. A paused one was cancelled and fires no more.

## What comes back by itself, and what never does

After Product 2's database alone was put back:

| Comes back by itself | Comes back with your help | Never comes back |
|---|---|---|
| each instance that Temporal still has, with its open tasks, its incidents and its state, [once its version is here](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#taking-an-instance-up) | the versions deployed since, by their files | who started such an instance and when; its page says that it was found in the engine |
| the history of such an instance, as far as Temporal still has it, with [a marked gap](kernel/semantics/PUBLICATION-AND-OBSERVATION-SEMANTICS-SPEC.md#steps-that-can-no-longer-be-reached) for the rest | the releases made since, once more | the claims of tasks, the operator history and the action history since the backup |
| the end of a planned start that fired since, and its instance, if Temporal still has that; otherwise, and where it was cancelled since, its row says “scheduled” for good | a start planned since: it fires all the same, unless you [delete it in Temporal](#timer-starts) | the row of a start planned since |
| the end of an instance that ended meanwhile, if Temporal still has it | a start that is [sent again with the same `startId`](BPM-PLATFORM-HUMAN-WORK-SPEC.md#a-start-repeated-after-the-database-was-restored): it finds its instance, as long as Temporal still has that | an instance that began after the backup and that Temporal has deleted by now: nothing here ever names it |

Where the backup is older than the retention period, send no start again before you know from elsewhere that its instance never ran. The old `startId` finds an instance that Temporal still has, and begins a second one where Temporal has none any more. A new `startId` always begins another one.

## Local mode

Local mode keeps everything of Product 2 in its data directory. Copy that directory as a whole while the server is stopped, and the database file of the local Temporal with Temporal stopped as well: a file copied while it is written to can be broken. The steps above hold with the server in the place of the recovery Workers: it searches at its start and then every ten minutes. The history of a long instance is [not guaranteed to be complete](../platform/apps/server/README.md#quick-start) there, with or without a restore.
