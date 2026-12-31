# PostgreSQL recovery worker

This application is the thin shared-mode composition root for the fifteen bounded Product 2 recovery families. It owns one PostgreSQL runtime, one engine-gateway runtime, one lease store, readiness, supervision, and shutdown. Business recovery decisions and candidate identity stay in their owning modules.

The ordinary package loop is database-free:

```sh
./scripts/pnpm.sh --filter @bpmn-lean/platform-recovery-worker test
```

The explicit PostgreSQL 18 witness is separate:

```sh
./scripts/with-postgresql-18.sh ./scripts/pnpm.sh --filter @bpmn-lean/platform-recovery-worker test:postgresql
```

The worker requires `PLATFORM_PROJECTION_REFRESH_AFTER_MS` as the shortest pause between two looks at Temporal's list of running instances (`instances.look` below). A value below 5000 is refused, because each look reads that list whole. Set it well below the API's `PLATFORM_PROJECTION_MAX_AGE_MS`, since a reading that nothing changes is as old as the last look. The looks are planned for the shipped 30 seconds: with 5,000 open instances an age below about 20 seconds has the lists say most of the time that they are old. Above that age the lists of tasks and incidents [say how old they are](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#how-old-a-list-is), and the pages of the instances and the step metrics are unavailable.

The family `operate.step-statistics` counts the instances whose steps nobody has counted, which are those from before migration 0032 and those of which a later migration deleted the count, into the [stored sums of the step metrics](../../../docs/BPM-PLATFORM-SHARED-PERSISTENCE-AND-PROJECTION-PROPOSAL.md#stored-sums-of-the-step-metrics) and has nothing to do afterwards. Until it is through, the step metrics of a version with an uncounted instance are unavailable. A `recoveryFailure` with the `reason` `storedCorruption` in this family names an instance whose stored history is damaged; the metrics of its version stay unavailable.

The family `operate.engine-population` looks every ten minutes whether Temporal still shows [the engine the store belongs to](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#the-engine-of-this-environment).

The family `operate.instance-search` searches the engine every ten minutes for [instances that the store has no record of](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#instances-without-a-record), as after the database was restored. One item is one part of the search: a page of the engine's list, or up to 100 instances that are asked for their start. Every half minute one item is the look for [instances that the engine began by itself](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#instances-the-engine-began-by-itself). After each round the family also asks for up to 100 [released instances](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#releasing-them), each once a day for 30 days.

The two families that keep the lists of tasks and incidents and the histories are `instances.look` and `instances.reading` ([contract](../../../docs/BPM-PLATFORM-SHARED-PERSISTENCE-AND-PROJECTION-PROPOSAL.md#readings-of-the-open-instances)). The first reads Temporal's list of all running instances, 500 a page, and compares the [mark](../../../docs/TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#the-mark-of-each-step) of each with the one that was last read. It asks no Worker of the engine. One item is as much of one look as an attempt has time for; its place in the list waits in the memory of the Worker for the next one. Each page is stored as soon as it is there, so what is new in it is known at once. An attempt begins no page after half of its time, and a page that is under way then may take until a second before its end. After a look the list is left alone for four times as long as Temporal took for its pages, but no longer than until 15 seconds after the look began, and in any case for as long as the pages took and for `PLATFORM_PROJECTION_REFRESH_AFTER_MS`. Where a look, that pause and one page more take over 30 seconds together, the look has a line of its own, since [the lists then grow older than that](../../../docs/BPM-PLATFORM-SHARED-PERSISTENCE-AND-PROJECTION-PROPOSAL.md#limits-with-many-open-instances). A page that fails is asked for again after `PLATFORM_RECOVERY_RETRY_DELAY_MS`, and after five failures in a row the look begins anew.

**How often it asks the list.** The looks and the instance search of one recovery Worker together ask Temporal's list at most 3 times a second. Temporal takes 10 such questions a second for each Namespace and frontend unless `frontend.namespaceRPS.visibility` in its dynamic configuration says otherwise, and [everybody who asks for a list of Workflows or Schedules shares them](../../../docs/BPM-PLATFORM-SHARED-PERSISTENCE-AND-PROJECTION-PROPOSAL.md#readings-of-the-open-instances). Where Temporal has no room for a question (`RESOURCE_EXHAUSTED`), the look waits 1 second, then 2, then 4 each time, and goes on with the same page. If that lasts longer than an attempt, a line says so. The line `System Persistence Max QPS Reached` of a busy store counts as such a refusal too. This is proven on Temporal's SQLite visibility store only, which is also the one of the evaluation distribution.

The family `instances.reading` asks the engine about the instances of which the look, a start or an action told something new, one question for the tasks, the incidents, the steps that wait and [what follows the stored history](../../../docs/BPM-PLATFORM-SHARED-PERSISTENCE-AND-PROJECTION-PROPOSAL.md#the-history-in-a-reading). It reads four instances at a time in each recovery Worker, or more if `PLATFORM_RECOVERY_CONCURRENCY_PER_FAMILY` is higher, and takes all that is due as one batch, up to `PLATFORM_RECOVERY_CANDIDATE_LIMIT` instances. An instance that does not answer holds up one of the four places for its attempt, ten seconds at most in the shipped setting, and then waits longer each time. While nothing is due the family reads [all instances in turn](../../../docs/BPM-PLATFORM-SHARED-PERSISTENCE-AND-PROJECTION-PROPOSAL.md#the-turn-through-all-instances), 4 a second for all recovery Workers together, and an instance with an Activity under way every 20 seconds, less often from 1,667 such instances on.

**No limit holds for all readings together.** The turn keeps to a fifth of the time and the looks to a fifth or, with many instances, to half, but the other readings do not. Up to 83 a second come from Activities under way, which four lanes only bring where one takes less than 48 ms (derived), and those of instances that changed, that Temporal does not know or that do not answer come on top. Where the lanes do not bring them all, the lists grow older and say so.

**Two recovery Workers.** A second one is for failure, not for more instances: it takes over when the first one ends, and with both running fewer open instances are confirmed within the permitted 30 seconds than with one. How many, depends on how long Temporal takes for a page of its list (derived, [how](../../../docs/BPM-PLATFORM-SHARED-PERSISTENCE-AND-PROJECTION-PROPOSAL.md#how-many-instances-a-look-confirms)):

| Time of a page | 0.25 s | 0.46 s | 0.6 s |
|---|---|---|---|
| One recovery Worker | 21,000 | 13,000 | 10,000 |
| Two | 12,000 | 9,000 | 7,000 |

A third and a fourth lower it further. The lists say on and off that they are old [from half of these numbers on, or little more](../../../docs/BPM-PLATFORM-SHARED-PERSISTENCE-AND-PROJECTION-PROPOSAL.md#how-many-instances-a-look-confirms).

One lease lets one of them look at Temporal's list at a time, so the list is not asked more often for the looks. Only a look that takes more than one attempt, as from about 7,500 open instances on, may be begun by both; then the first whole one is stored, and of the other its pages. The list is then read more often, and each look ends later. The readings are shared, so each instance is still read once. But the second Worker brings four places of its own, and eight questions at once can fill the one thread in which a Worker of the engine runs its Workflows (measured on 2026-12-29 with two questions for each instance). With only one such Worker a second recovery Worker therefore makes the lists no newer. No setting limits the questions of all recovery Workers together.

The family `definitions.timer-start` brings the engine what is wanted of [the timers that start instances by themselves](../../../docs/BPM-PLATFORM-DEFINITION-SCHEDULING-SPEC.md#timers-that-start-instances-by-themselves) and reads each of them again after five minutes at the latest. One item is one process with all its timers. An item that the engine cannot answer for is tried again for ever, after pauses that grow to five minutes. A version that the engine lost is reported once and not at each of these tries. The operations group sees its timer as `pending` where an order is open, or where the engine turned out to lack the version; otherwise the timer keeps its state, and `readAt` and the page tell how old that is.

### What the Worker writes

Standard output has at most one JSON line in five minutes about the work, however many instances are open, and [two lines about the engine](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#the-lines-of-the-log): `engineRecorded` when this worker is the first to meet the engine the store then belongs to, which is to be checked before the first deployment, and `engineOther` when it finds another one than that. A server writes the same lines to its standard error.

The line about the work has the `event` `recoverySummary`, in `seconds` the time since the last such line or since the start, and in `families` what each family did in that time. A family that had nothing to do is not named, a count that is zero is left out, and a time in which nobody had work has no line. What was done since the last line is not told when the Worker ends.

```json
{"event":"recoverySummary","seconds":300,"families":{"instances.look":{"claimed":47,"completed":47},"instances.reading":{"claimed":820,"completed":819,"retried":1}}}
```

| Count | Items that |
|---|---|
| `claimed` | the family took up; `instances.reading` takes up the same open instance again and again |
| `completed` | were done |
| `retried` | are taken again later, after a failure or because the engine could not tell yet |
| `permanentlyFailed` | are [given up for good](#items-given-up-for-good) |
| `leaseLost` | another Worker took over meanwhile |

No failure waits for this line. Standard error says at once why something failed, with only what the [failure log](../../foundation/failure-log/README.md) may tell of an error:

| `event` | When | Fields |
|---|---|---|
| `recoveryFailure` | a step met an error, and the item goes on as its outcome says; or the write of its outcome, or the list of the family's items, failed and is tried again | `family`, or `engine` for a read that the engine host failed for any family, `error`, and `repeated` or `others` where earlier ones were not told |
| `recoveryFailure` with a `reason` | an item, or the history of an instance, is [given up for good](#items-given-up-for-good) | `family`, `reason`, `processInstanceId` or `itemKeySha256`, and `error`, whose `cause` is the error behind it where there is one |
| `recoveryFailure` of `instances.reading` with an `error.processInstanceId` | [two attempts in a row to read this instance](../../../docs/BPM-PLATFORM-SHARED-PERSISTENCE-AND-PROJECTION-PROPOSAL.md#instances-that-could-not-be-read) ended with their Worker or failed in its own work on the answer, or PostgreSQL refused what came of it, and both lists tell it as unreadable; it is written once, and again only after an answer came through in between | `family`, `error` |
| `recoveryWorkerFailure` | [the worker ends](#when-the-worker-ends), with exit status 1; a wrong setting of [the connection to Temporal](../../../docs/ARCHITECTURE.md#the-connection-to-temporal) is told as a plain sentence instead | `message`, `family` where one family ended it, `error` with its `cause` |

The same `recoveryFailure` of a family has one line in five minutes, but one with a `reason` or with an instance that is told as unreadable is never held back. A step that waits because the engine answered that it cannot tell has no line of its own and only counts as `retried` in the summary.

### When the worker ends

What fails stays where it fails, and the line above tells the cause. A failed write of one item leaves nothing of it stored, and the item is tried again after a pause that grows to five minutes. The pause stays short where another transaction only came first. A family that could not list or claim its items asks again after a pause of at most five seconds, so that its items are read soon after the fault is over. The worker ends only when the database refuses it: when it does not have the version and the schema epoch this worker is made for, or takes no lease, as when its disk is full, it can only be read or the worker lost its rights. It checks that after each such failure except a write that only came second. A database that is slow, away or cuts the connection is waited for, however long that lasts, and each new attempt uses a new connection; only the start needs a database that answers at once. A family whose list fails every time does not end it, and the items of that family stay as they are meanwhile. Beside the log, the health check shows it: with `PLATFORM_RECOVERY_WORKER_HEALTH_FILE` set, the worker keeps a file at that path that names each such family and since when it fails. The file is there once the start succeeded, and empty while every family can list and claim. A family stays in it until its next batch is over, which can take minutes after a long fault. Two workers must not share a path, or one hides what the other says. The [evaluation distribution](../../../compose.yaml) reads it, so `docker compose ps` calls the worker `unhealthy` after a minute of it, and `docker inspect` shows the family.

### Items given up for good

An item that cannot come right by trying again is given up: no Worker takes it again, also after a restart, and there is no command that has it tried once more. It has one line, written when that is stored; a Worker that dies between the two leaves only what is stored. The line is the only notice that names the reason. The Incidents page [counts and names](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#incomplete-histories) the instances whose execution or steps were given up; no page shows another item, and no readiness check any. The family `instances.reading` gives up a history, never the instance: its tasks and incidents stay current. One whose stored rows are damaged is reported, tried again less and less often, and [told as unreadable in the list](../../../docs/BPM-PLATFORM-SHARED-PERSISTENCE-AND-PROJECTION-PROPOSAL.md#instances-that-could-not-be-read).

| `reason` | Meaning |
|---|---|
| `storedCorruption` | a stored row contradicts itself or cannot be read |
| `missingArtifact` | the stored files of a definition are missing or are not the ones registered |
| `hostIntegrityFailure` | the engine holds another schedule than the stored one, contradicts itself about it, or cannot tell any more whether it fired; then the `cause` says why |
| `startIntegrityFailure` | the engine refused a start that was already accepted here, and the start's own row says `integrityFailure`; or it holds another one in its place, and the row says `addressTaken` |
| `producerGap` | the stored history of the instance is marked as contradicting the engine's |
| `impossibleAuthority` | the engine holds another instance, or another definition, under the id of a registered one, or contradicts itself about a history, such as by a step that is open after the instance has ended |
| `decoderDivergence` | what the engine published does not fit the definition of the instance |
| `changedOverlap` | the engine published something else than before for the same place in the history, or a step that does not fit what is stored, such as one that starts again |
| `work-completion-integrity` | the stored rows of a task completion contradict each other or cannot be read |
| `unrecoverableKey` | the row's own identity cannot be read |
| `unlisted` | a reason this list lacks |

An instance that the engine does not know is not given up. An operator can [release it](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#instances-temporal-does-not-know) on the Incidents page once it is gone for good, and no family reads it from then on. A `recoveryFailure` of `instances.reading` says so once for each, or once in five minutes with their number in `repeated` where there are many. Where the execution was read to its end and only its occurrences were not, the Worker gives those steps up once the engine has been found for an hour, and the step metrics of the version count the instance with a gap. An instance is unknown when it ended while no Worker read it and Temporal deleted it after its retention period, when somebody deleted it, and after Temporal lost its data. Every instance is while the Worker reaches another Temporal server or Namespace than before, so check that address first: while it is wrong, steps can be lost. The Worker asks again after one second and then ever less often, at the latest every five minutes, and reads on once the engine knows the instance again. Each such instance is asked for twelve times in an hour, so 10,000 of them cost 120,000 questions, 33 a second (derived). They come before the turn through all instances and share the readings with the instances that changed. Since when an instance is unknown stands in `unknown_to_engine_since_epoch_ms` of `bpmn_platform.operate_process_instances`.

`processInstanceId` names the instance where the item is one. Other items have identities that a user may have chosen, as a process id or the key of a publication, so `itemKeySha256` stands for them. For an item in a lease it finds what is stored, with the evidence, by `SELECT * FROM bpmn_platform.recovery_leases WHERE encode(sha256(item_key), 'hex') = '…'`; an item with the reason `startIntegrityFailure` has no row there, and its instance or publication is found by its state.

The histories that were given up are in a table of their own, each with its reason, the evidence and the time, which is empty for one from before migration 0052: `SELECT encode(process_instance_id, 'escape') AS instance, part, code, encode(evidence, 'escape') AS evidence, noticed_at_epoch_ms FROM bpmn_platform.operate_history_faults`.

Items that a Worker before this log line gave up have none and get none later. This lists all other items that were ever given up, but no time, which is not stored: `SELECT family, encode(item_key, 'escape') AS item, failure_code, encode(failure_evidence, 'escape') AS evidence FROM bpmn_platform.recovery_leases WHERE state = 'failed' ORDER BY family, item_key`. Its families with the suffix `.before-epoch-22` or `.before-epoch-26` are [earlier diagnoses](../../../docs/BPM-PLATFORM-SHARED-PERSISTENCE-AND-PROJECTION-PROPOSAL.md#snapshot-items-an-earlier-worker-failed), whose items were read again since. Those with the suffix `.before-epoch-34` are histories that an earlier Worker gave up because Temporal no longer held a part of them, where this version enters [a gap](../../../docs/kernel/semantics/PUBLICATION-AND-OBSERVATION-SEMANTICS-SPEC.md#steps-that-can-no-longer-be-reached) instead and goes on, or because the engine did not know the instance or refused its history. All of them are read again, and a history that is still refused is given up again.

A history that is not read for long comes to lack steps, because Temporal keeps what ended for its retention period only. That period must be longer than the longest outage and the time to catch up after it. The Incidents page [warns](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#incomplete-histories) once half of it has passed since a running instance was read whole: start a Worker, or see in its log why it does not get on. More Workers shorten the time to catch up.

What ends with a result of the business has no line, because its own row tells it: a schedule that the engine refused or that missed its time, a definition version that the engine refuses, an incident action whose outcome is unknown, and a completion that the engine rejected.

The worker never migrates, performs a startup population scan, or exposes an HTTP reconciliation path. Apply migrations with `postgresql-migrate` before starting it. [The architecture](../../../docs/ARCHITECTURE.md#applications) owns the application boundary, and [the shared persistence proposal](../../../docs/BPM-PLATFORM-SHARED-PERSISTENCE-AND-PROJECTION-PROPOSAL.md) owns its durability and projection contract.
