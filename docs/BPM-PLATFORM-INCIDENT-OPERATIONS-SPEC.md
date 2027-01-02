# BPM platform incident operations specification

## Status

**Implemented, closure-reviewed, evidence-closed, and graduated.** Product 1 checkpoint `6e2827b0ade639d5fc58d9be1b69b036d4bde941` and correction `c9415167631653c58f15cc6b620354bb989f1a79` are independently approved. Product 2 retains confirmed locators, fresh-aggregates current incidents, authorizes and durably submits exact Retry and root-Process Cancel interactions, records separate incident audit, exposes strict HTTP routes and an Operations workspace, and carries fixed-fixture plus real-Temporal browser evidence. It adds no semantic transition, profile capability, Lean rule, CIB mapping, checked graph, or IL operation.

The implemented [shared-persistence addendum](BPM-PLATFORM-SHARED-PERSISTENCE-AND-PROJECTION-PROPOSAL.md) preserves this public contract through one stored PostgreSQL reading for each instance, one-statement database-clock-bounded reads, an exact registration lookup for mutations, one lease-fenced action recovery family, and a separately ordered incident-audit family. Shared requests never run the local startup bootstrap, fleet-wide incident Query, or audit delivery. The SQLite bootstrap and per-request aggregation passages below describe local mode only.

[PLAN.md](PLAN.md) owns sequencing. The graduated [Service Task incident and retry specification](kernel/semantics/WORK-SEMANTICS-SPEC.md) and [incident-root-cancellation specification](kernel/semantics/WORK-SEMANTICS-SPEC.md) own the existing semantic facts and transitions. The [platform proposal](BPM-PLATFORM-PROPOSAL.md#operations-and-monitoring), [information architecture](BPM-PLATFORM-INFORMATION-ARCHITECTURE-SPEC.md), [UI design specification](BPM-PLATFORM-UI-DESIGN-SPEC.md), [architecture](ARCHITECTURE.md), and [human-work specification](BPM-PLATFORM-HUMAN-WORK-SPEC.md) own the surrounding Product 2 boundaries and reusable patterns.

## Owner question and motivation

What is the smallest complete operator surface that exposes the incident, Retry, and incident-scoped root cancellation already published by Product 1, while remaining restart-safe and honest about uncertain delivery?

M4 makes the implemented engine capability usable in the browser. An operator can find an incident, understand the affected Process and Service Task, retry it, or deliberately cancel its hosting root Process. The platform does not reconstruct that incident from Temporal Event History, Activity failures, retry attempts, a state difference, or its own database. The existing M2 Process-instance search, M3 full-width workspace layout, durable action lifecycle, audit outbox, responsive collection, and diagram presentation provide the product pattern; this specification selects the incident-specific contract.

## Scope

Required scope is one current incident snapshot over Product 2-confirmed Process instances that tells what it lacks, one exact incident detail, durable Retry and Cancel actions, operator authorization, incident-action audit, an Operations workspace, and live browser evidence over the two graduated incident profiles.

Optional scope is an explicit manual refresh control. It may be omitted without changing the contract. The exact actor filter on the authorized audit collection is required.

Excluded scope includes causes, stack traces, retry or attempt counts, arbitrary effect repair, job editing, token movement, general variable editing, migration, ending one called instance alone, Event History rendering, Temporal Workflow control, Process instances not confirmed by Product 2, and every M5 history or mining surface.

## Selected decisions

1. Product 1 adds a closed current-incident Query and a cohesive `process-operations` API. Product 2 never consumes the diagnostic trace Query.
2. Definitions delivers the existing complete confirmed publication `{ instance, locator }` to Operate. The opaque locator bytes and codec remain Product 1-owned and byte-identical to the locator already used by Work.
3. Operate fresh-queries every nonclosed confirmed registration and returns one current snapshot, which names what it lacks when an instance [could not be read](#instances-a-list-could-not-read). A successful zero-incident observation means active with no incident; only a retained instance that ended by BPMN or stopped without a BPMN end means closed.
4. Product 2 publishes only the engine's exact current incident, of any generation, and its matching Retry/Cancel interactions. It adds no cause, priority, retry count, host identity, or inferred status. An open incident it cannot present is not published as an incident but told by its step and a fixed reason ([notices](#incidents-product-2-cannot-present)).
5. One configured operations group authorizes incident list, detail, actions, and incident audit. The fake development actor belongs to both the existing `reviewers` group and the new `operators` group.
6. Every action ID is durably bound to actor, exact published interaction, and complete incident identity before Product 1 is called. Equivalent retries converge; changed content conflicts.
7. Distinct Retry and Cancel action IDs are independently durable and may both reach Product 1. Product 2 chooses no semantic winner among those it took; the existing Workflow input order and semantic transition produce the exact outcomes. It takes no new Retry or Release of an instance, though, [while a cancellation of it has no final result](#a-cancellation-comes-first) (owner, 2027-01-02, in place of the decision of 2026-08-14 that assigned no priority at all).
8. Operate owns action state and a same-transaction audit outbox. The audit foundation owns a separate append-only incident-action sink; the existing Work audit contract and bytes do not change. An entry is never changed. It is removed only together with its ended instance, when the days of that instance are over and deletion is on, and it leaves its mark: its number and the last day of deletion.
9. The primary navigation destination becomes Operations, with Process instances, Incidents, and Audit tabs. Incident selection replaces the collection with a full-width Overview, Diagram, and Audit detail rather than opening a right inspector.

## Product and engine boundary

The Workflow already owns the current committed `openIncidents` collection and ordered `enabledInteractions`. Stage 3 adds one Query that atomically projects only each current open incident and its exactly matching Retry and optional Cancel interaction from the same committed state. Missing, duplicate, reordered, cross-incident, or unsupported interactions make the Query result invalid rather than giving Product 2 permission to repair it.

The private Workflow Query result is closed and includes the semantic Process status so a query against a retained closed execution cannot be mistaken for an active zero-incident Process:

```ts
type TemporalIncidentOperationsSnapshot =
  | null
  | DeepReadonly<{
      instanceId: string;
      status: "running";
      incidents: Array<{
        incident: OpenEffectIncident;
        interactions:
          | [RetryIncidentInteraction]
          | [RetryIncidentInteraction, CancelIncidentProcessInteraction];
      }>;
    }>
  | DeepReadonly<{
      instanceId: string;
      status: "completed" | "cancelled";
      incidents: [];
    }>;
```

`null` is the transient not-started state and maps to unavailable. A terminal status closes the registration, once the retained chain is known to hold the addressed Process identity. A Workflow that Temporal still retains and describes as closed needs no Query: the instance ended, or it stopped without a BPMN end. The Product 1 operation result is then:

```ts
type EngineIncidentObservationResult =
  | DeepReadonly<{
      status: "observed";
      incidents: Array<{
        incident: OpenEffectIncident;
        interactions:
          | [RetryIncidentInteraction]
          | [RetryIncidentInteraction, CancelIncidentProcessInteraction];
      }>;
      heldSteps: HeldStep[];
    }>
  | DeepReadonly<{ status: "closed" }>
  | DeepReadonly<{ status: "unknown" }>
  | DeepReadonly<{ status: "unavailable" }>;
```

`observed` may contain zero incidents and exists only for semantic status `running`. `closed` requires a retained instance of the addressed Process identity that ended by BPMN, or that stopped without a BPMN end because the engine halted it or its execution was ended outside the engine (owner, 2026-12-27). It tells only that nothing more can happen to an incident of the instance, not which of the two it was; the execution publication names the reason of a stop ([host publication](kernel/semantics/PUBLICATION-AND-OBSERVATION-SEMANTICS-SPEC.md#host-publication)). Operate also records its own registration as closed, without this answer, once it retains the execution to that end or stop, because the retained end proves it. Host absence, past the retention period included, is `unknown`; transient not-started state, transport failure, or integrity uncertainty is `unavailable`. Product 1 interprets the stored opaque locator and validates the Query and existing content-bound Retry/Cancel results. It exposes no Workflow ID, Run ID, Task Queue, history field, Activity attempt, or locator.

The Workflow Query is registered for every admitted profile so ordinary confirmed instances return an empty observed set. Product 2 presents an incident of an effect with or without input values, of which it tells [the number alone](#input-values-of-a-step). An incident it cannot present is told as a notice; presenting one needs a change of this specification.

## Public incident contract

Product 2 defines its own strict public projection rather than exporting semantic-core types into HTTP clients:

```ts
type PublicEffectOccurrenceId = DeepReadonly<{
  processInstanceId: string;
  elementId: string;
  activation: number;
}>;

type PublicEffectIncidentId = DeepReadonly<{
  effectId: PublicEffectOccurrenceId;
  /** A positive safe integer; 1 is the first failure. */
  generation: number;
}>;

type PublicEffectIncident = DeepReadonly<{
  kind: "effectExecutionFailed";
  id: PublicEffectIncidentId;
  effect: {
    id: PublicEffectOccurrenceId;
    descriptor: { protocol: string; operation: string };
    /** How many input values the step was given; neither a value nor a name of one is told. */
    withheldInputs: number;
  };
  /** Present exactly when the step belongs to a called process of another file; the version is the engine's number. */
  calledProcess?: { processId: string; version: number; sourceSha256: string };
  /** Present exactly when the step is a Script. */
  script?: true;
  /** Present exactly when the engine told besides how the Script failed. */
  scriptFailure?: "scriptEnded" | "scriptLost" | "scriptMemory" | "scriptName" | "scriptThrew" | "scriptTime";
}>;

type PublicRetryIncidentInteraction = DeepReadonly<{
  kind: "retryIncident";
  incidentId: PublicEffectIncidentId;
}>;

type PublicCancelIncidentProcessInteraction = DeepReadonly<{
  kind: "cancelIncidentProcess";
  /** The hosting instance, also for an incident in an instance it called. */
  processInstanceId: string;
  incidentId: PublicEffectIncidentId;
}>;

type PublicIncident = DeepReadonly<{
  hostingInstance: PublicProcessInstanceIdentity;
  incident: PublicEffectIncident;
  availableInteractions:
    | [PublicRetryIncidentInteraction]
    | [PublicRetryIncidentInteraction, PublicCancelIncidentProcessInteraction];
}>;

type ListedStepTexts = Readonly<{ stepName?: string; businessKeys?: PublicWorkTask["businessKeys"] }>;

type PublicIncidentSnapshot = DeepReadonly<{
  incidents: PublicIncident[];
  unsupportedIncidents?: [PublicUnsupportedIncident, ...PublicUnsupportedIncident[]];
  heldSteps?: [PublicHeldStep, ...PublicHeldStep[]];
  untakenSteps?: PublicUntakenSteps;
  /** The instances with due steps that wait. */
  waitingSteps?: PublicWaitingSteps;
  unread?: PublicUnreadInstances;
  lostRecords?: number;
  lostTaskRecords?: number;
  aged?: PublicAgedReadings;
  everyInstanceAskedSinceEpochMs?: number;
  omittedIncidents?: number;
  omittedHeldSteps?: number;
  lostStepNames?: true;
  unsearchedBusinessKeys?: true;
  unsearchedStepNames?: true;
}>;
```

In the list each incident, notice and held step also has the `ListedStepTexts` that are known; [finding an entry](#finding-an-incident-or-a-held-step) says which. A single incident has none.

`unread`, `lostRecords` and `lostTaskRecords` say [what the lists lack](#instances-a-list-could-not-read), `aged` and `everyInstanceAskedSinceEpochMs` [how old it is](#how-old-a-list-is), `omittedIncidents` and `omittedHeldSteps` [how many entries it does not show](#how-much-a-list-covers). `unsearchedBusinessKeys`, `unsearchedStepNames` and `lostStepNames` are only in the answer to a search.

The incident ID, nested effect ID, effect ID, hosting public Process identity, and Cancel Process identity must all agree exactly for these root-hosted profiles. The complete interaction is copied from the engine publication. The client chooses one published interaction but never constructs an occurrence or broad cancellation request.

The aggregate is ordered by hosting Process-instance ID, effect Process-instance ID, BPMN element ID, numeric activation, and numeric generation. Exact Unicode scalar ordering is used and no database, host, or locale order is public.

## Confirmed registration and current aggregation

The existing Definitions durable publication lifecycle retains its independent Operate and Work acknowledgement markers. Its Operate subscriber changes from `recordProcessInstance(instance)` to `recordConfirmedProcessInstance({ instance, locator })`; no new subscriber or delivery state is added. Operate persists the immutable locator with the existing exact public identity. Re-recording equivalent bytes is idempotent and any identity or locator drift is integrity failure.

Changing the subscriber alone cannot repair registrations whose existing Operate delivery was already acknowledged. Definitions therefore adds one read-only enumeration of every retained `confirmed` publication, including rows whose Operate and Work acknowledgement markers are both false. Before incident handlers, producer reconciliation, or the public server become ready, the composition root runs one bootstrap sweep that idempotently delivers every enumerated `{ instance, locator }` to Operate. A failure of the database, such as a locked file, aborts readiness, while a row that cannot be read is reported to the operator log and passed over, so that one row does not keep every later start from the others; restart repeats the complete sweep, and already-delivered equivalent publications remain idempotent. The sweep has no acknowledgement marker because every startup repeats it. An existing row with identity or locator drift is reported and [shown and used nowhere](BPM-PLATFORM-PROCESS-INSTANCE-SEARCH-SPEC.md#instances-whose-record-is-damaged), and since 2026-12-31 so is a row that a mistake in the program kept from the comparison. Once the bootstrap completes, newly confirmed publications continue through the ordinary acknowledged delivery lifecycle.

Operate classifies each registration privately as active, closed, or indeterminate. Initial confirmed registration is active. `observed`, including an empty incident set, records active; an instance that ended by BPMN or stopped without a BPMN end records closed and contributes no incident; unknown or unavailable records indeterminate, which decides nothing, keeps the registration one that is not closed, and makes the list incomplete. A later successful observation may recover indeterminate to active or closed. Process-instance search remains identity-only and byte-identical.

The incident list covers every registration that is not closed, [however many there are](#how-much-a-list-covers), and says [how old it is](#how-old-a-list-is) and [what it lacks](#instances-a-list-could-not-read). Nothing but a list of which nothing at all is known is unavailable, with `incidentSnapshotUnavailable`. Operate persists no incident row as current semantic authority.

### Instances a list could not read

One instance that cannot be read keeps neither the incident list nor the work list from the others. The snapshot then carries `unread`, and it does so exactly when an open instance is missing from it, or when what it shows of one is [out of date](#how-much-a-list-covers) because somebody acted on the instance.

| Field | Content | Told to |
|---|---|---|
| `causes` | for each cause the number of instances and the time since when | everyone who may read the list |
| `instances` | for each instance whose reading failed its public identity, the cause and the time since when; at most 100, those that failed the longest ago | the operations group |
| `omittedInstances` | how many more instances failed than are named; absent where there is none | the operations group |
| `unnamed` | how many of the unreadable instances cannot be named, because the stored record of their identity cannot be read either; absent where there is none | the operations group |

| Cause | Meaning |
|---|---|
| `notReadYet` | no reading has come to the instance yet, and one of the next asks for it: it [was just registered](BPM-PLATFORM-SHARED-PERSISTENCE-AND-PROJECTION-PROPOSAL.md#instances-registered-after-a-list-was-read), or an update set the stored readings aside; in shared mode the time is the one the list is from. Also, in shared mode, an instance that an operator acted on after it was read, by a Retry, a Cancel or the release of a held step; the time is that of its last reading |
| `taskCompleted` | in shared mode, somebody completed a task of the instance after it was read, and nothing else was done with it; the time is that of its last reading |
| `unanswered` | the engine did not answer |
| `unknown` | the engine does not know the instance |
| `unreadable` | the engine answered, and the answer does not follow its published schema or cannot be stored; or two recovery Workers in a row ended while they read the instance; or the platform cannot read what it stored of the instance |

Both storage modes tell a record that cannot be read in this way, one claim of a task and one stored time included, whatever the reason: one that is damaged, or a sound one at which the program makes a mistake. Only the server's log says which it is, once for each instance: damage by the diagnosis of the list, a mistake by one of its own that asks to repair nothing and names the class of the error. The same holds for the search, the unknown and the stopped instances, the incomplete histories and the past releases. Whoever asks for a single instance at which the program makes a mistake gets 500 `internalFailure`. The note holds no message, no value and no damaged place; those stay in the operator's records. The detail of one entry and the actions on it [need no list](#one-entry-without-the-list). The page says above the entries that the list is incomplete, and never calls it empty while something is missing. If the engine stops answering for everybody, the list stays [as it was](#how-old-a-list-is). It is unavailable as a whole only where nothing was ever read.

Instances whose reading is to come are no failure, so the pages tell them apart from the others in one line behind the entries: "Updating 2 Process instances. Some entries may have changed." On an empty page it is "Checking 2 Process instances for new tasks.", and on the Incidents page "for incidents, held steps, untaken steps and waiting steps". The cause does not tell a new instance from one that an operator acted on, so the line does not say that an instance was never read. Instances with a completed task count in it only where the page shows no entry. Beside entries the line would else come and go with everybody's work; there each entry of such an instance [says it of itself](#how-much-a-list-covers). The line names no instance and is not announced to assistive technology, because it can change with every reading.

**Lost records.** In shared mode the platform counts the instances it registers. Where registrations are gone from its database, by a failing disk or because somebody deleted rows, both lists go on with the others and carry `lostRecords`, the number that is gone. The two lists have registrations of their own, so the incident list carries `lostTaskRecords` as well, the number that is gone for the tasks, and the Incidents page tells both. Everyone who may read the list is told it. Whether such an instance has ended or still has a task, and which one it is, nobody can tell from what is left there, so the page says in one line above the entries that something may be missing, never calls the list concerned empty, and says to operators [what they can do](BACKUP-AND-RESTORE-GUIDE.md#if-records-of-instances-are-lost). The server's log names the loss once, and again when more is lost. The number does not go down by itself, also when an instance is recorded again: it gets a new number then, and nothing tells whose the missing ones were. An operator who has dealt with the loss [says so in the database](BACKUP-AND-RESTORE-GUIDE.md#if-records-of-instances-are-lost), which keeps for each list how many losses are settled. The notices then end, and what is lost later is told again. Whoever deletes records on purpose has to settle their number in the same transaction. The history of every other instance stays available; asked for an instance without a record, the platform answers 503 and not 404, since it may be a lost one. The [step metrics](kernel/semantics/PUBLICATION-AND-OBSERVATION-SEMANTICS-SPEC.md#platform-consumption) of every version stay available too and carry the number, those whose sums still hold such an instance also after the loss is settled. Local mode does not count its instances and cannot notice such a loss.

A local list asks the instances of [one look](#how-much-a-list-covers) at the same time and stops waiting when no answer has come for 5 seconds, so several silent instances cost one wait and a slow engine that goes on answering is not cut off. The value is a judgement and not a measurement: a recovery attempt of the shared mode waits 7.5 seconds, and here a person waits. The cause, its time and the last readings are kept in memory and begin anew after a restart. The rules of a shared list are in the [persistence proposal](BPM-PLATFORM-SHARED-PERSISTENCE-AND-PROJECTION-PROPOSAL.md#instances-that-could-not-be-read).

### How a page keeps up

Both pages read their list again by themselves for as long as the person sees them, always after the answer before, and at once when the person comes back from another browser tab. A page at another tab reads nothing. The inbox does it every 5 seconds. The Incidents page does it every 5 seconds while an instance is told as `notReadYet` or `taskCompleted` or the list holds [old readings](#how-old-a-list-is), and otherwise every 30 seconds, or sooner so that the next answer comes before the oldest reading passes the permitted age, without a sign of loading, and the [stopped instances](#an-instance-that-stopped-without-an-end) with it. Every 30 seconds it also reads its other parts again, except the instances that Temporal does not know, since a person chooses among those. Until 2026-12-31 an open Incidents page on which nothing waited was never read again, so a new incident showed only to whoever opened the page anew.

What a page shows stays when a reading fails. One of which nothing was heard for 45 seconds counts as failed and is ended, so a connection that died without a word does not stop the page; the server gives every answer within 30 seconds. This holds for everything the web application reads. What the page of a single Process instance and the metrics of a version show while the server has nothing newer, and how often they ask again, stands [below](#an-instance-and-step-metrics-while-nothing-newer-comes). A claim, a completion or another action is never ended so, because nobody could tell what became of it. One failure is not told, because it can be a server that is just started anew. That holds only for what is at most a minute old when the reading begins. What is older, because the person was away, is told with its time from the first moment of the reading, in a note that takes no room, and as not read again from the first failure. After two in a row a line above the entries says since when the list could not be read again, and it stays as it is until a reading succeeds. Whoever presses Refresh in the inbox is told after one. A list that never came is told by the reason the server gives. The other parts of the Incidents page say after two failures in a row that they are not known, and after one where they are older than a minute.

A refusal is an answer and no failed reading: 403 with the platform's own code `forbidden`, and for the operator history and the metrics also 404 with its code `notFound`. What was shown goes, the server's reason stands in its place, and the page asks again only when the person comes back to it. A 403 or 404 without such a code comes from something between the browser and the platform, as a proxy gives one while the server is started anew, and counts as a failed reading. The inbox needs no such rule, because the server leaves out the tasks that a person may not see.

The operator history of an instance, the metrics of a version, the choice of processes and versions above them and the lists of the Definitions page keep the same rule: they are read when the person comes to them, what was read before stays until the answer, and after a failure they are read again every 5 seconds. What is shown is always that of the instance or version that is asked for, never of the one before. A deployment that succeeded shows its version from its own answer, also when the lists do not come then. A Definitions page that is opened anew has nothing to keep and tells the reason.

The question whether to allow a held step one more attempt can be open while the list is read again. If the list then does not show that hold any more, the question closes, and a line says so and that no further attempt was asked for.

### How much a list covers

The work list and the incident list cover every registration that is not known to be closed, `indeterminate` ones included. No number of open instances takes a list away. Closed is final: a closed registration is never asked again.

| | Asks the engine | Shows |
|---|---|---|
| Shared mode | the recovery Workers, [each instance when something new is told of it](BPM-PLATFORM-SHARED-PERSISTENCE-AND-PROJECTION-PROPOSAL.md#readings-of-the-open-instances) | the last reading of every instance |
| Local mode | each look at the list, at most 100 instances at the same time: those never asked first, then those asked longest ago | the last reading of every instance; with up to 100 open instances that is the one of this look |

**Looks that share a reading.** In shared mode a server reads and checks what is stored once for all who look shortly after one another, before it decides who may see what of it, and never reads twice at the same time. A reading serves for ten times as long as it took, and for two seconds at most, so a small list is read almost at every look and readings of a list fill at most a tenth of the time until one takes 0.2 seconds. The server keeps one such reading of each of the two lists in its memory, beside the one that is just being read, and lets go of it then. At 10,000 open tasks that is about 14 MB, and about 7 MB for the incident list of as many instances (measured on 2026-12-29). Every look brings the claims, the ended instances and the finished entries up to date by itself, so what somebody just did shows with the next look, at every server. How old the list is, is told as of the moment of the look, not of the reading. Only what the recovery Workers stored in between can show up to two seconds later, and as much longer as the reading took. A reading that fails is told to those who waited for it, and the next look reads again.

**Finished entries.** A task leaves a shared list as soon as the platform has the engine's commit of its completion, and an incident as soon as it has the commit of its Retry or Cancel. It does so for everybody and at every server, however long the next reading of the instance takes. A reading of the instance that was under way at that moment is thrown away and the instance asked again, so it brings nothing back. No clocks are compared: a reading keeps the number of the newest audit event from before it asked, and a commit has a later one. What the engine refused stays, and so does an entry whose action has no answer yet. An instance read after the commit is believed, so where the engine was restored from an older backup the entry is there again and can be worked on again. A held step leaves the list with the commit of its release, and everything an instance had, its tasks too, with the commit of a Cancel, which ends the instance as a whole.

**Instances somebody acted on.** After such a commit the last reading of the instance is out of date: a Retry can bring a new incident or the next task, and a completed task the next one. So both lists tell the instance as [not read yet](#instances-a-list-could-not-read) from the commit on, beside what is left of the last reading, until they hold a reading that began afterwards. Nobody has to mark the instance. Each stored reading keeps the numbers of the newest audit events of both modules from before the engine was asked, and each look compares them with the committed actions. This covers what is recorded in the two action tables, `work_completions` and `operate_incident_actions`: the completion of a task, Retry, both Cancels and the release of a held step. An action of a new kind that is recorded there is covered as well, and has to be named only where what it ended shall vanish at once. One that is recorded elsewhere, as a Message or a start is, marks nothing until its table is added to the view of the committed actions. The mark ends with the next reading of the instance, which a recovery Worker begins at its next poll. If the answer cannot be used, the list tells the cause instead, and if the engine is silent or no recovery Worker runs, how old the list is. A Message that somebody publishes names no instance, so its receiver gets no mark. A local list of up to 100 open instances asks all of them at each look and needs none; with more, an instance keeps its last reading until its turn.

**Entries that may be over.** What is left of such an instance may have ended with the action. Of three parallel reviews the first answer can satisfy the completion condition, and the engine ends the two others. Only the engine knows it, so the platform takes nothing away on a guess: each task, incident and held step of the instance carries `mayBeOver: true` until the next reading. Its row names the entry and not the reason (decided 2026-12-31 after an external review): "This task may no longer be open. The platform checks that when you select Claim.", or "Edit task" where the task is claimed, "This incident may no longer be open." and "This step may no longer be held." A line of untaken steps stands for several instances and carries `mayBeOverInstances`, of how many of them it holds: "The steps in 2 of these Process instances may no longer be waiting." The field is there only in a list, and only where it holds. So nobody has to wait for the list. Opening, claiming, completing or operating such an entry asks the engine first, as always, unless the platform knows already that the instance is over; where the engine is silent, nothing is claimed and the answer says so. Where the entry is over, the answer is 404 or the engine's refusal, and nothing is changed. Notices of entries that cannot be shown have no such mark. A local list has none either.

`PLATFORM_MAX_WORK_PROCESSES` changes the 100 of the local work list. An instance that ended is dropped from a shared list as soon as its registration says so, and from a local list when it is asked again.

Each list shows at most 500 of each kind of its entries, that is of tasks, of incidents and of held steps, and counts the others in `omittedTasks`, `omittedIncidents` and `omittedHeldSteps`. The page says how many of how many it shows. `PLATFORM_MAX_WORK_TASKS` changes the number of tasks. An entry that is only counted appears when others before it are done. Until then [the search above the list](#finding-an-incident-or-a-held-step) finds it, and whoever has its link can open it and act on it. Notices are shown without a limit. An incident of a step with input values is one of the 500 and no notice, so beyond them it is counted like any other. Of the instances that could not be read [at most 100](#instances-a-list-could-not-read) are named.

Which entries are shown:

- **Tasks** stand in the order in which they are to be worked on: those that the reader has claimed, then by priority, then those of the instance that was registered first.
- **Incidents and held steps** are those of the instances registered first. Those shown stand in the order of their identities.

So an instance registered later never takes the place of an entry that waits with the same priority. The age is that of the instance and not of the entry, because the engine does not publish since when a task is open: a new task of an older instance goes before. Only as many can do that as there are older instances, so nothing waits for ever behind them. A task with a higher priority always goes before.

### Finding an incident or a held step

Decided 2026-12-31. The field "Find an incident or held step" works as [the one above the tasks](BPM-PLATFORM-HUMAN-WORK-SPEC.md#finding-a-task) does, on the server, among all entries before the cut to 500, and in the address of the page. Every word must occur in the step's name or element ID, the process ID, the ID of the started instance or the called one the step belongs to, or a [business key](BPM-PLATFORM-HUMAN-WORK-SPEC.md#business-keys) of one of these instances or of one between them, with the ID of the process that key belongs to.

- It finds incidents, held steps and the incidents that cannot be shown. The result counts the last apart: "Found: 1 incident. 1 more match stands under “Open incidents that cannot be shown here”." The other parts of the page, untaken steps included, stay as they are, and the field says that they are not searched.
- **The name of a step** stands above its ID in every row, searched or not (`stepName`). The engine publishes the ID alone, so the platform reads the name from the BPMN file that the step's process came with: the version that the instance runs, not the newest one, and for a step of a called process the file of the version that was called. A step without a name shows its ID alone, and so does one whose file is not known any more, as may be of a called process whose caller was deployed before the platform kept the calls. A row shows the first 255 characters and "…", and the search compares the whole name.
- **Business keys** stand in a row only in the answer to a search, and only those without which it would not match: "This process", "Process in between" and "Original process", as in the [task list](BPM-PLATFORM-HUMAN-WORK-SPEC.md#finding-a-task). An operator can see all of them under Process instances anyway.
- **The ID of a called process** of another file finds an incident, shown or not, whose row names it. The engine publishes no process with a step in a called process of the same file and with a held step, so there the ID finds nothing unless the instance has a business key. The step's name or ID finds it.
- **What could not be searched is said.** An answer waits at most two seconds in all for the names. That matters in the first look after a start, when no file has been read, and while the store of the files does not answer. The reading goes on meanwhile, so that a later look has the names. For ten seconds after a failure or a wait in vain no look waits for names, and none begins to read a file; each shows the names that were read before. Until the names are there, and where the keys cannot be read, the answer has `unsearchedStepNames` or `unsearchedBusinessKeys`, always `true`, and the page says so beside the matches, or "No matches found so far."
- **A name that no later search finds is told apart**, by `lostStepNames`, always `true`: the BPMN file of a step is gone, damaged or not known. The page then says that trying again does not help and names the way that is left, the step ID. The server looks for such a file again after ten minutes, in case somebody put it back. Its log names each damaged file once.
- An incident is published without a message or any text of its failure, so there is none to search.
- A release of a held step that was refused, or whose outcome is unknown, looks at the whole list afterwards. That the hold is not among the matches would not prove that it is over.

### One entry without the list

Whoever opens one task or one incident, claims, releases or completes the task, repeats or cancels the incident or releases a held step, names that entry with its whole identity. Product 2 looks it up by that identity alone, so none of this waits for a list: it works the same however many instances are open, with a list older than permitted, and while other instances cannot be read. A page opened by a link reads its one entry in the same way, and so does the page of a task that was just claimed.

- **Shared mode, stored.** The entry is found by its own key among the last readings, whatever their age. For a task that row only says which instance to ask: the engine is asked for the task before anything is shown or done, and its answer stands where the two differ. An action on an incident or a held step goes out from the stored entry, because the command names exactly that incident or hold and the engine judges it. An incident is shown from the stored entry within the permitted age, unless somebody acted on its instance since; otherwise the engine is asked for its instance.
- **Not stored, and the platform has no record of the instance.** In shared mode the engine is asked once whether it has that instance, or for a called one its outermost caller.
- **Not stored, but the instance is registered.** The engine is asked once for that one instance. Local mode, which stores no entries, always does this.
- **An instance of a Call Activity.** It has no registration, and a task, an incident or a held step may belong to it. In shared mode the stored entry tells which instance hosts it. Where none is stored, the identity of the called instance names those that called it, and the engine is asked for the one of them that is registered. Local mode looks through the readings of its list, asks the instances that it has not read yet, 100 at a time, until the entry is found or all are read, and then asks the instance that has the entry once more.

**Gone is said only where it is certain.** In shared mode only the engine says it: the instance is over, the engine answered without the entry, or it has no instance of that identity. The last one counts under the conditions of [an instance that Temporal does not know](#instances-temporal-does-not-know): Temporal shows the engine that the store belongs to, has done so for an hour, and shows no older state of it. Otherwise a wrong address or an emptied server would make every entry gone. That a list lacks the entry proves nothing, since the list may be behind the engine. In local mode, whose list the engine itself answers, it is said of an instance nobody has registered also where that list holds a reading of every open instance without the entry, none of them older than permitted, and no [instance without a record](#instances-without-a-record) existed before it was read. Then a detail or a task action answers 404 and an incident action 409. In every other case, also when the engine is silent, the answer is 503 and says that it is not known at the moment and to try again.

**An instance that runs without a record** is [taken up](#instances-without-a-record) by the recovery Workers. Until then the answer in shared mode is 503 and says that the platform has not taken it up yet. Whoever names the identity of a running instance so learns that it runs, whether they may see its tasks or not.

Anybody with access can type addresses, so these questions are bounded in each server: one answer serves all who ask for the same instance for 2 seconds, and no more than 10 questions run and 100 answers are kept at a time. Beyond that the answer is 503 at once.

Where nobody can tell, the entry is not certainly gone. In shared mode that is an identity without a record while the engine is silent or the conditions above do not hold, as in the first hour of an installation. In local mode it is an entry of an instance of a Call Activity while one open instance cannot be read. The answer is 503 then too. It says that the entry was not found and may be done, and that the platform could not ask every instance that may have it. Where Temporal knows no such instance and only the hour is missing, it says so instead: that the address is to be checked, and that the platform can say for certain once it has found its engine for an hour. In local mode the pages link such an entry from the list alone, so whoever follows a link had it from a reading that is no newer than the one it is missing from, and is not told too early that it is gone. A program that knows the identity from elsewhere can be, until the next reading.

### How old a list is

A list may hold readings that are older than the permitted age, because the engine is silent, Temporal does not give its list or [gives a late one](BPM-PLATFORM-SHARED-PERSISTENCE-AND-PROJECTION-PROPOSAL.md#readings-of-the-open-instances), or more instances change than the recovery Workers can read. It is shown all the same and says so, since an old list with its age is worth more to a person than none. The snapshot then carries `aged`, and it does so exactly when a reading it shows is older than permitted.

| Field of `aged` | Content |
|---|---|
| `processInstances` | how many of the open instances were read longer ago than permitted |
| `ofProcessInstances` | how many open instances the list covers, those it lacks included |
| `oldestEpochMs` | the time of the oldest reading |
| `nothingReadSinceEpochMs` | the time of the last reading of any instance, where that is longer ago than permitted too, and otherwise `null` |

The permitted age is `PLATFORM_PROJECTION_MAX_AGE_MS` in shared mode and 30 seconds in local mode. The pages say it in one line above the entries. Only the sentence that nothing at all has been read is announced to assistive technology, because the other changes with every reading.

In shared mode a list follows the changes that the engine reports, and an instance counts as read as long as none is reported of it. So the times above rest on that report, which could lack a change without a sign of it. The snapshot therefore carries `everyInstanceAskedSinceEpochMs` too, at any age: the last time by which each open instance that was read had been asked itself. An instance that could not be read is told by `unread` instead. The field is absent where none was read, and in local mode, where every reading is such a question. It is no warning: with many instances and nothing to do, [the turn through all of them](BPM-PLATFORM-SHARED-PERSISTENCE-AND-PROJECTION-PROPOSAL.md#readings-of-the-open-instances) takes minutes by design. The pages say it in a quiet line below the entries, which is not announced.

An old reading decides nothing. Every action and every opened entry goes [by its own key](#one-entry-without-the-list), and nobody is told that an entry is gone because an old list lacks it.

#### What becomes old on an open page

`aged` tells how old a list was when the server gave it. Where no newer answer comes, the list grows older on the page, and the page says so itself as soon as its oldest reading passes the permitted age: since when what it shows may have changed, without the number of instances, which only the server can count. The time and the permitted age come [with the answer](BPM-PLATFORM-SHARED-PERSISTENCE-AND-PROJECTION-PROPOSAL.md#projection-backed-read-contract), and the page counts on from the server's own time, so a computer whose time is wrong all along changes nothing. It looks once a second and takes the clock that shows more time since the answer, because one of the two may stand still while the computer sleeps. Where somebody sets the time of the computer forward meanwhile, the page therefore says too early that a list is old, until the next answer. The line stands only where no other line tells that the list is old.

The page of a Process instance that still runs and the metrics of a version are not read again by themselves while they are open, except where the answer [came old](#an-instance-and-step-metrics-while-nothing-newer-comes) or none came. They say from the same moment as of when they are shown and how long ago that was, with a button that reads them again. Nothing is said of an instance that is over. In local mode an answer carries no such time, because the server reads the engine for it, and the pages say nothing of the kind; while the engine is silent they show an instance that still runs only where the page was open already, as it was read last and since when it could not be read again.

#### An instance and step metrics while nothing newer comes

While the engine is silent, or the platform is behind with its reading, the page of an instance and the metrics of a version show the last known state (owner, 2027-01-01). The line with the age stands at the top, above all tabs: as of when, and for example `6 minutes ago`, which goes on counting. The Overview then calls the state the last known one and not the present one.

- **Why nothing newer comes** is not claimed for one instance: the server cannot tell a silent engine from a reading that is late for this instance alone, so the page names both, and that the engine may no longer know the instance. The metrics say that nothing was read from the engine since a time exactly where that is so (`nothingReadSinceEpochMs`).
- **The pages read again by themselves** while the server has nothing newer: that of an instance every 5 seconds, and every 30 seconds once its state is older than 10 minutes, and the metrics every 30 seconds. The line goes with the first fresh answer.
- **A reading without an answer takes nothing away**, as while the server is started anew or has no whole state at the moment. What is shown stays with its age, the line says "The platform has given no newer answer since" and the time of the last one, with the platform's own reason where it gives one, such as "This Process instance has ended, and the platform has not read the end of each of its steps yet.", and the page tries again after 2, 4 and then every 8 seconds, the metrics after 5. After an internal failure of the server, which its log tells each time, the page of an instance waits 30 seconds. Only an answer about the instance takes its place, as that it was not found.
- **Assistive technology** is told once a page that nothing newer can be read, also where the line comes and goes, and never the age, which changes every minute.
- **An instance that was never read whole**, or that nobody has read since an update, or of which a reading broke off half stored, has no state that can be shown with its age, and its page says so. The metrics are shown without it: "Every number below is incomplete: it leaves out 1 Process instance, whose steps the platform cannot count at the moment. This usually passes by itself while the engine answers. If one stays left out, the Incidents page or the platform's log names it." Where others are left out for good, as stopped ones, the sentence says so of "the last" alone. So they are without an instance whose stored steps are not counted yet or are damaged: the log of the recovery Workers names a damaged one as `recoveryFailure` with the reason `storedCorruption`. Where that is so of every instance of the version they are refused.
- **An instance that is over and whose end was never read**, as one that Temporal deleted before, is shown as it was read last. Its time may lie up to ten minutes before that reading. Where no time is known, its page says so instead and the metrics leave it out.
- **An old state decides nothing.** `Cancel Process` stays offered, and the server and the engine decide it by the state the instance then has. Where it was over already, the answer says so.
- **The export is refused** above the permitted age and says why, because a file is kept without its age.

### Incidents Product 2 cannot present

The engine admits incidents this contract cannot carry: of an asynchronous job, of a Timer, and of a Multi-Instance Activity as a whole. One such incident does not keep the others from the list (owner, 2026-12-27). The snapshot carries `unsupportedIncidents` exactly when there is one, and each entry holds only the hosting instance, the Process instance and element of the step, and one fixed reason: `job`, `timer` or `occurrenceRole`, with `calledProcess` where [an incident would have it](#incidents-in-called-processes). The notice of a failed Script carries `scriptFailure` as an incident does, and the page then shows [why the Script stopped](#why-a-script-stopped) in place of the reason. A notice holds no value of the incident and offers no action. The page lists the entries below the incidents, each with its reason in words, and never calls the list empty while there is one. Two equal entries are two open incidents of one step.

The gateway's [entry-facts.ts](../platform/foundation/engine-gateway/src/entry-facts.ts) alone decides what is presented, for incidents and for User Tasks. A test holds it to the engine's published schema, so a new kind of incident fails the test until it has a reason. A list shows all notices. In shared mode they count toward the number of entries that is stored for one instance, for the reader as for the writer. A notice is told only of an entry that follows the engine's published schema: the engine API reads each task and incident whole, and every other wait by its identity and form, before anything is decided about it ([open-waits.ts](../packages/engine-api/src/open-waits.ts)). A state that does not follow the schema is `unreadable`, for the work list as for the incident list, and never a notice, an empty list or a closed instance. The list goes on without that instance and [says so](#instances-a-list-could-not-read); the operator log of the server names the instance and the damaged place once, when the instance begins to be missing. An engine that does not answer is `unavailable` instead.

### Incidents in called processes

A step that failed in an instance which the hosting instance called has its Retry and its Cancel like any other. Its identity names the called instance as the engine published it, the action goes to the hosting instance, and the stored action, its audit and its later repeats hold both. The platform takes only an action that the hosting instance publishes at that moment, whole and unchanged, so an instance that does not belong to it is refused with 409 and leaves nothing behind.

Retry repeats that step alone. Cancel ends the hosting instance with every instance it called, since [one called instance cannot be ended alone](#cancelling-an-instance). The page says both beside the buttons.

`calledProcess` names the process and the engine's number of its version where another file brought it, with the checksum of that file; for a process of the caller's own file the called instance alone is told, because the engine names no process there. The lists say "in called instance … of process Payment, version 2" below the step.

The Diagram tab shows the step in the diagram of the file that its process came with, and names that process and version. For a process of the caller's own file this is the hosting instance's diagram. For one of another file it is the diagram of exactly the version that was called, found by the file's checksum and never by the newest number, and where Definitions lists that file under another process or number, the page says which. The hosting instance's diagram is never used in its place, since it can have another step with the same ID. Where the platform does not have the file, or which one it is could not be read, the page says so and shows no diagram.

The Diagram tab of a Process instance follows the same rule for open waits. Those in a called process of the same file are marked on the instance's own diagram. For each called version of another file that has an open wait, a button shows the diagram of that file with the waits of all its instances here, one diagram at a time.

`GET /api/v1/definitions/{processId}/versions/{version}/calls/{calledProcessId}/{calledVersion}/{sourceSha256}` answers with the stored version whose file brought that process into the program of the version named first, or with `definition: null` where the platform does not have it. As with the diagram and the source of any version, whoever may read definitions may read it. The incident and the instance stay with the operations group, so the diagram tells nobody more than the page of the called version does.

A stored action holds the incident without `calledProcess`, in the form of every earlier release.

### Many incidents after an outage

Known limit, 2026-12-31. When a mail server was away and 200 steps failed, a person opens each of the 200 incidents and chooses Retry there. The list has no Retry of its own and none for all matches of [a search](#finding-an-incident-or-a-held-step), and nothing repeats them by itself when the other system is back. The search gathers them, by the name or ID of the step or by the called process, and at most 500 are shown at a time; the others move up as the first ones are done.

**A Retry of each one without a look can do work twice.** An incident tells that the calls failed, not that the service did nothing: it may have done its work in a call whose answer was lost, and a Retry calls it [under another key](../packages/effect-handlers/README.md#writing-a-handler). Three kinds may be retried together: steps whose service recognises a repeat by a reference of the process and still remembers it, steps that only read, and steps of which the handler's log shows for every call that no connection to the service came about. Every other one is looked up in the service first, and where the work was done it gets no Retry. Nothing in the incident tells the kinds apart, so the handler's log and the service decide. [The operators' procedure](OPERATIONS-SPEC.md#many-incidents-after-an-outage) has the order.

A program can do it with the routes that the page uses, for the steps that this rule lets through, which it has to be given: it reads `GET /api/v1/incidents`, with `find` if it wants only some, and sends the `retryIncident` interaction of each incident to `PUT /api/v1/incident-actions/{actionId}` under an ID of its own, which it stores before it sends. It sends no more at a time than the service can bear. The answers mean [what they mean for a person](#action-contract), so it asks again under the same ID, and never under a new one, while an answer is `indeterminate`.

### Input values of a step

A Service Task can be given input values, and a Script is given every variable in sight. An incident of such a step has its Retry and its Cancel like any other. A Retry names the incident alone, and the engine calls the step again with the values that it was first given, which the platform neither needs nor asks for.

`withheldInputs` says how many there are, and the page says beside the actions: "This step was given 3 input values. They are not shown here. Retry sends the same values again." Of a Script the last sentence is part of [what the page says about it](#why-a-script-stopped). Neither a value nor a name of one is in an answer, the stored list, an action, its audit or a log, since either can hold data of the instance that whoever repairs it may not see. The number counts what the step was given in the Process, not what the engine handed the Script of it.

A stored action holds the incident without that number, without `script` and with `arguments: []`, whether the step had input values or not. This is the form of every earlier release, so a repeat of an action from before the number was told is recognized, and a recovery Worker of either release can finish it.

### Why a Script stopped

An incident, a notice and a held step of a Script each say in one or two sentences what happened and what to change. The engine tells it in fixed words only, so the pages never show a text of the Script, of its error or of a value; the sentence for a thrown error says that the text is not shown and why.

A Script that failed before the engine kept reasons has none. Its incident still says `script: true`, so the page speaks of no handler, and it reads: "The script failed, and the reason is not known, because the engine did not keep it at that time. If the script fails again after a Retry, the reason stands here."

A Script is given the values that its step began with. So no sentence asks to correct a variable and try again: that does not help. The pages name what does: cancel the Process instance, correct the model and deploy it, then every process of another file that calls it, and start again. A caller keeps the version that it called until it is deployed again itself, and the script can stand in the file of a called process. Only two causes say when another attempt can end differently: the time limit, if the computer was overloaded, and a process that was lost three times, if the computer has more free memory by then. A Retry or one more attempt runs the same Script again and calls no handler, so the warning about a write that happens twice and about the handler's idempotency key is shown for a step alone whose handler had answered or failed. Where nothing had arrived, a Timer or an asynchronous step had come due and no handler was called, so the page says that one more attempt calls none again.

The incident of a Script offers Retry and Cancel, with variables in sight or without. Only one that belongs to a Multi-Instance Activity as a whole fails as [a notice](#incidents-product-2-cannot-present) without either; its way out is to cancel the whole instance under Process instances.

### Held steps

A held step waits because the engine could not use what its last attempt brought, for example an answer that is too large, while every other path of its instance goes on ([rule](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#held-steps)). It is not an incident: the Process knows nothing of it, and it has no Retry, no generation and no CIB job behind it. CIB Seven has no counterpart to a held step. It shares the page, the action route and the audit of the incidents because the same operations group looks after both.

```ts
type PublicHeldStepId = DeepReadonly<{
  /** The life of the instance in which the engine numbered the hold. */
  life: string;
  /** No other hold of that life has it; a step that is held again gets another one. */
  number: number;
  occurrence: PublicEffectOccurrenceId & { role?: "errorExit" | "job" | "multiInstanceBody" };
}>;

type PublicHeldStep = DeepReadonly<{
  hostingInstance: PublicProcessInstanceIdentity;
  heldStep: {
    id: PublicHeldStepId;
    heldAt: string;
    reason:
      | "answerRefused" | "answerTooLarge" | "answerUnreadable" | "keyUnusable" | "limitReached"
      | "scriptEnded" | "scriptHostObject" | "scriptLanguage" | "scriptLost" | "scriptMemory" | "scriptName"
      | "scriptResult" | "scriptThrew" | "scriptTime" | "scriptValue" | "scriptVarUnnamed" | "stepFailed" | "tooMuchForScript" | "unknown";
    received: "answer" | "failure" | "none" | "unknown";
    /** Present exactly when the step is a Script. */
    script?: true;
  };
}>;

type PublicReleaseHeldStepInteraction = DeepReadonly<{
  kind: "releaseHeldStep";
  heldStepId: PublicHeldStepId;
}>;
```

The snapshot carries `heldSteps` exactly when a step is held, ordered by hosting Process-instance ID and number. Each entry tells the Process, the step, since when, the reason and what had arrived; it never holds a value or a text of the step's handler. `tooMuchForScript` is the reason of a step that leads to a Script to which the engine would have to hand more than 64 KiB. The page says what in a Script counts as naming every variable. It does not name the Script, which whoever knows the model looks for: behind the step, in a Process that it calls, or behind an Event that it sets off. `keyUnusable` is the reason of a step after which the instance would wait for a Message [without the value it is found by](BPM-PLATFORM-MESSAGE-INGRESS-SPEC.md#a-wait-needs-its-key). Held steps count toward the ceilings of the incidents, in all and per instance. Whoever may not read the incidents may not read or release a held step either, and receives the same 403.

The one operation is to allow the step one more attempt. For a [Script](#why-a-script-stopped) it runs the Script again. For any other step it calls the handler again, so a write outside the Process can happen again; the button's text, the note beside it and the confirmation say so, in the words used for a [repeated repair](#repeated-repairs). The call has the same idempotency key, so the note also says that a handler which keeps its answers under that key brings the same unusable answer until the kept one is repaired too, and the confirmation repeats it. If the engine cannot use that attempt either, the step is held again under a new number.

The release is an action like Retry and Cancel: it is stored with its audit event before it is sent, and an answer says only what it proves. That the hold is over proves that no such hold stands now, not that nothing was allowed: another release may have used it, or this one where the engine no longer remembers it.

| Answer of the engine | Stored |
|---|---|
| the attempt is allowed | `committed` |
| the hold is over | `rejected` with `heldStepOver` |
| the engine refused the request and took nothing | `rejected` with `semantic` and `rejected` |
| the instance has ended | `rejected` with `processClosed` and its status |
| the instance has [stopped without a BPMN end](#an-instance-that-stopped-without-an-end) | `rejected` with `processStopped` |
| no answer, no room, an unknown instance, or an answer that is not understood | `indeterminate`; the action is sent again under its own ID |

After an earlier submission without a certain end, each of the four refusals becomes `outcomeUnknown`: the earlier one may have used the permission. The page then reads the list again. A list that still shows the same hold, with the same life and number, may be older than the action, so the page says that, and that the operator can allow one more attempt under a new action ID if the hold stays there; if the list does not show it, the page says that the attempt was allowed or the step went on or ended. After `heldStepOver` a list that still shows the hold is older than that answer, and the page says so. An ended action is never sent again.

A new release is checked against the held steps Product 2 reads at that moment: 409 when a complete reading does not show the hold, 503 when the reading is incomplete.

Migration 0028 brings a shared database there and keeps its records. The Operate store (epoch 7) and the incident-audit store (epoch 5) of a local data directory widen the tables of the epoch before at their first opening and keep every action and event.

### An instance that stopped without an end

The engine halts an instance it cannot go on with, and somebody can end one outside the engine. Such an instance keeps its last status, `running`, and the engine answers every action on it as closed with that status. The answer is final: a halt is never taken back and goes along when a chain continues as new, and a chain counts as closed only when its last Run closed without a successor. Only a Temporal Reset could revive such a chain, which the host [does not support](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md). So Retry, both Cancels and the release end as `rejected` with `processStopped`, or as `outcomeUnknown` after an earlier submission without a certain end. A closed instance whose status could not be read leaves the action `indeterminate`, since a later submission may be told it.

Such an instance leaves every list: it has no open task and no incident. `GET /api/v1/stopped-instances` tells the operations group how many there are and names them, and the section on the Incidents page shows nothing while there is none, except in local mode, which cannot know of all.

```ts
type PublicStoppedInstances = DeepReadonly<{
  /** Every instance the platform read as stopped, since it began. */
  count: number;
  /** The one that was noticed last first; at most 50. */
  named: {
    instance: PublicProcessInstanceIdentity;
    stopped: "stoppedByEngine" | "endedOutsideEngine" | "stoppedUnknown";
    /** Only for `stoppedByEngine`, and `null` where the engine gave none or the stop was stored before reasons were. */
    stopReason: "waitingInstancesFull" | "waitedAddressesFull" | "recordPartFull" | "earlierEntry" | "identityTooLong" | null;
    /** When the platform read for the first time that it stopped. */
    noticedAt: string;
  }[];
  /** How many of this answer cannot be named because their record cannot be read; absent without any. The log names each once. */
  unnamed?: number;
  /** Asks for the ones before the last one named, as `?cursor=`; `null` where there are none. */
  nextCursor: string | null;
  /** Whether recovery Workers read each instance, so that no stop waits for somebody to look. */
  everyInstance: boolean;
}>;
```

Today the engine halts an instance for one cause alone: the instance came to wait for a Message or a Signal, and the engine could not take note of what it waits for, so nothing could ever reach it. The five reasons say why; each code with which the engine refuses to note a wait has its reason, or the program does not compile. The page says each in words, on the instance's own page too, and that nothing resumes such an instance: an operator sees how far it came and starts the work again, after making room where the page [warns](#steps-the-engine-fails-to-carry-out) that too many instances wait.

Whoever had a task of such an instance is not told, so the page asks the operator to tell them. The task leaves their list without a word there. Its own address answers 404 with one text for every reason, so that a hidden task does not read differently: it may be completed or in other hands, or its instance may have gone on, ended or been stopped, and an operator can say which. A completion that comes too late says that the instance ended, was cancelled or was stopped and that nothing was taken.

Every stopped instance can be named, page by page, however long ago it began, because an instance often stops at a wait it comes to late. `noticedAt` is when the platform first read of the stop, which tells a new one from the old ones: recovery Workers read each instance about twice a minute, so it is little later than the stop itself, but later after an outage of the platform. A stop that a store held before it kept the time has the time of the last whole reading, or else of the upgrade; in a local data directory it has that of the upgrade. An instance that can be read again later leaves the list, and so does one that an operator [releases](#releasing-them). Nothing can be marked as dealt with, so the list only grows otherwise.

An index holds the stopped instances alone. The count reads its entries, and a page reads at most 51 of them with the registration and the header of each, whatever the number of the other instances. Local mode has no recovery Workers and learns of a stop when somebody opens the instance or the metrics of its version; `everyInstance` is `false` then, and the page says it also while it knows of none. The section does not hide the sentence that there are no incidents, since it stays for ever. With each [repeated reading](#how-a-page-keeps-up) of its incidents the page reads the stopped instances too, all the pages that are shown, so an incident that goes with its stopped instance is not gone without a word, and a stop that the platform stores a little later appears by itself. Where such a repeated reading fails twice in a row, the page says that the stopped instances are not known; the pages that a person asked for with “Load more” stay instead, and the page says that they are as old as the last reading that went through.

### Steps no Worker has taken

A step whose handler no Worker serves waits without an error: nothing refuses it, and its instance shows it like a step in a Worker's hands. The snapshot therefore tells the steps that have waited for five minutes or longer ([rule](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#untaken-steps)). They are no incidents and no failures, there is no operation on them, and they go on by themselves once a Worker takes them. For Scripts the page names other causes, since a missing Worker of the engine cannot be one: the instance was read, which only such a Worker answers. All of them are busy, or one has only just started. A Script that is taken but gets no process is told apart, with the Worker's log as the place to look.

The same table tells the steps whose service is called again and again without an answer in time, since for a person they are the same: nothing has failed, and the step waits. They are told after five calls, or after an hour where calls take long ([rule](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#untaken-steps)), with "At least since" before the time, because only its latest possible beginning is known. The repair is the service or its handler. Where the process must not wait for it, there is [**Cancel Process**](#cancelling-an-instance) for the instance and an interrupting boundary Timer for the model ([what a person can do](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#a-service-that-never-answers)). CIB Seven's counterpart and the reasons for this form are in the [UI preflight](BPM-PLATFORM-UI-DESIGN-SPEC.md#untaken-steps-preflight).

It also tells the steps whose Workers are lost at each call, after five calls, so after about five and a half minutes ([rule](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#untaken-steps)). The program that serves the handler ended, hangs or lost its connection to Temporal, so the repair is to look at it and restart it. A single call can be the cause, as where a handler never comes to the end of a loop for one input: then the restarted program hangs again, and so does a second one that gets the call. Every other call under way in that program is lost with it, so steps of other handlers and instances can have the same line, and neither the line nor the instance it opens is known to be the cause. Which call it was only the program's own log can tell, where the handler [writes a line when a call begins](../packages/effect-handlers/README.md#writing-a-handler). A corrected handler ends that for all. [**Cancel Process**](#cancelling-an-instance) cannot be undone, so the page advises it only for an instance that is known to be the cause.

```ts
type PublicUntakenSteps = DeepReadonly<{
  /** At most 100, the longest wait first. */
  handlers: PublicUntakenHandler[];
  moreHandlers: number;
  unknownInstances: number;
}>;

type PublicUntakenHandler = DeepReadonly<{
  /** `null` for Scripts, which every Worker of the engine evaluates. */
  handler: { protocol: string; operation: string } | null;
  /** `notBegun` only for Scripts: Workers take them again and again but get no process to evaluate them in. `unanswered` and `workerLost` never for Scripts. */
  reason: "notTaken" | "nextAttemptNotTaken" | "notBegun" | "unanswered" | "workerLost";
  steps: number;
  instances: number;
  /** For `notBegun`, `unanswered` and `workerLost` a time at which the step surely waited already. */
  since: string;
  /** The first three; `among` says that only some of the open steps it is told with wait. */
  places: [PublicUntakenPlace, ...PublicUntakenPlace[]];
  morePlaces: number;
  /** The instance whose step waits longest. */
  example: PublicProcessInstanceIdentity;
}>;

type PublicUntakenPlace = DeepReadonly<{ processId: string; version: number; calledProcessId: string | null; elementId: string; among: boolean }>;
```

One missing Worker can stop thousands of steps, so there is one line for each handler and reason and not one for each step. The number of lines is bounded, and they do not count toward the [500 entries that a list shows](#how-much-a-list-covers), so that untaken steps never crowd incidents out. Every number of steps and instances is told as "at least", since a step the engine has not handed out yet is not seen.

A place names the Process and version of the hosting instance. For a step of a Process that instance called, `calledProcessId` names that Process, since the step stands in its model and not in the hosting one.

What is not known never passes for none. `unknownInstances` counts the instances that were read while the engine could not tell of every step: Temporal gave no usable answer, somebody paused the Activity of a step there, the stored reading is older than this feature, or what was told or stored of these steps [cannot be read](#steps-that-are-due-and-wait). The snapshot carries `untakenSteps` exactly when it has a line or such an instance, and the page says for how many instances it is not known. An instance that could not be read at all stands in `unread` instead.

A local list asks when it is read. A shared list tells what the instance's last observation found, five minutes counted at that moment, and `untaken_steps_json` of the stored reading keeps it.

### Steps that are due and wait

A step that is due does not always run at once. Each waiting step has a cause, and where several hold for one step the engine names the first in this order:

| `cause` | Why the step waits |
|---|---|
| `calls` | The engine has done nearly as much for the instance as it may without a fresh start, and cannot make that start while a step of the instance has not finished. What becomes due then waits until every unfinished step has finished: service steps and Scripts first, and after some more work of the instance also Timers and automatic steps. A Timer that ends the wait for an unfinished step comes on its date. |
| `earlierDates` | A Timer waits behind another that is due before it. `follows` names the open Timer step due first among those it waits behind. |
| `earlierSignals` | The Signals that the instance sent earlier are delivered first. |

A step is listed once it is a minute late, whatever it waits for. The date of a Timer or a job is the one that the instance's state gives it; a service step or a Script is due since the engine first left it waiting, and the repeat of a failed one at the date of that repeat. The engine tells it from the moment it waits; `engine-api` leaves out the less late ones, and counts none beyond the listed where it left one out.

That is no failure and there is no operation on it. The steps go on by themselves, except where dates never end, as in a loop that repeats a date already passed, which only Cancel Process ends. A wait for earlier dates or Signals can last long, as while the engine takes no Messages and new starts. Cancel Process is committed but not confirmed while the engine does not answer the instance's Signals, so the page does not offer it for `earlierSignals`.

The list tells instances and not steps, one entry for each, that of the step due first:

```ts
type PublicWaitingSteps = DeepReadonly<{
  instances: (LaterActionMark & {
    hostingInstance: PublicProcessInstanceIdentity;
    /** The waiting step that was due first; one of a called Process is in the called instance. */
    occurrence: PublicHeldStepId["occurrence"];
    stepName?: string;
    dueAt: string;
    /** How many other steps of the instance wait, for whichever cause. */
    moreSteps: number;
  } & (
    | {
      cause: "calls";
      /** At most three of the unfinished steps, each once. */
      awaitedSteps: { occurrence: PublicHeldStepId["occurrence"]; stepName?: string }[];
      /** How many runs have not finished beyond one of each step named. */
      moreAwaitedCalls: number;
    }
    /** The step that it follows, by its ID where the file of the instance has no name for it. */
    | { cause: "earlierDates"; follows: { occurrence: PublicHeldStepId["occurrence"]; stepName?: string } }
    | { cause: "earlierSignals" }
  ))[];
  moreInstances: number;
  /** The instances of which this cannot be told. */
  notKnown: PublicProcessInstanceIdentity[];
  moreNotKnown: number;
}>;
```

The engine's answer and the stored reading hold more than the list shows: `steps`, at most 64 waiting steps with `occurrence`, `dueAt`, `cause` and for `earlierDates` `follows`, the one due first first; `moreSteps` for those beyond; and `awaitedCalls` with `moreAwaitedCalls`, at least one call where a listed step waits for calls. The page of a Process instance reads them for its one instance, at `GET /api/v1/process-instances/{processInstanceId}/waiting-steps`, with the permission of its diagram: `{readAt, waitingSteps}`, where `readAt` is when the engine was asked (`null`: not read yet), and `waitingSteps` is that reading, `"notKnown"` or `null`. Shared mode answers the stored reading; local mode asks the engine about that instance. The page shows beside each open wait of a Timer or a job when it is due, which its committed state says, and on a waiting one why it waits, from the minute after it is due as the list does. The reading has a time of its own, which the page names, and the age rule of the committed state is not its rule. So that the two never contradict each other, the page says only what the shown state still bears out: a cause goes where the step is no longer open, has another date in the state than in the reading, as one that was tried again, follows a step that is no longer open, or awaits no step that is still open; of an instance that goes on no more nothing is said to wait; and the waiting steps that are marked on no open wait, such as automatic steps and those that the state does not have yet or no more, are counted. Where the reading names no step and a date shown is more than a minute past, the page says when the engine was last asked. Its dates are told in UTC and in the reader's zone. A service step that waits for its retry shows no date, since the committed state publishes none, and a date after the year 9999, such as one for never, is not shown.

`waitingSteps` is present exactly when it names an instance. `instances` stands in the order of `dueAt` and `notKnown` in that of the instance IDs; each holds at most 64, and the count beside it the others. The entries do not count toward the 500, a search does not narrow them, and the page is not called empty while there is one. The page says of each instance why its first step waits; the words for `calls` hold for every kind of step, a Script and a step that no Worker has taken too. An instance that could not be read at all stands in `unread` instead.

The untaken and the waiting steps only tell of waiting, so each is read by itself. Where the engine's answer or the stored value of one of them cannot be read, the instance keeps its incidents, held steps and tasks and everything that can be done with them: its untaken steps count in `unknownInstances`, or it stands in `notKnown`, and the log of the server or of the recovery Worker says why.

### Steps the engine fails to carry out

An instance whose Workflow Task fails again and again stands still and answers nobody, so no reading of the instance can say why, and one whose start failed so was never confirmed and is in no list. Temporal knows it: from five failures in a row on it [marks the instance](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#steps-the-engine-fails-to-carry-out). `GET /api/v1/failing-instances` tells the operations group what carries the mark. It is a request of its own, not a member of the snapshot: the engine is asked, nothing is stored, and neither reading fails with the other. In shared mode a server asks the engine once for all who ask within ten seconds, so that many open pages do not use up [what Temporal takes](BPM-PLATFORM-SHARED-PERSISTENCE-AND-PROJECTION-PROPOSAL.md#readings-of-the-open-instances). After a repair the page can therefore show for up to ten seconds what was before it, also when it is loaded again.

```ts
type PublicFailingInstances = DeepReadonly<{
  /** The longest waiting first, those without a time last; at most 50. */
  instances: {
    instance: PublicProcessInstanceIdentity;
    /** Whether its start was not confirmed yet, so no list of instances shows it. */
    start: boolean;
    reason: "failed" | "notFinished" | "otherRelease";
    since: string | null;
  }[];
  /** The ones of which the platform knows no instance, as an unconfirmed Message start. */
  unnamed: number;
  /** Whether there are others beyond these. */
  more: boolean;
  /** What stands of the engine itself, which all instances share: one entry for each kind and reason. */
  engine: {
    parts: {
      part: "ingress" | "registryShard" | "keyShard" | "deployment" | "timerStart";
      reason: "failed" | "notFinished" | "otherRelease";
      count: number;
      since: string | null;
    }[];
    more: boolean;
    /** What the engine says by itself of why it goes on with none of them; without its answer `known` is false. */
    ingress: {
      known: boolean;
      stands: (
        | { cause: "gone" | "shardLost" | "actionFailed" | "stepWaits" | "deploymentWaits"; since: string | null }
        /** The instance is `null` where the platform has no record of it; `others` counts those more that the engine knows by now; `message` is the Message that waits for it, null where a Signal, a Timer or a Condition is the cause; `asked` is what the engine wants of it. */
        | { cause: "instanceSilent"; since: string; asked: "look" | "delivery" | "start"; instance: PublicProcessInstanceIdentity | null; others: number;
            message: { process: { processId: string; version: number } | null; messageId: string | null } | null }
      )[];
      /** How many instances wait for a Message or a Signal and at how many addresses, and how many the engine takes; null where it did not tell. */
      waiting: { instances: { held: number; limit: number }; addresses: { held: number; limit: number } } | null;
      /** The newest Signals that instances threw and that left somebody out who waited, the last one first; at most 8. */
      cutSignals: { at: string; instance: PublicProcessInstanceIdentity | null; reached: number }[];
      /** The newest causes for which a receiver of an instance's Signal failed, the last one first; at most 8. */
      failedSignals: {
        /** `null` with the receivers `mayStart` and `mayWait` alone. */
        elementId: string | null;
        /** The version whose instance waited or whose Process was not started; `null` where nobody can tell it. */
        process: { processId: string; version: number } | null;
        reason: "dataMissing" | "resultNotStorable" | "tooMuchData" | "tooMuchForScript" | "tooManySteps" | "tooManyTimers" | "keyMissing" | "keyEmpty" | "keyNotText" | "instanceFull" | "noIdentity" | "versionLost" | "endedFromOutside" | "noAnswer" | "stepFailed";
        count: number;
        first: string;
        last: string;
        receiver: { kind: "waits" | "mayWait"; instance: PublicProcessInstanceIdentity | null } | { kind: "start"; processId: string | null } | { kind: "mayStart" };
        sender: PublicProcessInstanceIdentity | null;
      }[];
      /** The Messages refused because an instance did not answer, one for each instance, version and Message, the last one first; at most 16. */
      unansweredMessages: {
        instance: PublicProcessInstanceIdentity | null;
        process: { processId: string; version: number } | null;
        /** The ID in the model; `null` for a Message that was sent by its name. */
        messageId: string | null;
        refused: number;
        first: string;
        last: string;
        /** Since when the engine is past the instance; `null` while it is not since `last`. */
        answered: string | null;
      }[];
      /** Since when the engine counts them; `null` where nobody does. */
      unansweredSince: string | null;
    };
  };
}>;
```

The reason is one of three fixed words for the end of the first failed attempt, the only one Temporal keeps. `notFinished` is no proof of a fault: after a start of the engine Workers an instance that only waits until others are rebuilt [has it too](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#steps-the-engine-fails-to-carry-out), and the page says so. No message, value or stack of the engine is told; the log of the engine Worker has the cause. The step cannot be named, since only the instance could tell it, and the page says so. An instance whose memo is not one the platform's engine writes is left out: it is no Process instance of this platform. A failure to ask is 500 `internalFailure`, never an empty list. It reaches only those who waited for that question, and the page then says that it is not known.

No operation of the platform reaches such an instance, Cancel Process included. It goes on by itself once the engine is repaired, at the latest after ten minutes, or once its turn to be rebuilt comes. Until then it can only be terminated in Temporal, which loses its work and is wrong after a change of the release, where going back saves it. The platform shows a terminated one as [ended outside the engine](#an-instance-that-stopped-without-an-end). That is no advice for a start that is not confirmed: such a start stays open on the platform.

The person who started it learns it too: the [open answer of a direct start](BPM-PLATFORM-HUMAN-WORK-SPEC.md) says so when the same start is sent again after the fifth failure. A Message start keeps the answer that its delivery is indeterminate.

The engine also runs [Workflows of its own](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#the-engines-own-workflows-that-stand) for an environment: one that takes Messages, Signals, Timer starts and new deployments, others that keep the waits, the versions and the programs, one for each planned Timer start that is due, and one for the dates of each version's own timer. When a step of one of them fails so, `engine` tells it. The page says it above the table of incidents, since it concerns the whole environment: that Messages and new starts stand still, what waits for each part, why, and since when. A release that breaks one part mostly breaks many, which nobody can tell apart, so those of one kind and reason are one line with their number and the earliest known time. The page says how to change the release, which is to stop every engine Worker of the present one before the first of the fitting one starts, and warns against ending or resetting a part in Temporal.

The engine can stand without failing at a step, as where it waits for a part that no Worker can replay. So the same request [asks it for that](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#what-the-ingress-says-of-itself), and `ingress` tells its answer: what takes Messages ended or never was, a part was lost, a call fails for good, an instance has kept it waiting for two minutes, or a step or a new deployment has taken more than 15 minutes. The page says each in words, with what an operator can do and, for a lost part, the one Reset that is right. Where the engine gives no answer within five seconds, the page says that it is not known whether Messages and new starts go on, and tells the rest. Of an instance that does not answer the page says which one it is, with the way to its page, how many more there are at least, and since when the engine is at this step. The engine goes on once the instance answers. One that it only looks at (`look`) it else gives up by itself, so there a person first waits. It does not give up one that is to confirm a Message or a Signal (`delivery`) or its own start (`start`), because nobody else can tell whether the instance took it. So the page says that everything waits behind it and that a person looks at once, names the two cases in which waiting helps, warns against sending or starting it again, and leads to the [guide of the server](../platform/apps/server/README.md#an-instance-that-does-not-answer), or for a start to whoever maintains the engine. An instance that has not confirmed its start mostly has no name on the page, because the platform records an instance that the engine starts only once it began. No Message that the platform sends itself starts one this way, so it knows no publication or Business Key of it either. The page then tells the Message and the version, where a Message starts it, and where Temporal shows the instance. Where an instance is named, the page leaves out that the same step has taken more than 15 minutes. Nor does the engine give up a look where only the instance can tell which Signals it sent itself, so the page sends whoever still reads the name of the same instance alone after an hour to the [guide](BACKUP-AND-RESTORE-GUIDE.md#if-the-engine-waits-for-one-instance-without-an-end). The page says that it takes ten minutes at least, for each such instance anew where a Message waits, that it can take about an hour, and longer if very many wait, where a Signal asks one that only waits to be [rebuilt](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#one-rebuild-at-a-time) after a restart, and sooner within an hour after another one was given up. Going back to the release before is only for somebody who [kept the engine across an update](../platform/apps/postgresql-migrate/README.md#if-you-go-on-all-the-same), which is not supported, and whose engine Worker says in its log that it cannot continue the instance. Of an instance that gave no answer only once the page says nothing, since a healthy one behind a slow Worker does the same. An absent section is still no proof that they do: the first two minutes of a wait for an instance and the first 15 of any other, a broken part that nothing has asked yet, and a direct start that waits for one stay [silent](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#what-the-ingress-says-of-itself).

**A completion whose answer never comes.** Completing a task can change which Messages or Signals the Process waits for, or send a Signal. The engine commits such a completion first and only then tells the part of itself that keeps the waits, or hands it the Signal, and it answers after that. While that part stands or is gone, the completion counts and its answer does not come. From then on no other completion of the same instance gets an answer either, whatever it changes. One whose next step fails is among them: the engine rolled it back, and the task is still open. Whoever completed the task reads after 24 seconds that the completion was sent and it is not known yet whether the engine took it, **Ask again** tells the same, at once while the server still has the submission under way and otherwise after another 24 seconds, and the way back to the tasks stays closed, because the page takes the outcome for open. This is a limit: the engine has no answer that says "committed, not confirmed". Where the engine goes on, the same request gets its answer. Until then Operations says beside the standing engine where the outcome is told:

- **The page of the Process instance decides.** A completion is sent under its action ID as its command identifier, and the engine publishes the steps of a completion as it commits it, before it waits for that other part. So the instance's History can be read meanwhile, and a record there whose Command ID is that action ID proves that the completion counts. The work actions of the instance's [operator history](BPM-PLATFORM-OPERATOR-HISTORY-AUDIT-EXPORT-SPEC.md) name the action ID, with the person and the exact task occurrence. A step that ended the task in another way, such as a Timer, a Message or a cancellation, has another Command ID.
- **No such record proves less.** The completion had not counted up to the last step that History shows. It may count later, as long as its outcome is open: a request can still be on its way, and the platform sends an open completion again by itself, in local mode at its next start at which the engine answers. Nothing is known of steps that History names as missing, nor where it cannot be read, as of an instance whose own steps fail.
- **The list of tasks is only a hint.** A task that is still there may be the next occurrence of the same one, since a Process can lead back to it and the list shows no occurrence number. A task that is gone may have ended without this completion, and the list leaves out instances that it cannot read. The person who completed the task needs another window for the list, because the page of the task holds them until an answer came.

`ingress` also tells of two limits of the engine that nobody else hears of:

- **Room for waiting instances.** The engine takes 8,192 instances that wait for a Message or a Signal, and 65,536 waiting points of them together, and halts each further one [for good](#an-instance-that-stopped-without-an-end). A waiting point is one address of one instance, so two instances at the same Signal are two. From 80 percent of either on, the page warns above the incidents, with both numbers, and does not say that there are no incidents. An instance that waits already is not safe: it gives its place up when it goes on, and is halted at its next wait if the room is full then, or at a step with more waiting points if those are used up. So the page says that long-running instances are at risk first, and that only an instance that ends makes room surely. Completing an open task with a Message or Signal boundary Event, which counts as waiting too, or letting a Message come makes room only where no further wait follows. The page does not list the waiting instances. The limits are the engine's own, and no setting raises them. Whether 80 percent is early enough depends on how many instances begin to wait a day: at 200 it is about eight days.
- **Signals that left somebody out.** A Signal that an instance throws reaches about 1,000 instances at most, together with those that its receivers' own Signals reach, and the thrower goes on without hearing of it. The page tells for 30 days, of the newest eight that the engine remembers (the page says that it keeps no more), how many were reached until then and which instance threw the Signal that was cut: not the first of such a chain, and also one that a Timer or a Message had just started. The engine keeps the name at the moment of the cut, so an instance that ended meanwhile is still named; one whose identity is longer than the engine keeps is not. A Signal sent from outside is no instance's and is not told here, because its caller has the answer. Others were left out, whose number nobody knows, because the engine stops counting at the first one it cannot reach. A waiting instance among them still waits. A Process that the Signal starts did not begin, and nothing begins it later, so a person has to start it, where it has a start of its own beside the Signal. The operations group can [send the Signal by its name](BPM-PLATFORM-MESSAGE-INGRESS-SPEC.md#signals-sent-by-their-names), without the values of the instance unless they are given with it; under `bpmn-2.0.2` an instance has to throw it again. Either reaches the next ones, but what the Signal starts begins once more too, and whoever goes on waiting for it after each one reacts again and takes a place among the 1,000. So do those who failed, and where they are many, a new Signal [ends at them again](BPM-PLATFORM-MESSAGE-INGRESS-SPEC.md#who-did-not-take-a-signal) until somebody corrects or ends them. The Signal's name is not told, since one step can throw several.
- **Signals that failed at their receiver.** Each instance that a thrown Signal reaches takes its next steps on its own ([CIB-INT-0033](CIB-BPMN-RELATION-REGISTER.md#cib-int-0033--cib-commits-every-receiver-of-one-stimulus-in-one-transaction)). Where they fail, the instance stands as if no Signal had come, a Process that the Signal should start does not exist, and the thrower went on without hearing of it. The page tells for 30 days, of the newest eight causes that the engine remembers, one line for each: the last receiver, the Event it waited at or should begin with, why in fixed words, how often, the first and the last time, and the instance that threw the last one. The engine's own code is not told, since the words are what a person can act on. The version is told, so that a failure of a corrected version is another line than one of the version before; where the engine does not tell it within five seconds, or has lost it, a start is named by its Process ID alone. An instance that waits in a called Process is named as the instance that was started, which has the page. The version is that instance's too, also where the Event stands in another file's Process, so the page tells to correct and deploy that file first and then its callers, which keep the version they call until they are deployed again. Equal element IDs in several called files, or in two versions of one, are one cause to the engine, and the page says that such a line counts them together. The other receivers of a cause are not named and the instance search does not know a step, so the page says that every instance of the version that waits at the same step may be one of them. Fewer than eight lines stand where names are long, and a cause that gave way begins to count anew. Product 2 can neither change an instance's data nor send a Signal, and the page says so: a waiting instance can be helped where one of its open tasks enters what is missing, else a corrected version is deployed, the instance cancelled and its work started again. The page of an instance tells the same while the instance is the last receiver named, so an instance without that note may have missed a Signal too. The two times come from the clocks of the servers that run the engine; where one is set back, the last time stays at the later one it had.
- **A Process that may have had to start.** Where the engine [lost the current version](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#lost-deployments) of a Process, nobody knows which Signals start it. A Signal that an instance throws reaches everybody else then, and the same list has a line of the kind `mayStart`: a Process may not have been started, and which one the engine cannot say. It counts every Signal that instances throw meanwhile, whether or not it would start that Process, so the page asks a person to judge it, and to deploy the Process again, which ends it.
- **An instance that did not answer.** The engine asks each instance that may wait for a thrown Signal. One that [does not answer](kernel/ARCHITECTURE-SPEC.md#population-ingress), as one that the present release cannot run on, would keep every later Message and Signal waiting, so the engine goes on without it after at least ten minutes, longer with many such instances. For an hour after that, it waits for only two attempts, as long as no more instances are silent than it gave up before, and then an instance with nothing wrong can be among them, if the engine had too much to do, if broken instances beside it took the time, or if it only waited to be [rebuilt](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#one-rebuild-at-a-time) in another engine Worker. For one that waits for that in the Worker that asks, the engine waits longer, about half an hour in all for the Signals after one restart. The same list has a line of the kind `mayWait` with the reason `noAnswer`. It counts how often an instance was left out, so three instances that missed two Signals each count six, and it names the last instance alone. The page says both, since it cannot tell the others. The log of the engine Worker can: it has a line for each of ten instances at most each time some are left out, with the Workflow and the Process instance, and one line with the number of the rest. The name of the Signal is not there, since an expression can make it of an instance's data. Whether they waited for the Signal nobody knows. An instance that did wait needs the Signal once more, which only an instance that comes to the sending step brings, and which may also start new instances.
- **Messages refused because an instance did not answer.** Whether an instance waits for a Message only the instance can tell. While one [does not answer](kernel/ARCHITECTURE-SPEC.md#population-ingress), every Message with the same ID to its version is refused with `host.population.receiverUnanswered`, also those for other customers, and nothing changes. The sender reads that an instance did not answer, that the Incidents page names it shortly after the refusal, and else to send the Message once more and look there again. The page has one line for each instance, version and Message: which instance, which Message, how often, the last time, and whether further ones are refused too or since when the instance holds the Message up no longer. Then the sender can send it again, unless another line tells of an instance that still does not answer, for the same Message or for one that cannot be told apart from it. Where two instances did not answer for one Message, the page says that this happens after a change of the release. It never calls the instance broken, since a healthy one that waits to be rebuilt in another engine Worker looks the same. While a Message still waits for such an instance, the text of the standing engine names that Message too.

  The page tells what to do in four short steps, and [the README of the server](../platform/apps/server/README.md#an-instance-that-does-not-answer) the rest. Terminating stands last, because it loses work, a healthy instance can be silent for a while, and each one that a change of the release broke can be saved. First wait, but look for the cause at once if the release was just changed. The cause stands under "Steps the engine fails to carry out", which has no instance that was only asked, or in the log of the engine Worker. If the release was changed at any time since the instance began, terminate none. Go back only if the log says that the present release cannot continue the instance, or after more than an hour, since one that only waits needs no way back. The README gives the same advice.

  The limits:
  - The engine keeps the lines in memory and begins anew with each new Run of its ingress, after about a hundred delivered Messages by calculation, so an empty list proves nothing about the time before `unansweredSince`. The page then says at its end since when the engine has refused none, and that earlier refusals are not listed. It does not advise to send a Message again there, since one that was refused before may have been delivered since.
  - The key, the value, the command ID and the name of the Message are not told. The ID is told only where the Message was sent by its channel, as the platform sends it: a name can come from an instance's data ([CIB-INT-0024](CIB-BPMN-RELATION-REGISTER.md#cib-int-0024--a-message-name-given-by-an-expression-is-resolved-when-its-subscription-opens)). Such a line says "A Message".
  - Whether an instance answers again shows only once the engine asks it, as with the next such Message, or once the instance reaches the engine by itself. A Worker can repeat such a call for an instance that it cannot continue, so rarely a line says too early that the instance holds nothing up. The next refusal corrects it.
  - Only the newest 16 lines are kept, which the page says once there are as many.
  - A look ends at the first instance that does not answer, so of several at one Message only that one has a line, and the next one appears once the engine is past it. The list therefore does not show how many there are, as where a release broke many. The page says so.
  - A line whose instance the engine is past goes 30 days after the last refusal; one that still holds Messages up stays.

The page does not say that there are no incidents while it shows such a line or a Signal of either list. Unlike a [stopped instance](#an-instance-that-stopped-without-an-end), which stands for ever, a Signal's line goes after 30 days.

### The engine of this environment

Product 2 cannot tell a deleted instance from a wrong Temporal address by asking for the instance: both answers are "not found". So its store keeps which engine it belongs to: the first Run of the Workflow `runPopulationIngress`, which [stays the same](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#which-population-a-server-holds) for as long as the engine exists and which no other engine, Namespace or emptied server can show; only a [copy](#what-the-look-does-not-tell) of Temporal's database can. `GET /api/v1/engine-population` looks now and tells the operations group what it found; the section on the Incidents page shows it. Neither names the address or a Run, as [no public contract does](BPM-PLATFORM-MESSAGE-INGRESS-SPEC.md): whoever compares them runs the servers and reads their configuration and [log](#the-lines-of-the-log).

```ts
type PublicEnginePopulation = DeepReadonly<{
  /** `same` is also told of an engine met for the first time. `unanswered`: Temporal gave no answer or refused it. */
  look: "same" | "other" | "absent" | "ended" | "unanswered";
  /** Whether an engine has registered a version of this store, so that the store needs that very engine and no new one. */
  hasRegisteredVersion: boolean;
  /** The engine the store belongs to, null while none was ever met. */
  known: {
    recordedAt: string;
    /** Since when every answered look found it; null when the last one did not. */
    sameSince: string | null;
    /** When the engine was seen furthest. */
    seenAt: string;
    /** Since when Temporal shows less of the engine than that; null while it does not. */
    olderSince: string | null;
  } | null;
}>;
```

The store takes the first engine it meets. While the engine has registered no version of a definition, the store follows whatever engine it meets and forgets one that is gone, so an address corrected right after the installation needs nothing else. **The first registered version decides for good:** between the engine's answer and its record, Product 2 looks once more, so the store belongs to the engine that took the version. If that look gets no answer, the deployment goes on, the store forgets the engine it held, and the next answered look decides. From then on another engine is `other`.

**Read the line `engineRecorded` of [the log](#the-lines-of-the-log) before the first deployment**: a wrong address that has an engine of its own looks right, and only a person knows better.

In shared mode the recovery Workers look every ten minutes; in local mode the server looks at its start and with each round of its [search for instances](#how-the-search-goes-on). In both modes each request of the page looks by itself, so a corrected address shows at once. A look that got no answer changes nothing that is stored.

| What the page says | What to do |
|---|---|
| another engine | Check the address, the Namespace and the Task Queue, and deploy or start nothing before they are right. The line `engineOther` names what was asked and both engines. |
| no engine, though a version is registered | Check the address first. If it is right, the server was emptied or replaced: stop, make no new engine with `create-population`, and put back Temporal and Product 2's database together, each from its backup, Product 2's from the older one ([what may be put back](BACKUP-AND-RESTORE-GUIDE.md#what-may-be-put-back)). Product 2 does not go on with a new engine, since the instances, their waits and the registered versions exist only in the lost one. |
| no engine, and no version is registered | The installation has no engine yet: check the address, then run `create-population` of the engine Worker, as the [walkthrough](BPM-PLATFORM-BROWSER-WALKTHROUGH.md) shows. |
| the engine has ended | Nothing begins it again. Check the address first. If it is right, put back Temporal and Product 2's database together, each from its backup, Product 2's from the older one ([what may be put back](BACKUP-AND-RESTORE-GUIDE.md#what-may-be-put-back)); before the first registered version nothing is lost, and a new engine on another Task Queue is enough. |
| an older state | Temporal was probably restored from a backup that is older than what Product 2 saw. The history of an instance that went on after that backup can be wrong. Find out which backup it was before anything is deployed or started. If Temporal was put back on purpose, go on: the notice ends once the engine has passed the point that Product 2 saw. |
| no answer | Temporal cannot be reached, or the connection lacks a right; the server's log has the cause. |

#### The lines of the log

A recovery Worker writes them to its standard output, a server to its standard error, each as one JSON object with `temporalNamespace` and `temporalTaskQueue`, the address that was asked:

| `event` | When | What it names beside the address |
|---|---|---|
| `engineRecorded` | The store came to belong to an engine; written by the one process that recorded it. | `firstRunId`, and `runStartedAt`, the start of the present Run |
| `engineOther` | A look found another engine than the known one; each process writes it once, and again only after it found the known one or a third one. | `knownFirstRunId` and `metFirstRunId` |

The first Run is the one that Temporal shows for the Workflow `runPopulationIngress`.

#### What the look does not tell

- A copy of the Temporal database at another address has the same first Run and passes for the engine.
- An older state is noticed only while Temporal shows less than Product 2 saw at its last look, so a restored engine that passed that point before the next look is not noticed.
- A Reset of the ingress in Temporal puts it back to an older state, and is not noticed, since the reset Run begins later than the one before.
- While servers and Workers of one installation run with different addresses, the one that looks last before the first registered version is recorded decides. Restart all of them after a corrected address.

#### An engine recorded by mistake

A first version that was deployed at a wrong address ties the store to the wrong engine, and so does an update of a store with versions whose address was changed at the same time. Only for this case, and **never when Temporal was lost, emptied or replaced**, an operator can have the engine recorded anew:

1. Stop every server and every recovery Worker.
2. Correct the address, the Namespace and the Task Queue.
3. Delete the one row: `DELETE FROM bpmn_platform.operate_engine_population;`, in local mode `DELETE FROM engine_population;` in the Operate database.
4. Start again, and compare the first Run in the line `engineRecorded` with the one Temporal shows for the Workflow `runPopulationIngress`.

A version that the wrong engine registered is not known to the right one: deploy it again. Instances that were started at the wrong address stay there.

#### How many deployments an engine takes

**An engine takes 4,096 deployments in all** ([host restriction](kernel/ARCHITECTURE-SPEC.md#population-ingress) `host.population.deploymentCapacity`). It forgets none: a version that a newer one replaced still counts, and so do most that the engine refused itself, as for a Message name that another process has. A model that the platform's check rejects before (`422`) does not count. Every deployed BPMN file counts, also one that was deployed before unchanged, since that is a new version as well. So 10 deployments a day last for a little more than a year, and a build that deploys all of 30 models every day for less than five months.

- **Only deploy what changed.** Nothing else delays the end, and the platform does not leave out an unchanged file by itself.
- **A correction of a called process costs one deployment for its own file and one for each file that calls it, up the chain**, since a caller keeps the version it was deployed with. A process that ten files call directly costs eleven. A caller that need not have the correction yet can wait for its next change of its own.
- **From 3,277 deployments on**, four fifths of all, each deployment says how many the engine has taken: the page beside the new version, and the answer to a program as the notice `platform.engineDeploymentsRunningOut` with the detail `3277 of 4096`. The server's log warns without the number, in a `serviceFailure` line of the family `engine`, at most once in five minutes: a build that deploys 30 models in that time leaves one line, and the next line counts the other 29 as `repeated`. Only a deployment brings the end nearer, so nothing between two of them has to be looked at. The number is the engine's own for its latest deployment; refused ones after that one are not in it.
- **After the last one** the engine refuses every new version for good, with 409 `engineDeploymentsFull`. The server's log has an `internalFailure` line for each refused deployment, which names the error `DefinitionEngineRegistrationError` and gives the reason in its `cause`. The versions it has can still be started, by hand, by a Message and by their timers, and running instances go on. A lost version still [comes back](#versions-lost-with-the-database), since the engine has it already.
- **What to do then:** set up a second installation with a Namespace and an empty database of its own, and deploy the current versions there. A Task Queue of its own in the same Namespace is enough as well, with [one exception](../platform/apps/postgresql-migrate/README.md): a program that plans starts for a date must not use one `scheduleId` in both installations for the same process and version number. Send new starts and Messages to it, hold the timers of the first one, and let that one run until its last instance has ended. Nothing moves an instance or a list from one to the other, so begin with this before the limit is reached and not after. Do not give the first installation's database to a new engine: [it belongs to its own](#the-engine-of-this-environment).

### Instances without a record

After Product 2's own database is restored from a backup, instances run in the engine that no list, task or history here shows. What an operator does then, step by step, stands in the [backup and restore guide](BACKUP-AND-RESTORE-GUIDE.md). The engine still has them, so Product 2 searches its list for them and takes up each one whose version it has. `GET /api/v1/instance-search` tells the operations group what it found; the section on the Incidents page shows it. The search deploys no version and sends no start. The answer names no instance, no address and no Workflow or Run.

```ts
type PublicInstanceSearch = DeepReadonly<{
  /** Whether instances may exist that the search has not met yet. */
  looking: boolean;
  /** Everything that began before this moment was searched for, null before the first search came through. It lies at least 20 minutes before the last round. */
  searchedAt: string | null;
  /** The versions they run, in the order of process and number, at most 50; `moreVersions` tells that there are others. */
  versions: {
    processId: string;
    version: number;
    sourceSha256: string;
    state: "present" | "unconfirmed" | "missing" | "replaced";
    instances: number;
  }[];
  /**
   * What the engine began by itself in versions that the platform does not have, at most 50 deployments in the order of their numbers;
   * `moreVersions` tells of others too. Process and file are null where nobody told them yet or the engine no longer holds them.
   */
  deployments: { number: number; processId: string | null; sourceSha256: string | null; instances: number }[];
  moreVersions: boolean;
  /** There where the platform cannot read of some instances which version they run: they stand in no number here, and the log names them. */
  hasUnreadable?: true;
  /** Instances that could not be asked yet whether their start went through; they stand in no other number. */
  undecided: number;
  /** Instances that were taken up whole, of all rounds until now. */
  takenUp: number;
  /** What else stands at the engine's address and is no instance of it, of the last two days that were searched. */
  foreign: number;
}>;
```

An instance counts as recorded when a confirmed start or an accepted Message start here has its identity. A planned start is no record of its date's instance in any state, since [an active timer](BPM-PLATFORM-DEFINITION-SCHEDULING-SPEC.md#timers-that-start-instances-by-themselves) or another planned start may have begun that one; a planned start that began it confirms it. A direct start or a Message start whose outcome is open decides nothing yet: its instance is kept in mind and looked at again in every round, and what the page told of it stays, but it is told anew only once the start failed. One that failed is no record, since it began no instance: another start holds [its address](BPM-PLATFORM-HUMAN-WORK-SPEC.md#a-start-repeated-after-the-database-was-restored), or none does. Of each other one the engine is asked whether its start went through, since a start that never came through is no instance. One that Temporal has removed is told no longer.

| What the page says of a version | What to do |
|---|---|
| the platform has it (`present`) | Nothing: its instances are [being taken up](#taking-an-instance-up), at the latest with the next round. |
| the platform has it, but the engine has not confirmed it (`unconfirmed`) | Nothing: Product 2 asks the engine again by itself, in local mode about every ten seconds, and the round after the answer takes the instances up. If it stays so, the log tells why the registration fails, and the version's own page what keeps back one that calls processes of other files. |
| the platform does not have it (`missing`) | Deploy the file with the named SHA-256 again, with the same semantic profile and overlay and the DMN files it had. The one with the highest number of its process comes back by its files alone, an older one where the sender [names the version to restore](#versions-lost-with-the-database), in any order. The next round takes its instances up. Several versions can have the same SHA-256, since it is that of the BPMN file and a changed DMN file is a new version, too. |
| the platform has something else under this number (`replaced`) | Another file, profile or overlay, or the same file with other DMN files, has the number here. A deployment no longer causes this, since it gives no file a number that the engine used for another; a store that belongs to another engine still can. Product 2 can never show these instances under it; they run on in the engine. |

#### Versions lost with the database

A database restored from a backup lacks the versions deployed since, while the engine still has them and goes on with their instances. The engine names a version by its process, its number and its file, so a lost number given to another file would hide those instances for good. Before a deployment gets a number, Product 2 therefore asks the engine which versions it has, and only then reads its own.

| What is sent | What it becomes |
|---|---|
| the very files of the lost version that has the highest number of its process, here and in the engine; a version that the engine refused does not count | That version, under its number. The engine is given nothing new. Sent once more without `asVersion`, they are a new version, as where nothing was lost. |
| the files of an older lost version, with `asVersion` and its number | That version, under its number, however often the request is sent. The engine's current version stays the current one. |
| the same files without `asVersion` | A new version, which becomes the current one, as a return to earlier rules does. |
| anything else | A new version, with a number above every one that the engine or Product 2 used. Numbers can have gaps. |

- **The same files** means the BPMN file, the semantic profile, the source overlay and the DMN files, by their checksums. The engine keeps them with each deployment. Where they differ from those of the version named in `asVersion`, or the engine has no such version, the answer is 409 `versionNotRestorable`, and nothing is stored.
- **A new version replaces the current one, lost or not.** What the replaced one had scheduled by a Timer start ends in the engine and does not come back, not even when that version is restored. The answer to the deployment says so where the replaced version is a lost one (`platform.lostVersionReplaced`).
- **A lost version that calls processes of other files** comes back with the versions that it calls in the engine, whether or not the platform has those, and also where a newer one of them no longer fits it. Only where the engine refuses its file together with the newest versions, as for the size of all of them, does it have to wait until a version that fits is deployed. Bring the lost versions back before a version that still waits in the restored database is taken: the platform cannot tell that one of them, stored later under another process, contains a process of it, and would put the waiting version above it.
- **`GET /api/v1/definitions/lost-versions`** names every lost version with its number, its checksums and whether it is the current one. The form “Add BPMN definition” shows them before the button and offers to restore one.
- **A version that the engine had refused is not among the lost ones.** If its files get the number it had, the engine answers with the same refusal once more, also where its reason is gone by now. Sent again they get the next number, and the engine decides anew.
- **Two deployments at once** never give one number to two files, and the current version is the one that sending them one after the other leaves. If both send the files of a lost version, that version comes back once, or the later one becomes a new version of the same files.
- **A limit: a deployment nobody can read** is one whose Workflow Temporal no longer holds, or that was registered by a release before this one. Its process and number are unknown, so a new version can get its number. The platform then never shows the instances of the lost one. The very file that such a deployment has does not get its number again: the engine still has a record of it, which Product 2 asks for before it gives the number, and the file becomes a version of its own. Which version is the current one can be told wrongly here, since only the readable ones are compared. The list, the form and the answer to every deployment name it by the engine's own number (`platform.deploymentUnreadable`).
- **No answer, no deployment.** The engine has 5 seconds to tell its versions, and no longer than until 27 seconds after the request came in. Otherwise the answer is 503 `engineVersionsUnavailable`, and nothing is stored.
- **A lost process keeps the names of its Message starts,** and each name can start only one process. A deployment of another process with such a name is refused with 409 `conflict`, which says so; its version is stored as refused and not listed.

#### Instances the engine began by itself

A Timer, a Signal, a condition or a Message that another instance throws starts an instance without a caller, so nobody records it here beforehand, whether or not the database was restored. A round of its own looks for such instances every half minute, in local mode too. It reads the running ones of the last two minutes from Temporal's list and [takes each up](#taking-an-instance-up) at once. So such an instance stands in the lists, with its User Tasks and incidents, about half a minute after it began, plus the time until Temporal lists it, mostly seconds, and in shared mode until the lists are read again. Up to then nothing here tells of it.

- It was never lost, so it is not marked as taken up, is in no number of the instance search and gives no alarm.
- One that has ended by then, or that this round missed, is found by the next round of [the search](#how-the-search-goes-on) and recorded then, as closed if it has ended.
- This round reads 500 instances of the list at most, those of callers included. Where more began within two minutes, or went on in a new section (Run), the others wait for the next round of the search too.
- The engine tells only the number of its deployment. Before Product 2 takes an instance up it asks the engine which version has the number, one question for each number in a step, and keeps the answer for the page alone: a Temporal put back to [an older state](#the-engine-of-this-environment) gives the numbers it lost out again. Of a deployment whose Workflow Temporal no longer holds, or that an earlier release registered, the version cannot be asked for by the number. If Product 2 remembers which version it was, it asks for the engine's record of that version, and takes the instances up where the record names the same number. Without a remembered one it does not search its versions for it: the instances are told by the number alone, stay without a record here, and the page says that no version could be matched, not that Product 2 lacks it.
- A number that belongs to no version here is one of a version that was lost with the database, or of another deployer at the same Task Queue. `deployments` tells it, with the process and the SHA-256 of its file where the engine still has them. Bring that version [back](#versions-lost-with-the-database) as for a `missing` one, unless it is another deployer's; its instances then count among the `versions` as `present` and are taken up with the next round. Where Product 2 has a version with that file which the engine has not confirmed or has refused, the instances stand under that version as `unconfirmed` or `replaced`, and no file is asked for.

#### Taking an instance up

An instance is taken up when the engine says that its start went through, Product 2 has its version with the same file, profile and overlay, [the engine has registered that version](#the-dmn-files-of-an-instance-taken-up), and a second look at the engine still finds [the known one](#the-engine-of-this-environment). From then on it is an instance like any other: it stands in the lists, its tasks and incidents are shown, and its history is read from the engine, with a [marked gap](#incomplete-histories) where Temporal has removed steps.

- **It stays recognizable,** unless [the engine began it by itself](#instances-the-engine-began-by-itself). The page of the instance says that Product 2 found it in the engine and does not know when it was started, and tells the operations group that [who started it](BPM-PLATFORM-PROCESS-INSTANCE-SEARCH-SPEC.md#who-started-an-instance) is not known. `takenUp` of the [instance search](BPM-PLATFORM-PROCESS-INSTANCE-SEARCH-SPEC.md#public-contract) names it. The mark is never removed.
- **Its start is confirmed without its command.** The engine retained the digest of a direct start and not its values. A [repeat](BPM-PLATFORM-HUMAN-WORK-SPEC.md#a-start-repeated-after-the-database-was-restored) is compared by that digest and brings the values.
- **One that has ended is recorded as closed** in the lists of tasks and incidents at once, so that neither list waits for an answer about it.
- **The start's record is written last.** It alone tells the search that the instance is recorded, so after a crash the next round does everything again, and nothing is stored twice. Until then the instance counts as one still to be taken up. If Temporal has removed it by the next round, it is recorded as ended, without the digest of its start.
- **The start of a caller goes first.** While a start for the same address is open here, the instance is left alone until its outcome is known.
- An instance that cannot be recorded is reported in the log and tried again in the next round. The others go on, and only then [the search pauses](#how-the-search-goes-on).

**While instances are taken up, the shared lists of tasks and incidents stay readable.** Each names the ones taken up since it was read as [not read yet](#instances-a-list-could-not-read), until a later reading has asked for them. An instance that is still to be taken up is in neither list, and [both pages say so](#instances-that-are-in-no-list-yet). Right after a restore, and wherever one reading of all open instances takes longer than the permitted age, each list [says how old it is](#how-old-a-list-is). Local mode reads its lists on demand.

##### The DMN files of an instance taken up

An instance does not name the DMN files of its version, so the same BPMN file proves nothing about them. The engine's registration does: the engine keeps one registration for each version number with the same BPMN file, profile and overlay, never replaces it, and refuses the same again with other DMN files. So Product 2 takes an instance up only under a version that the engine has registered. A version that the engine refused counts as `replaced`, and one whose registration is still open as `unconfirmed`.

One case cannot be told apart. Where Temporal no longer holds the registered program, because somebody deleted or terminated its Workflow, the engine cannot compare the files and confirms the number all the same. If the number was deployed after the restore with other DMN files, its page then shows those, while the instance goes on with the ones it started with. That version counts as registered, but a direct start of it is refused as `host.deployment.programChanged`, whose text gives a changed engine as the cause. Deploying the files once more makes a version that starts.

##### Instances that are in no list yet

The section on the Incidents page tells how many instances were found and not taken up, by version. The inbox tells only that there are some, in one line above the tasks: their tasks may be missing here, and operators find more on the Incidents page. It has no link, since not everyone may open that page. The answer of `GET /api/v1/work-tasks` carries `unrecordedInstances: true` then, for every reader of the list, as the causes of [instances that could not be read](#instances-a-list-could-not-read) are; otherwise the field is absent.

An instance counts from the moment the search finds it until it is taken up: also one that was not asked for yet, whose version is missing or replaced, or that the engine began by itself and a round of the search found. An instance whose start is [undecided](#how-the-search-goes-on) does not count, and neither does what is no instance of this platform. So the line stays for as long as a version is missing, and it says "may", because some of these instances have ended or have no open task. After a restore it comes with the first instances found, not before. A task of such an instance is not found by its address (404). Local mode does the same.

**The step statistics of a version come back later than the lists.** They have a rule of their own and count no instance whose history was not read, and the histories are read one after another once the instances are recorded. Until each is, and at once where more than 1,000 instances of the version (100 in local mode) are not counted yet, the statistics of that version are unavailable.

#### How the search goes on

How far the search came stands in the same database. A restored database therefore goes on from its own older time and finds what began since; a database without that time, as after the update that brings the search, searches everything that Temporal still keeps.

- A round begins every ten minutes, in shared mode by the recovery Workers and in local mode by the server, which begins one at its start too. A round looks ten minutes behind the one before, because Temporal's list can lack what began just now. One round a day looks two days further back than where the search stands, twice the time between two of them, so that a list or a clock that is up to a day behind hides nothing.
- An instance that a caller started less than ten minutes before its round is asked for with the next round, and told only then. So a start whose record is just being written is no alarm. One that the engine began by itself has nobody else to record it and is taken up at once.
- An instance whose start cannot be told, as while no engine Worker runs it, is asked again in every round. It holds back neither the round nor the time.
- The [half-minute round](#instances-the-engine-began-by-itself) begins once a first round came through, and takes up nothing while the engine is another one or gives no answer. It moves no time of the search. Neither of the two rounds waits for the other, also when the other fails each time. After a failure what is due goes on first, and then comes a pause: a minute in local mode, and in shared mode one second at first and longer with each further failure in a row, up to five minutes. After a pause the half-minute round looks back as far as its last one, ten minutes at most.
- A look without an answer leaves a round where it is. Another engine, or a list that Temporal does not give, begins it again.
- `looking` is true while an older instance was found and not asked for yet, until the first round came through, after a round without an answer or at another engine, and when no round came through for 30 minutes, as right after a restore or while no recovery Worker runs.

**The time belongs to one engine.** Each step of the search looks before and after its request whether Temporal shows [the engine this store belongs to](#the-engine-of-this-environment), and changes nothing if it does not. When the store follows another engine, which it does only before the first registered version or after the [correction by hand](#an-engine-recorded-by-mistake), the search begins anew, and what it found at the one before is told no longer.

#### What the search does not tell

- Whether the known engine was there all the time is known only from look to look, which are up to ten minutes apart. A server or Worker that was at a wrong address for less than that leaves `sameSince` as it is, so a time counted from `sameSince` can be up to ten minutes too long.
- One Task Queue belongs to one Product 2 database. Of two databases at one engine each tells the instances of the other as its own without a record.
- An instance that ended and that Temporal removed before the search came to it is not found.
- A list of Temporal that stays behind for more than a day hides what began in that time.

### Incomplete histories

Temporal keeps a section (Run) of an instance that ended for a limited time, the retention period, and what Product 2 has not read by then is [lost](kernel/semantics/PUBLICATION-AND-OBSERVATION-SEMANTICS-SPEC.md#steps-that-can-no-longer-be-reached). `GET /api/v1/history-losses` tells the operations group how many histories lack steps, how many are no longer read whole, and before that how many may come to lack some. The section on the Incidents page shows nothing while all of them are 0.

```ts
/** How many instances there are, and the first 50 of them. */
type PublicHistoryInstances = DeepReadonly<{
  count: number;
  first: PublicProcessInstanceIdentity[];
  /** How many would stand among `first` and cannot be named because their record cannot be read; absent without any. */
  unnamed?: number;
}>;

type PublicHistoryLosses = DeepReadonly<{
  /** Instances of which the platform can no longer reach some steps, the gap noticed last first; ended ones count too. */
  withGap: PublicHistoryInstances;
  /** What only recovery Workers have. An instance is in one of the two at most. */
  recovery: {
    atRisk: {
      /** Instances that the engine knows, as far as anybody asked, and whose history was last read whole longer ago than half the retention period. */
      instances: number;
      oldestReadAt: string | null;
    };
    /** Instances whose execution or steps the platform reads no further, because they contradict what is stored or cannot be read; the newest instance first. */
    givenUp: PublicHistoryInstances;
    /** What the last daily check of the two action histories found together. */
    actionHistory: {
      /** Before the first has ended for both. `isLate` then says whether one began two days ago and did not end. */
      checkedAt: null;
      isLate: boolean;
    } | {
      /** The older of the two times. */
      checkedAt: string;
      /** Whether none has ended for two days. */
      isLate: boolean;
      /** Whether the two records could be compared. If not, nobody knows how far one of them goes, and the numbers are what was found until then. */
      isCompared: boolean;
      entries: number;
      damaged: number;
      missing: number;
      /** How many of these the history marks only where a page reaches them: those beyond the first 1,000 that the check names. */
      unmarked: number;
      /** Each index that lacks entries of its table, with their number, or `null` where the database cannot use or read it. */
      indexLosses: { index: string; table: string; entries: number | null }[];
      /** Each table of which some index could not be counted, because the database cannot read an entry of the table. */
      uncountedTables: string[];
    };
  } | null;
  /** `null` where Temporal did not tell it; one day is taken then, the shortest it can be set to. */
  retentionMs: number | null;
}>;
```

Every number ends at 10,000, which stands for itself and every higher one, and each comes from an index that holds nothing but such instances. So a request never reads all instances. `atRisk` has no list, since a long outage puts every running instance there; the page opens the instances of the others. An instance whose record is missing or cannot be read stays in `count`, stands in `unnamed` in place of `first`, and the page says that it is missing there; the log of the platform server names it once.

Nobody knows when a step that was not read happened, so the age is that of the last whole reading: the oldest unread step is younger. An instance may therefore be counted that lost nothing and will lose nothing, as one that did no step since. An instance [the engine fails to carry on](#steps-the-engine-fails-to-carry-out) counts too, since it answers no reading, and the page says so. The page also tells from when on steps can be lost: the oldest whole reading and the retention period together. Half the period leaves as much time as has passed, and [stopping an outage](../platform/apps/recovery-worker/README.md) then takes a running recovery Worker, which reads what is missing by itself. Where only the occurrences lag behind the committed execution there is no warning in advance, and a gap in them alone is told by the flow-node metrics, not here, since the history itself is whole.

`givenUp` is what a recovery Worker [gave up for good](../platform/apps/recovery-worker/README.md#items-given-up-for-good): the execution of an instance, its steps, or both, and the instance counts once. The tasks and incidents of such an instance stay current. Where only the steps were given up, the execution is still read, so the instance can stand in `atRisk` too, and in `withGap`. The history of an instance in `givenUp` may not be available, nor the step metrics of its definition version. The [instances Temporal does not know](#instances-temporal-does-not-know) have a section of their own.

`actionHistory` is what the [daily check](BPM-PLATFORM-SHARED-PERSISTENCE-AND-PROJECTION-PROPOSAL.md#the-daily-check-of-the-action-history) of who did what found. The section speaks of it only where the check is late, could not compare, found damage, or found an index that lacks entries, for which it names the command that builds the indexes of the table anew, or could not count the indexes of a table, and repeats that until a later check finds none.

What can still be saved asks for an operator: `atRisk` stands above the incidents, and with it the page does not say that there are no incidents. `givenUp` and `withGap` stay for ever and do not hide that sentence.

An engine that cannot tell the period, or does not within five seconds, hides nothing: the period it told last since the server started is taken, otherwise the shortest one, and then the page says so. A failure to read the store is 500 `internalFailure`, never 0. Local mode has no recovery Workers, so `recovery` is `null` and the page says beside a gap that there is no warning.

### Instances Temporal does not know

An instance is unknown when it ended while the platform did not read it and Temporal deleted it after its retention period, when somebody deleted it there, and after Temporal lost data or was put back from an older backup. Every instance is while the platform reaches another Temporal server or Namespace than before. The Task Queue plays no part, since the platform stores the name of each instance in Temporal whole. The platform decides nothing about such an instance by itself: it stays open in the lists, its history and the step metrics of its definition version are not available, and the platform asks for it again and reads on once Temporal knows it again. If it is gone for good, an operator can release it (owner, 2026-12-28).

`GET /api/v1/unknown-instances` tells the operations group how many instances have no stored end, how many of those Temporal does not know, up to 200 of them, the last 20 releases, and the released instances that run in Temporal after all. The page shows this as a section of its own, above the incidents while an instance is unknown or runs again. In local mode, which has no recovery Workers, an instance is noted as unknown only when somebody opens it or the step metrics of its version.

```ts
type PublicUnknownInstances = DeepReadonly<{
  /** What the last look showed of the engine of this environment. */
  population: "same" | "other" | "absent" | "ended" | "unanswered";
  /** Since when Temporal shows an older state of the engine than the platform saw. */
  olderSince: string | null;
  withoutEnd: number;
  unknown: number;
  /** Those of `unknown` that Temporal should still have, as far as the platform can tell. */
  tooEarly: number;
  /** At most 200, those missing too early first; empty unless `population` is `same`. */
  instances: {
    instance: PublicProcessInstanceIdentity;
    cause: "expected" | "tooEarly";
    unknownSince: string;
    /** When its history was last read whole, `null` where that is not known. */
    lastReadAt: string | null;
    releasableFrom: string;
  }[];
  /** How many are left out of `instances` because their stored record cannot be read or contradicts itself, so that a release would fail. They take no place of the 200, and those behind a full list are not looked at. The log of the platform server names each once. */
  unreadable: number;
  releases: { releaseId: string; actorId: string; recordedAt: string; instances: number; temporalPutBack: boolean }[];
  /** How many of the last 20 releases are left out of `releases` because their record cannot be read. They took place all the same. */
  unreadableReleases: number;
  runningAgain: PublicHistoryInstances;
}>;
```

The cause changes nothing in the release. `expected` says that more time than the retention period passed between the last whole reading and the moment the instance was missing, so it can have ended and been deleted in between. The time of a reading is noted only every ten minutes, so ten minutes are added. Everything else is `tooEarly`, also where the last reading or the retention period is not known: then work was probably lost, and the operator should find out first what happened.

#### Releasing them

The page offers to release every instance that is due when it first shows the list, and the operator can leave each of them out. One that was shown before its hour was over, or that only a later reading brought, is left out until the operator takes it in, also after the list was read again: a release is final, so nothing joins it by itself after the operator has looked at the list. This holds after a refusal, when other instances move up, and for the next ones after a release (decided 2026-12-31). The page says how many of these can be released by now, and one button takes them all in; it leaves out what the operator left out. The release remains a step of its own.

`PUT /api/v1/unknown-instances/releases/{releaseId}` with `{ processInstanceIds, temporalPutBack? }` releases 1 to 200 named instances, every one or none. The caller chooses the ID, a UUID in small letters; the same request again gets the stored answer without another question to Temporal, and another request under that ID is 409 `conflict`, or 403 where another operator used it. All of these must hold, and are looked at when the request arrives:

- A look at Temporal shows [the engine of this environment](#the-engine-of-this-environment), before the platform asks for the instances and again after it, without another engine or a lost one between the two.
- The platform has stored no end of the instance. A registration that [the search](#instances-without-a-record) closed, because it found the instance ended, is no such end.
- The instance has been missing for an hour, and the engine has been found for an hour. So neither a short disturbance nor a Temporal server that was just put right can lose anything.
- Temporal answers now that it does not know the instance. An answer that does not come releases nothing (503 `engineUnanswered`).
- While Temporal shows an older state of the engine, the request confirms with `temporalPutBack: true` that Temporal was put back on purpose and that no other copy of it runs.

Where one does not hold, the answer is 409 with `refused` and its reason: `unknownInstancesChanged` with each instance and why (`known`, `ended`, `released`, `tooRecent`, `unrecorded` or `unreadable`), `populationNotConfirmed` with what the look showed, or `temporalStateOlder`. What is stored of an `unreadable` one is damaged, so it cannot be released; the page names it, the next list leaves it out, and the others can be released without it. Of two operators who release the same instance, or an operator and an instance that Temporal knows again at the same moment, whoever writes first wins, and the other changes nothing.

A release is final for the platform and sends nothing to Temporal:

- The platform goes on asking for the instance by its ID, also where its record cannot be read. If it runs again, it is counted in `runningAgain` and told as `unnamed` there.
- The instance counts as closed. Its tasks and incidents leave the lists, and nothing new can be done with it. An incident action that still waited for an answer ends as `outcomeUnknown`. A task completion that waited stays as it is and is sent no more, also when its user asks again.
- What was read whole of its history stays and is marked as incomplete at its end: `current.released` is `true`, and the last status is one of the past. Of an instance that was never read, or that was not read to its last known step, there is no history to show.
- In the step metrics of its version it counts in `withGap` and in `released` of the population, and adds no steps. Until then they count it as it was read last, or leave it out and say so. Step counts stored of it that cannot be read keep nobody from releasing it, since the sums of the version hold only instances with a stored end; the log names it once. Should the sums hold it all the same, by counts that nobody can read, it is `unreadable`, for the sums would count it twice for good.
- The list of instances and the page of the instance say that Temporal did not know it, and when it was released. Who released it stands in the section and in the [operator history](BPM-PLATFORM-OPERATOR-HISTORY-AUDIT-EXPORT-SPEC.md) of the instance.

For 30 days the platform asks Temporal once a day for each released instance, and again after an hour where no answer came. In shared mode it goes on beyond the 30 days until one answer came after them, since only that answer lets the instance be [deleted](#deletion-of-ended-instances) some day; local mode deletes nothing and stops after 30 days. One that runs there after all is named in the section until it has ended, and stays released: the platform does not show its tasks. An operator has to end it in Temporal.

An instance whose end was read, but not all its steps, before Temporal deleted it cannot be released, since its end is known, and needs no release. Once the engine has been found for an hour, the platform gives up the missing steps by itself. A look right after the answer has to show the engine again, and while Temporal shows an older state nothing is given up. The instance then counts in `withGap`. Until then the step metrics of its version count it as it was read last, or leave it out and say so.

An instance whose history was [given up](#incomplete-histories) is asked for as well: every ten minutes each recovery Worker asks for up to 100 of them, chosen at random. One that Temporal does not know can be released like the others an hour later.

Two cases have no remedy, and in both the step metrics of the version go on counting the instance as it was read last, or leave it out and say so:

- An ended instance whose steps contradict what Temporal tells of it, or of which one is open after the end, though the engine ends all open steps with their instance. They are given up, but not as missing ones. The instance stays in `givenUp`, and the log names the reason.
- An instance whose history was given up and in whose place Temporal has another instance. Temporal does not answer that the instance is missing, so it never counts as unknown and cannot be released. It stays in `givenUp` and open in the lists.

### Deletion of ended instances

Nothing deletes an instance yet. What is there is what has to be known and decided before: when an instance ended, [the days of its version](CIB-BPMN-RELATION-REGISTER.md#cib-ext-0081--product-2-reads-the-days-of-history-that-a-process-names), a setting that is off, and what would go by it. `GET /api/v1/history-deletion` tells it to the operations group, and the page Incidents shows it behind everything that asks for somebody. It is no incident.

**What a deleted instance will look like is settled too,** so that no reader has to learn it on the day on which the first one goes. Its start leaves a note: that the instance existed, on which day its data was deleted and how many days its version keeps an ended one. The note stays [for 400 days at least](#how-long-the-note-of-a-deleted-instance-stays), since only it stops a repeated start under the same ID from running a second time. From the decision on, its registrations say `deleted` in both lists, and every reader passes over them as if they were gone: the lists, the search, the history, the numbers of this page and the recovery, which neither asks the engine for it nor reads its history again. A late writer leaves them as they are. Whoever registers the instance, starts it again, claims, gives back or completes a task of it or brings the engine's answer to a completion asks the note first and stores nothing, so a server that hung until the data was cleared brings none of it back. They do not count as [lost records](BPM-PLATFORM-HUMAN-WORK-SPEC.md). Whoever asks for the instance or for an entry or a task of it gets 410 `instanceDeleted` with the day in UTC and the days, and so does whoever repeats a start, a claim, a completion or an operator's action, since the first one is deleted too. The engine is not asked, although it may still know the instance. A list and a page of the action history are not answered by 410, since they ask for no single instance.

**What has to be true before one goes** is settled as well. The recovery Worker's step that decides it takes up to 50 instances in one transaction, which marks the note and both registrations or nothing. It looks only while the setting is on and its 24 hours are over, and only at versions whose days somebody has read. An instance past its days stays as long as one of these holds:

| Why it stays | What it waits for |
|---|---|
| `stateUncertain` | both lists say that it ended, its start was told to both, and nobody writes one of these records at that moment |
| `historyBeingRead` | the last reading of it is over. One whose history the engine could not give whole, and which is only asked for the rest again now and then, goes after its days, as does one of which nothing more is to be asked |
| `actionUndecided` | an operator's action on it or a completion of its task has an answer. A completion that was never sent because its claim was gone does not count, and neither does one of a released instance |
| `entryNotCopied` | every entry of the action history about it is in both records |
| `entriesDisagree` | both records name the same instance under the number of each of its entries. After damage, or a restore of a part, one may name another instance there. An entry goes by its number from both records, so that of the other instance would go with it. This never ends by itself, so the log of the recovery Worker names the instance when it is found, and then about once a day |
| `messageKept` | Temporal has forgotten the last Message whose answer names it. Until then the platform keeps that Message, so that nobody can send it a second time |
| `failed` | nothing that the platform knows: the database refused to decide on it or to clear it, mostly since something that is stored of it is damaged, or one transaction for it alone took longer than a whole turn. The log names it each time |
| `engineNotAsked` | an operator [released](#releasing-them) it, and the engine has answered, 30 days or more after that, that it does not run |

Such an instance is looked at again after 10 minutes, then after twice as long each time, and at least once a day, or where a Message keeps it, when that may go. It does not stand before the others meanwhile, and the number of those that would go leaves it out.

An entry of the action history from before entries named their instance may be about any of them. While such an entry waits to be copied, nothing is decided and no instance is set aside. [What holds the delivery up](#platform-audit) is told of the entry itself.

**Its data is cleared an hour after the decision,** so that an export that began before can end. Whoever turns the setting off within that hour, or whose version keeps its instances longer by then, gets the instance back whole. One that is held back by then, for a reason of the table that came after the decision, comes back when it is looked at again, a day later at most. Once its data began to go it stays deleted and goes on, or waits while the setting is off.

- **What goes:** everything that Product 2 stores of the instance: its registrations, its history and steps, its tasks with who claimed and completed them, the operators' actions on it, the entries of the action history about it in both records, its business key and the Messages whose answers name it. The note of its start stays [for 400 days at least](#how-long-the-note-of-a-deleted-instance-stays), without what it was started with and by whom.
- **What stays:** the sums of the step metrics, which go on counting it; for each number of a deleted entry a mark that says so; planned starts, which belong to their version. A Message that reached nobody, or of which the engine did not tell in time which instance took it, goes with no instance but [by its own age](#how-long-the-note-of-a-deleted-instance-stays), and so does every Signal that was sent, as its answer can name many instances that did not take it.
- **At most 50 instances in a second,** 5,000 rows and 16 MB in one transaction, and after each one a pause at least as long as it took, so that this never takes more than half of the time. One recovery Worker does it at a time; more Workers make it no faster. An instance with more rows goes in parts of up to 1,000 rows, one in each transaction, and holds up no other. With several such instances the one that was decided on first has that part for itself, and the others share another one.
- **One that fails holds up no other.** The instances of a failed transaction are tried one by one, and the one that fails alone waits as `failed`. Where the database refuses even to store that, the recovery Worker leaves the instance out for ten minutes, and the log names it. One that needs longer than a turn of nine seconds is set aside at the beginning of the next. Its turn ends without giving back its lease, which takes 30 seconds to run out, and from the third such turn on a further pause of 30 seconds or more is added, so the others can wait about two minutes for each recovery Worker that tries it. An instance with very many rows is none of these, since it goes in parts.
- **An entry of the action history that is not copied yet stays,** and with it the rest of its instance, also where the clearing began, since the copying goes by the numbers and would stand still for everybody at one that is missing.
- **An instance with about half a million entries of the action history or more may not go** where the disk is slow: whether both records agree about it is asked in one statement, which may take five seconds. It then waits as `failed`, and the log names it (calculated with 0.5 ms for each page of the disk, 2027-01-02).
- **While the clearing is more than ten minutes behind, nothing more is decided,** so that whoever turns the setting off still gets back what was not begun.

#### How long the note of a deleted instance stays

**For 400 days after the decision, and then the instance was never there.** A look at it answers 404 and no longer 410 `instanceDeleted`. The same start, or the same Message with the same `publicationId`, begins **a second instance**. So whoever repeats starts must use a new ID after 400 days at the latest. The number is fixed, and no setting changes it.

| When | What becomes of the note |
|---|---|
| Temporal keeps ended Workflows for more than 370 days | it stays 30 days longer than that, or the platform would find the instance there without a record and take it up again |
| Temporal does not say for how long it keeps them | it stays until the platform knows |
| The deletion is off, or in its first 24 hours after it was turned on | it stays. No new note comes then either |
| The data of the instance is not cleared, as where the database refuses it | it stays until the data is gone |
| A planned start named the instance | **it stays for good,** with the planned start: the platform would take the instance of such a start for one that it has still to register |
| The database refuses to remove it | it alone stays and is tried again after ten minutes; the log of the recovery Worker names it each time, with `step` `note` |

**A sent Message whose answer names no instance, and every sent Signal, goes after the default days of the setting,** counted from its answer, and never before Temporal has forgotten that answer, plus an hour. Without a default both stay, and so does one that nobody has answered for yet. Once it is gone, the list leaves it out and nobody can learn who sent it. The same Message under the same identifier is a new one then and is delivered again. The same Signal goes once more to everybody who waits by then. With a Signal go the names of those who did not take it, which stand nowhere else.

Notes, Messages and Signals go in the turns of the recovery Worker that clears, only when nothing is left to clear or to decide on, each kind in a transaction of its own with up to 1,000 of them, and with the same pause after it. Of Messages and Signals with long answers it takes fewer, 16 MB in all. So a turn that has instances to clear until its end leaves them for a later one, and a large first stock keeps them for hours.

```ts
type HistoryDeletionWish = Readonly<{ isOn: boolean; defaultDays: number | null }>;

type PublicHistoryDeletionChange = DeepReadonly<HistoryDeletionWish & {
  revision: number;
  actorId: string;
  changedAt: string;
  /** From when on ended instances may be deleted, `null` while it is off. */
  deletesFrom: string | null;
}>;

/** Each number up to 10,000, which then stands for any higher one, too. */
type PublicHistoryDeletionCount = DeepReadonly<{
  countedAt: string;
  /** The change of the setting that it was made for, 0 for none. */
  revision: number;
  due: number;
  dueSoon: number;
  withoutDays: number;
  notUnderstood: PublicStayingInstances;
  notRead: PublicStayingInstances;
  notWhole: number;
}>;

/** With the first ten versions at most. */
type PublicStayingInstances = DeepReadonly<{ instances: number; versions: { processId: string; version: number }[] }>;

type PublicHistoryDeletion = DeepReadonly<{
  /** `null` in local mode, which never deletes an instance. */
  deletion: { canBeTurnedOn: boolean; changes: PublicHistoryDeletionChange[]; counted: PublicHistoryDeletionCount | null } | null;
}>;
```

**The end of an instance** is the time at which the platform had all of its history that it will ever have, written together with the mark that says so. The days count from there, by the clock of the database. Mostly that is the whole history. Three groups get a time although theirs is not whole: an instance that ended outside the engine, one whose remaining steps were given up, and one that an operator [released](#instances-temporal-does-not-know), whose time is that of the release. A released instance counts like the others, although it may still run. An instance that ended before migration 0064, or whose end a recovery Worker from before it noted, has none: a recovery Worker gives it the time at which it finds it. That is later than the real end, so such an instance stays longer than its days and never shorter. Any other ended instance whose history is not read whole has no end at all. It stays, and `notWhole` counts it. One that ended a moment ago is among these until a recovery Worker has read its last steps, and one with a [damaged history](BACKUP-AND-RESTORE-GUIDE.md#if-a-stored-history-is-damaged) is for good.

**The setting** is the last of its changes, and without any change it is off and has no default. `defaultDays` is for the versions whose model names no days and for no other; `null` keeps their instances. `PUT /api/v1/history-deletion/changes/{revision}` makes the change that follows the last one that the person saw. Of two people who saw the same one the second gets 409 `conflict`, on whichever server, and the same change sent again after a lost answer is answered as the first time. The changes stay, with who made them, and the answer names the last 20.

| Change | May delete from |
|---|---|
| turned on | 24 hours later |
| a shorter default, or a first one, while it is on | 24 hours later, and until then nothing at all is deleted |
| a longer default, or none any more, while it is on | as before |
| turned off | never, at once |

**Nobody can turn it on yet,** and that does not rest on the page. `canBeTurnedOn` is `false` in every installation, the server refuses the change with 409 `deletionNotAvailable`, and the table itself refuses a row that is on. The migration of the first release that can delete takes that condition away. The default can be set before.

**What would go** is counted by a recovery Worker and not by whoever opens the page: again after ten minutes, and at once after a change of the setting. The answer names the time and the change that it was counted for. An instance counts as `due` once it is past the days of its version, or past the default where the model names none; `dueSoon` has those that will be within 30 more days. `withoutDays` has those that stay because their model names no days and there is no default. `notUnderstood` and `notRead` stay whatever the setting is, and of the versions of each the first ten are named, without one whose name is damaged. The question before a shorter default says so where the numbers were counted for another default, as they can then be far too low. The count steps through an index from one version with ended instances to the next and reads at most 10,000 entries for each number, so neither the open instances nor those within their days cost anything.

### Cancelling an instance

The operations group can end any running instance that Product 2 started, whether something is wrong with it or not. The page of the instance offers **Cancel Process** until the instance is known to be over: it was read as ended or stopped, a cancellation was answered so, or an operator released it. While nothing can be read of the instance, for a moment or for good because its history is damaged or was given up, the button stays, the page says that the state is not known, and the engine decides what a confirmation then does. The server needs the registration alone. A cancellation of an instance that ended meanwhile is told how it ended, one that the platform knows to be over is refused with 409 `conflict` and told as over, and one that the platform does not hold, as after its database was put back, is refused with 404 `notFound` and told as unknown, never as over.

```ts
type PublicCancelInstanceInteraction = DeepReadonly<{
  kind: "cancelInstance";
  processInstanceId: string;
}>;
```

It ends the root instance with everything in it and every instance it called; the engine's [`cancelInstance`](kernel/semantics/WORK-SEMANTICS-SPEC.md) owns that meaning, and [CIB-EXT-0077](CIB-BPMN-RELATION-REGISTER.md#cib-ext-0077--an-operator-ends-one-running-root-process-instance) its relation to CIB Seven. One called instance cannot be ended alone, here or in the engine, so the request always names the hosting instance.

The two Cancels stay apart. That of an incident names the incident's generation and is refused when somebody repaired the step meanwhile; that of the instance names no step and ends a repaired instance too. No page offers both, both ask with the same dialog, and an incident without a Cancel of its own leads to the page of its instance.

The action is stored, audited, sent and recovered like the others, under one action ID. Its subject is the confirmed registration and not a list of incidents, so an instance whose incidents cannot be read can be cancelled. A closed registration receives 409 and a missing one 404, and both store nothing.

| Answer of the engine | Stored | The page says |
|---|---|---|
| the instance is cancelled, also as the answer to a repeat | `committed` | The instance is cancelled. |
| the instance had been cancelled | `rejected` with `processClosed` and `cancelled` | The instance was already cancelled by another request. |
| the instance had ended in another way | `rejected` with `processClosed` and its status | The instance had already ended, and how |
| the instance had [stopped without a BPMN end](#an-instance-that-stopped-without-an-end) | `rejected` with `processStopped` | The instance had already stopped. |
| too much is open in it to publish its end at once (`host.capacity.publicationBatch`) | `rejected` with `tooManyOpenSteps` | Too many steps are open, nothing was changed; complete some and cancel again |
| another refusal | `rejected` with `semantic` | The engine refused, nothing was changed |
| no answer, no room, an unknown instance, or an answer that is not understood | `indeterminate` | Not known yet. The cancellation is recorded, and if nothing stands in its way, the platform goes on sending it by itself, at the latest after its next start at which the engine answers, so the instance may still end later, also when it has been repaired by then. The button asks again how it stands |

Each refusal after an earlier submission without a certain end becomes `outcomeUnknown`, as for the other actions, that of an instance cancelled meanwhile included: the end may be this action's own. The page can be older than the end of its instance, so neither 409 nor `processClosed` reads as an error. With 409 the server finds the instance over, whether it ended, was halted or was closed outside the engine. The page then says that the instance is over and asks nothing more, also after a lost answer.

A request that got no answer may not have been recorded, and the page says so. No action waits for the [action history](#platform-audit), so neither an event of it that cannot be read nor a failure of its store holds back a cancellation. An open cancellation cannot be withdrawn, which is a limit of this release: it names no step, so unlike the incident's Cancel it also ends an instance that somebody repaired meanwhile.

The page tells an answer at once and then reads the instance again. While the instance is over, or may be after an uncertain answer, and no status read shows an end, because a stored projection is older than it or the platform is still sending, the page goes on reading after 1, 2, 4 seconds and so on up to once a minute. It rests while the operator is at another tab of Operations and goes on, with the same note, when the operator is back. The page stands meanwhile, so it reads the status and the operator history anew at the return; a dialog left open and a download under way end when the operator leaves. The note that an end is not known yet goes when the status shows an end. A dialog still open then closes for good. The heading takes the focus only where that dialog or that note went, so the end of an instance that a page merely follows moves nobody.

The limit on open steps depends on the lengths of the identifiers, so no text names a number. The platform asks for no reason, as CIB Seven's Cockpit does not. It cancels one instance at a time and offers none of CIB Seven's skip options.

Migration 0029 brings a shared database there and keeps its records: the columns of a step are empty exactly for this action. The Operate store (epoch 8) and the incident-audit store (epoch 6) of a local data directory widen the tables of the two epochs before in the same way.

## Authorization

The existing actor resolver supplies the immutable actor ID and exact group set. A new `OperationsAuthorizationPolicy` permits the incident list, detail, actions, and audit only when the actor belongs to the one configured exact operations group. `PLATFORM_OPERATIONS_GROUP_ID` defaults to `operators`; the development fake actor defaults to groups `reviewers` and `operators` so M3 and M4 are both demonstrable.

Authorization is evaluated before an engine Query, action lookup for another actor, repository mutation, or audit search. Denial is uniformly HTTP 403 and causes zero engine calls, action rows, outbox rows, or audit events. An authorized operator may inspect incident audit across actors because it is an operations surface rather than Human Work self-audit. This selects no authentication provider and makes no production-security claim. The existing Process-instance search authorization contract is unchanged.

## Action contract

The public action request is the exact selected interaction:

```ts
type IncidentActionRequest =
  | PublicRetryIncidentInteraction
  | PublicCancelIncidentProcessInteraction
  | PublicCancelInstanceInteraction
  | PublicReleaseHeldStepInteraction;

type IncidentActionResult =
  | DeepReadonly<{
      state: "committed";
      actionId: string;
      interaction: IncidentActionRequest;
    }>
  | DeepReadonly<{
      state: "rejected";
      actionId: string;
      interaction: IncidentActionRequest;
      engineResult:
        | {
            kind: "semantic";
            outcome: "rolledBack" | "rejected" | "semanticFailure" | "unsupported";
          }
        | {
            kind: "processClosed";
            status: "completed" | "cancelled" | "failed" | "terminated";
          }
        | { kind: "processStopped" | "heldStepOver" | "tooManyOpenSteps" };
    }>
  | DeepReadonly<{
      state: "indeterminate" | "outcomeUnknown";
      actionId: string;
      interaction: IncidentActionRequest;
    }>;
```

The nonempty caller-generated `actionId` becomes the semantic command ID. Retry copies `{ kind, commandId, incidentId }`; Cancel copies `{ kind, commandId, processInstanceId, incidentId }`. An unseen action requires a fresh authorized snapshot containing the byte-equivalent interaction, except the [cancellation of an instance](#cancelling-an-instance), which requires its open registration. Retained lookup precedes that fresh snapshot only for the exact bound actor and content, allowing response recovery after Retry removes the incident or Cancel closes the Process. An `actionId` takes at most 1,024 bytes in UTF-8; a request with a longer one is answered 400 with the limit named, and does nothing.

Semantic `committed` maps only to `committed`. For the first and only submission of an action, all of whose transmissions [meet the same Run](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#repeated-inputs), other semantic outcomes preserve their exact outcome as `rejected`, and a matching `processClosed` receipt is preserved as `rejected` with its exact terminal status because closure alone does not prove that this action committed; a last status of `running` is preserved as [`processStopped`](#an-instance-that-stopped-without-an-end). `processUnknown`, retention-indistinguishable absence, infrastructure loss after possible transmission, a refusal that came while an earlier transmission of the action [may still be taken](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#repeated-inputs), or a chain that had no room for the action at that moment, moved on to a new Run or had it skipped by its Worker each time it was sent (`notTaken`: `host.capacity.updatesInFlight`, `host.capacity.updates`, `host.capacity.history`, `host.chain.movedOn`, `host.worker.inputSkipped`) maps to `indeterminate`. An action that was not taken is not ended as a Work completion is: only a [cancellation](#a-cancellation-comes-first) keeps other actions from the incident, and recovery submits each again without the operator, which also finds the commit of a copy that was still on its way, in shared mode after a delay that [grows with every attempt](BPM-PLATFORM-SHARED-PERSISTENCE-AND-PROJECTION-PROPOSAL.md#claiming-work). The [failed-Process addendum](BPM-PLATFORM-FAILED-PROCESS-SPEC.md#public-contract) includes exact failed closure after response loss or restart; mismatched Process identity remains indeterminate. Product 2 never promotes absence or a terminal receipt to action success.

After a submission without a certain end, because its answer was lost, the server ended while it was under way or a recovery lease was handed over, the same refusals prove nothing about that earlier submission: the engine [remembers a bounded number of inputs](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#repeated-inputs), and one that committed and yielded since is judged as a new one. They then map to `outcomeUnknown` (2026-12-27), but for one that the instance itself decides. A Cancel of an incident that is refused so ends as `rejected` where the engine, asked after the refusal, says that the instance runs and no longer has that generation of the incident: a Cancel that was carried out would have ended the instance, and an earlier copy that is still on its way meets a generation that never comes back. It happens where a Retry of the same incident was carried out first. Where the instance answers without showing this, as one that ended, still has the incident or has one that cannot be presented, the Cancel ends as `outcomeUnknown`. Where it does not answer that question at all, likeliest while the Workers are coming back, nothing is decided: the action stays `indeterminate`, and the next attempt, by recovery or by the person who submits it again, sends the same command and asks again. That ends with the first attempt in which the instance answers both, at the latest when it has ended or was cancelled on its own page, since a command to an ended instance is refused without the question, or when an operator [releases the instance](#releasing-them). The page and every history then say that the Cancel cancelled nothing, mostly because the failure had ended in another way, and that **Cancel Process** on the page of the instance cancels it if it still runs. It is final for the action, which nothing submits again, and not for the step: while the step has an open incident, a new action with its own ID stays possible. That the step moved on never tells whose action moved it. A submission whose recovery attempt stopped waiting sends nothing from then on, but what it sent before may still take effect after `outcomeUnknown` was recorded ([rule](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#repeated-inputs)), also beside a new action. The submission of a user's own request has no such time, in the shared mode as well, where the recovery Worker may take the action over at once. No separate fact is stored about a first submission the chain had no room for, so an action whose first submission did nothing in this way and whose later one is refused ends as `outcomeUnknown` too, which is more careful than needed and never wrong.

## Durable action lifecycle and concurrency

Each action follows one closed lifecycle:

```text
reserved -> submitting -> committed
                      +-> rejected
                      +-> indeterminate
                      +-> outcomeUnknown
indeterminate -> submitting
indeterminate -> committed
```

Two servers may send one action, as after a recovery lease changed hands, so an answer can arrive after another sender recorded its own. A `committed` answer then still ends an `indeterminate` action, because it tells what happened; a refusal does not, because the other submission may have committed. An answer that knows less, `indeterminate` or `outcomeUnknown`, changes no end already recorded, and the sender gets that end. Only two different definite ends contradict each other, and a `committed` answer after `outcomeUnknown`, which stays final; both are integrity failures.

The reservation binds action ID, actor ID, exact interaction kind and content, hosting Process identity, and complete incident identity, its generation included, before any Product 1 call. Only a won `reserved` or reconciliation-owned `indeterminate` transition initiates a call, and only the call of a won `reserved` transition is a first submission; an action found `submitting` may have been sent. `submitting` after restart is retried only with the same content-bound command; a concurrent equivalent request in one running server never adds another live call. Local mode sends its open actions again once at every start, all at once and for at most ten seconds, also one that is only `reserved`: the server ended before it sent that one, and the page has said that the platform goes on sending it; a later answer is still recorded, and an action that cannot be reconciled, or whose row or identity cannot be read, goes to the operator log without stopping the start. No database transaction spans Product 1.

Equivalent retries return or reconcile the retained action. Another actor receives 403; changed content under the same action ID receives 409. Distinct action IDs are distinct explicit inputs. If authorized operators race Retry and Cancel, and the Retry is stored first or at the same moment, both reservations may cross Product 1, the Workflow orders the Updates, and Product 2 records each exact result. Product 2 makes no one-winner or one-call claim, and a Retry it took does not hold a later Cancel back. At most one semantic transition can commit from the incident state, as the graduated engine specifications already establish.

In shared mode the recovery Worker sends the actions, and an instance that does not answer [holds up those of no other one](../platform/apps/recovery-worker/README.md). Of one instance at most three Retries and Releases are under way without an answer; a further one is accepted, shown as open and sent once one of them has its answer. This is a bound on the inputs that one instance has unanswered and no order between the kinds: no stored action waits for one of another kind, and a cancellation is never held back. So one that is given later can overtake a Retry or Release that waits for its place, which then finds the instance ended.

### A cancellation comes first

Who cancels an instance wants its work to stop, so a Retry or a Release given after that is declined while the cancellation has no final result: 409 `cancelUnderway`, and nothing of the action is stored, sent or written to the audit (owner, 2027-01-02). Both cancellations count, that of the whole instance and Cancel Process on a failed step, since both end the hosting instance.

- **How long.** From the moment the cancellation is stored until it has an end: `committed`, `rejected` or `outcomeUnknown`. Mostly that is a moment: in local mode until the engine answers, with a shared database until a recovery Worker has sent the cancellation and stored the answer. While the engine or the instance does not answer it can take as long as that lasts.
- **Nobody has to push it.** With a shared database the recovery Workers go on with an open cancellation by themselves. In local mode nobody does before the server starts anew, so each Retry or Release that is declined for it also asks the engine for it again, without waiting for the answer. The declined action itself is not stored. Give it again in a moment if the instance still runs: in local mode that asks for the cancellation again each time, too.
- **One that never gets an end.** A cancellation that the recovery Workers gave up for good, as one of a kind that an older Worker could not read, holds nothing back. One whose stored record is damaged does: then give Cancel Process again, which is never declined and ends the instance.
- **Afterwards.** A cancellation that took effect leaves nothing to retry. After one that was rejected, and after one that the platform gave up as `outcomeUnknown`, a Retry or Release is taken again under a new action ID.
- **What it does not hold back.** Another cancellation of the same instance, every action on other instances, and a Retry or Release stored before the cancellation or in the same moment. Asking again for such an earlier action under its own ID is answered as always.

### Repeated repairs

A step that fails again after a Retry opens the next generation of its incident. Retry and Cancel are offered on every generation, without a limit on their number, and each action is reserved, recovered and recorded with the generation it was taken on (owner, 2026-12-27). Migration 0020 brings a shared database there with its records kept; a local data directory of an earlier release is refused, before any file in it is changed, with the message that asks for a new, empty one. Migration 0023 adds `outcomeUnknown` and changes no stored action: one that was open before it ends so once the engine refuses it.

An action never moves to another generation. One action ID names one generation, so a repeat of an earlier repair returns that repair's retained result, and the same ID with another generation receives 409. An action is checked, before anything is stored, against the incidents Product 2 reads at that moment, and receives 409 when they no longer hold its generation. Local mode asks the engine for them. Shared mode reads its projection, which may be [older](#how-old-a-list-is), so the check shows only what the projection held: a generation that is over can still pass it. Then, as when another operator or a repair ends the generation after the check, Product 1 refuses the command in the step that would have applied it, and Product 2 records a first submission as rejected. The newer failure stays open in both cases.

An answer lost after the engine committed is found again by sending the same content-bound command, also when later generations have opened since, for as long as the engine remembers the command ([repeated inputs](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#repeated-inputs)). When the engine no longer remembers it, the command is refused as one of a generation that is over, and the action ends as `outcomeUnknown`. A command that never reached the engine is judged against the state it then meets; when its generation is over it ends as `outcomeUnknown` too, since nothing tells it from the other. Only a Cancel whose instance [still runs](#action-contract) ends as `rejected`.

A repeated Retry calls the step's handler again under a new idempotency key, so a write outside the Process can happen again. The incident screen says so beside the Retry action from generation 2 on. When a refused or rejected action's incident is no longer current, the screen says that, and that a later failure is listed as a new generation. For an action whose outcome is unknown, the screen names its ID and generation and says that the engine's answer was lost and is no longer held, that the action may have taken effect, and that the operator should look at the step's current state; every audit view says the same. It is shown neither as rejected nor as successful.

## Platform audit

Operate owns a same-transaction audit outbox beside its action state. The audit foundation owns a separate append-only incident-action repository rather than widening the Work task event or `work_audit_events` schema. An entry is never changed. It is removed only together with its ended instance, when the days of that instance are over and deletion is on, and it leaves its mark: its number and the last day of deletion.

```ts
type IncidentAuditSubject = DeepReadonly<
  | { incidentId: PublicEffectIncidentId; actionKind: "retryIncident" | "cancelIncidentProcess" }
  | { heldStepId: PublicHeldStepId; actionKind: "releaseHeldStep" }
  | { actionKind: "cancelInstance" }
>;

type IncidentAuditEvent = DeepReadonly<{
  eventId: string;
  actorId: string;
  recordedAt: string;
  hostingProcessInstanceId: string;
  actionId: string;
  outcome: "reserved" | "committed" | "rejected" | "indeterminate" | "outcomeUnknown";
}> & IncidentAuditSubject;
```

Action transition and exact event snapshot commit in one `BEGIN IMMEDIATE` transaction. A globally unique `eventId` makes sink insertion idempotent and changed content under the same ID an integrity failure. Unique `(actionId, outcome)` prevents equivalent retries or repeated indeterminate reconciliation from adding another logical event, while a later terminal outcome remains distinct. In shared mode neither a server nor the recovery Worker waits for a delivery, as [for tasks](BPM-PLATFORM-HUMAN-WORK-SPEC.md#platform-audit): each event commits with its transition, and the `operate.incident-audit` family delivers it. In local mode the start and every action deliver the pending events once, after what they had to do, and every look at the audit does so first. A delivery that fails is told in the log and ends neither the start nor an action, only the look. While another program holds the history's file, each delivery waits five seconds for it, and with it the whole local server. A history file that is damaged, missing beside the other files, or held while the start opens it still ends the start. Authorization denial and pre-reservation conflict create no event.

An event that cannot be read ends the delivery there: it and all behind it stay pending in their order, and none is ever passed over. Until it can be read, a look at the audit in shared mode marks it `unreadable` and those behind it [`notCopied`](BPM-PLATFORM-HUMAN-WORK-SPEC.md#marks-and-completeness), and in local mode every look is refused, since it would lack events without a word. No action is held back by it in either mode, also not the one whose own request the event is: its row holds the whole binding, and its outcome is a later event with the same actor (the root's decision, 2026-12-31). Before, one such event kept back every later action, and a cancellation went out when it could be read, also at an instance that somebody had repaired meanwhile.

The strict public audit transport is:

```ts
type IncidentAuditRequest = DeepReadonly<{
  actorId?: string;
  hostingProcessInstanceId?: string;
  incidentProcessInstanceId?: string;
  incidentElementId?: string;
  incidentActivation?: number;
  incidentGeneration?: number;
  actionKind?: "retryIncident" | "cancelIncidentProcess" | "cancelInstance" | "releaseHeldStep";
  order?: "newestFirst";
  cursor?: string;
  limit?: number;
}>;

type IncidentAuditPage = DeepReadonly<{
  events: IncidentAuditEvent[];
  marks: HistoryMark<IncidentAuditEvent>[];
  completeness: HistoryCompleteness;
  nextCursor: string | null;
}>;
```

`HistoryMark` and `HistoryCompleteness` are those of the [Work audit](BPM-PLATFORM-HUMAN-WORK-SPEC.md#marks-and-completeness).

The four flattened `incidentProcessInstanceId`, `incidentElementId`, `incidentActivation`, and `incidentGeneration` fields are either all absent or all present and reconstruct one complete exact incident identity. Query keys are unique and emitted in the canonical order shown by the type. Actor, hosting Process, exact incident, and action kind are exact filters. The default limit is 50 and the maximum is 100. Results use a private, monotonically increasing insertion ordinal, ascending or, with `order` `newestFirst`, descending; a cursor resumes exclusively after the last returned ordinal in that order and is refused in the other one, so later insertion cannot duplicate or reorder an earlier page. The [rules of the two orders](BPM-PLATFORM-HUMAN-WORK-SPEC.md#audit-search) are those of the Work audit. The cursor is canonical `v1.` plus nonempty unpadded base64url and exposes no ordinal. `eventId` remains a globally unique opaque identity without public ordering. `recordedAt` is canonical UTC RFC 3339 with millisecond precision, `YYYY-MM-DDTHH:mm:ss.sssZ`. Unknown or duplicate keys, partial incident identity, malformed cursor, noncanonical integer, timestamp, or equivalent encoding are invalid.

Wall-clock insertion order is platform audit order, never semantic execution order. Audit contains no private locator, Workflow or Run identity, Task Queue, Event History, Activity attempt, retry count, stack trace, inferred cause, or transport payload.

## HTTP contract

The public routes are:

- `GET /api/v1/incidents` for one complete current authorized snapshot, with `?find=` for [the incidents and held steps in it that match](#finding-an-incident-or-a-held-step);
- `GET /api/v1/incidents/{processInstanceId}/{elementId}/{activation}/generations/{generation}` for one exact current incident;
- `PUT /api/v1/incident-actions/{actionId}` with one strict `IncidentActionRequest`;
- `GET /api/v1/incident-audit` with exact optional filters and cursor;
- `GET /api/v1/history-losses` for the [incomplete histories](#incomplete-histories), with the error codes of the audit route.
- `GET /api/v1/history-deletion` for the [deletion of ended instances](#deletion-of-ended-instances), with the codes `invalidRequest` (400), `methodNotAllowed` (405), `forbidden` (403) and `internalFailure` (500), and `PUT /api/v1/history-deletion/changes/{revision}` for a change of its setting, which adds `unsupportedMediaType` (415), `payloadTooLarge` (413, above 1,024 bytes), `conflict` (409) and `deletionNotAvailable` (409).
- `GET /api/v1/unknown-instances` for the [instances Temporal does not know](#instances-temporal-does-not-know), with the error codes of the audit route, and `PUT /api/v1/unknown-instances/releases/{releaseId}` for [their release](#releasing-them), which adds `unsupportedMediaType` (415), `payloadTooLarge` (413, above 262,144 bytes), `conflict` (409) and `engineUnanswered` (503).
- `GET /api/v1/engine-population` for [the engine of this environment](#the-engine-of-this-environment), with the error codes of the audit route.
- `GET /api/v1/instance-search` for the [instances without a record](#instances-without-a-record), with the error codes of the audit route.
- `GET /api/v1/stopped-instances` for the [instances that stopped without an end](#an-instance-that-stopped-without-an-end), the ones noticed last first and with `?cursor=` the ones before them, with the error codes of the audit route.
- `GET /api/v1/failing-instances` for the [steps the engine fails to carry out](#steps-the-engine-fails-to-carry-out), with the codes `invalidRequest` (400), `methodNotAllowed` (405), `forbidden` (403), `internalFailure` (500) and `engineUnanswered` (503, with `Retry-After`) where the engine, which alone knows them, does not tell them.

List, detail, audit pages, committed, rejected, and `outcomeUnknown` results use HTTP 200. Indeterminate uses 202. Authorization denial is 403, an incident that is [certainly gone](#one-entry-without-the-list) is 404, as is the cancellation of an instance the platform does not hold, one whose instance was [deleted](#deletion-of-ended-instances) is 410 `instanceDeleted`, as is an action on it, changed action content or a requested interaction that its instance certainly does not publish is 409, and an unavailable snapshot, or an entry of which nobody can tell, is 503 `incidentSnapshotUnavailable`. A look at the audit is 503 `operatorNeeded` in local mode while an event that cannot be read waits for its delivery, and in both modes where nobody can tell [which record is right](BPM-PLATFORM-HUMAN-WORK-SPEC.md#marks-and-completeness), which does not pass by itself. Single damaged entries, and in shared mode those that are not delivered two seconds after the look began, are marked instead. The log says why. Bodies reject missing, extra, duplicate, malformed, noncanonical, wrong-generation, cross-Process, and mismatched nested identity fields.

The single public error catalog gains `incidentSnapshotUnavailable`; existing codes and envelopes stay byte-identical. The exact route-owned unions are:

```ts
type IncidentListApiErrorCode =
  | "invalidRequest"
  | "methodNotAllowed"
  | "forbidden"
  | "incidentSnapshotUnavailable"
  | "internalFailure";

type IncidentDetailApiErrorCode =
  | IncidentListApiErrorCode
  | "notFound"
  | "instanceDeleted";

type IncidentActionApiErrorCode =
  | "invalidRequest"
  | "methodNotAllowed"
  | "unsupportedMediaType"
  | "payloadTooLarge"
  | "conflict"
  | "cancelUnderway"
  | "forbidden"
  | "notFound"
  | "instanceDeleted"
  | "incidentSnapshotUnavailable"
  | "internalFailure";

type IncidentAuditApiErrorCode =
  | "invalidRequest"
  | "methodNotAllowed"
  | "forbidden"
  | "operatorNeeded"
  | "internalFailure";
```

Snapshot list accepts only its list union, detail adds only `notFound` and `instanceDeleted`, action accepts only its action union, and audit accepts only its audit union. Error bodies use the existing generic `PublicApiErrorResponse<Code>`. The new `incidentSnapshotUnavailable` code has route-owned messages: the list answers `The current incident snapshot is unavailable.`, and the detail and an action answer `Whether this incident or held step is still current is not known at the moment. Try again in a moment.`, or say that the entry was not found or that its instance is [not taken up yet](#one-entry-without-the-list), and when to try again. A client goes by the code and shows the sentence as it is, whichever it is (corrected 2026-12-31: the page took only the sentence of the list and reported a broken contract for the others). Existing codes retain their current canonical messages. GET routes have no request body and therefore do not claim unsupported-media or payload-too-large failures. Action bodies retain the 4,096-byte limit used by existing platform mutations. HTTP 404 is of the detail and of the [cancellation of an instance](#cancelling-an-instance) alone. An unseen action whose exact interaction is no longer published returns 409; if its required fresh snapshot is incomplete it returns 503 `incidentSnapshotUnavailable` and reserves nothing.

## Operations workspace

The primary navigation label `Process instances` becomes `Operations`. Its content owns three React Aria tabs: Process instances, Incidents, and Audit. The existing M2 search remains the Process instances tab without changing its API or semantics.

The Incidents tab opens on the responsive collection. A row contains Process ID, Process-instance ID, step, activation, generation, and available action labels, but no mutation control. While the list holds an incident of a Script, a further column says why each step stopped. Selecting it replaces the collection with a full-width detail. Overview shows exact public identity, effect descriptor, how many input values the step was given, for a Script why it stopped and what a Retry does, and currently published actions. Diagram uses the existing definition presentation route and highlights the exact effect element. Audit shows retained platform action facts for that incident. Back returns focus to the exact row when present or the collection heading otherwise.

The top-level Audit tab is a paged platform-event collection, not an incident-state view. It shows Recorded at, actor, hosting Process instance, complete incident occurrence, action kind, and outcome; it offers the exact audit request filters, loading, empty, error, and next-page states. Its copy states that rows record platform actions and do not prove that an incident is currently open. Applying filters moves focus to the results heading or empty/error status. Paging appends in insertion order and moves focus to the first newly appended row; if no row is added, focus moves to the collection status. It reuses the shared responsive collection/card contract with no horizontal scrolling at the two governed desktop widths.

Retry is the primary action. Cancel uses the shared destructive button and an explicit React Aria confirmation dialog stating that the instance and every instance it called end for good, that work under way outside hears of it within about a minute, may still finish and has its answer dropped, that Signals already thrown are still delivered, and that nothing is compensated or rolled back while stored data stays. Opening the dialog initially focuses its non-destructive `Keep Process running` action; Escape or dismissal returns focus to Cancel. Confirming Cancel or submitting Retry synchronously mints and retains one action ID and exact request before transport. Pending and indeterminate retries resubmit that same action ID and request. A later new user intent mints a new ID only after the earlier action reached a terminal result or was refused, and the interaction is still freshly published. An action is refused when its first submission is answered with 400, 403, 405, 409, 413 or 415, or with 503 `incidentSnapshotUnavailable`: this submission has then sent nothing new, although 403 and 409 can name an ID that is already bound. A second submission while the first is on its way shares its answer. Every other error, and every error answer to a repeat, leaves the action uncertain, because it does not prove what became of an earlier submission.

Pending and indeterminate state stays in detail and focuses its explicit status region. That region stands above the tabs, with the exact resubmission of an uncertain action, so that no tab hides either. Of an action that is recorded and undecided the page says that the platform goes on sending it by itself, and of a Retry or Release also that others of the instance may go first and that Cancel Process does not wait for it. This tells what happens and sets no order. An ordinary semantic rejection stays in detail and focuses its status only while a fresh snapshot still publishes that exact incident; otherwise it uses the retained-action disposition below. A `processClosed` rejection replaces the current detail with a focused persistent retained-action status explicitly labelled rejected and no longer current, removes current-interaction controls, and offers return to the incident collection. A refused action releases the detail and shows at once the server's reason and what the operator can do; new actions stay withheld, and the current interactions are shown as being checked, until the incident has been read afresh, as after an ordinary rejection. A committed Retry or Cancel returns to the incident collection heading, announces the exact action and committed result, refreshes the current snapshot, and leaves no stale detail labelled current.

The shared DataTable collection/card pattern must remain one semantic DOM with no horizontal page or row scrolling at 1280 and 1600 CSS pixels. No right inspector is introduced. Product 2 Playwright evidence remains path-scoped and outside `verify.sh` and every Product 1 semantic feedback loop.

## Temporal hosting and refinement preflight

No new semantic transition, wait, timer, effect, cancellation rule, or terminal state is selected. Durable ingress reuses the existing content-bound Retry and Cancel Workflow Updates; cancellation still completes the Workflow normally with the typed cancelled receipt. The new Query is read-only and returns the current committed incident projection, not Event History or a trace prefix.

The refinement relation is exact: for each addressed nonterminal Workflow, the Query result equals the current stable semantic state's `openIncidents` paired with only the same state's matching Retry and Cancel `enabledInteractions`; an action result equals the existing content-bound Update resolution for the exact published interaction and Process identity. Query execution neither changes state nor creates a semantic input.

Delivery and restart risk lies in the Product 2 action/result boundary. Reservation occurs before submission, every retry uses the same content-bound command, and possibly transmitted work never becomes a different dispatchable action. Ordering of distinct action IDs remains the existing Workflow Update order. Actor authorization and durable storage add no semantic input until the exact Update call. Replay must remain green because the Query handler is deterministic over Workflow state and adds no nondeterministic source.

The smallest executable witness starts two Product 2-confirmed instances through the real server. Both reach one current generation-1 incident. An authorized operator retries the first through response loss and server restart, observes one committed retry, retries the step's second failure as generation 2, observes later successful Process completion, and cancels the second across Worker replacement, observes a committed Cancel and exact cancelled receipt, and replays both histories. A native Temporal cancellation mutation, trace-derived snapshot mutation, configured Schedule-base locator substitution, action-content substitution, and cancelled-receipt-as-action-success mutation must each fail.

## Required evidence

1. Direct, Timer Schedule, and Message Start registrations retain their exact locator and remain separately addressable; replacing a Schedule execution locator with its configured base fails. A fully acknowledged pre-M4 registration is bootstrapped, a partial bootstrap failure converges after restart, and identity or locator drift fails startup.
2. The dedicated Query returns current incident and interaction bytes from one committed state; trace use, missing or duplicate interactions, reordered Cancel-before-Retry, cross-incident identity, and Stage 1 Cancel synthesis fail; an incident of a step with input values tells their number and none of them.
3. The aggregate distinguishes active zero-incident, active incident, closed, unknown, unavailable, unreadable, recovered indeterminate, and both configured ceilings; an unresolved registration is told beside the incidents of the others.
4. Unauthorized list, detail, action, and audit requests perform zero engine calls and zero writes; the exact configured group grants all four surfaces without changing M3 task authorization.
5. Wrong generation, element-only matching, mismatched nested effect identity, generic cancellation without the published Cancel interaction, extra fields, and changed action content fail before an engine call.
6. Response loss and restart converge on the same action ID and exact result. `processUnknown` remains indeterminate; `processClosed` preserves the exact status of a first submission as rejected, or as `processStopped` when the instance has no BPMN end, ends an earlier uncertain one as `outcomeUnknown`, and is never promoted to committed.
7. Independent equivalent requests make one live Product 1 call. Distinct concurrent Retry and Cancel requests may make two calls, and independently captured engine results prove no more than one semantic commit without platform priority.
8. Action and outbox transaction, sink insert, and acknowledgement crash points converge to one exact event per `(actionId, outcome)`; changed event content is integrity failure and both stores are inspected independently.
9. Recursive public JSON, browser state, audit, and captured logs exclude locator, Workflow ID, Run ID, Task Queue, history, Activity attempt, retry count, cause, exception, stack trace, and transport command payload.
10. Component and two-width functional Playwright evidence proves Operations tabs, top-level paged audit filters, collection-to-detail focus, confirmation dismissal, pending/indeterminate/rejected status focus, retained action identity, committed return and announcement, exact diagram highlight, and no horizontal overflow.
11. The real M4 showcase proves current incident discovery, exact Retry and Cancel through Product 2, server and Worker replacement, terminal outcomes, history mutations, and replay while Playwright remains isolated from Product 1 development gates.

The rule-to-evidence matrix is:

| Rule | Separating executable failure |
|---|---|
| Exact private address | Substitute the configured Schedule Workflow base for its stored execution locator; the incident must not be queried or commanded at another host |
| Current publication only | Leave a historical incident in trace after Retry but remove it from current state; Product 2 must show no incident and must never query trace |
| Interaction authority | Remove, duplicate, reorder, or cross-bind one interaction; strict Product 1 projection must fail instead of repairing it |
| Incomplete aggregation | Make one nonclosed registration unknown, unavailable or unreadable; losing the other incidents, or returning them without the note, is a defect |
| Authorization before observation | Use an actor outside the configured group; any Query, mutation, action row, outbox row, or audit row is a defect |
| Content-bound recovery | Lose the first response after possible submission, restart, and retry with equal and changed content; only equal content may reconcile the same command |
| No platform priority among stored actions | Race distinct Retry and Cancel IDs, the Retry stored first, and capture both Product 1 results; a platform one-winner slot or two committed semantic outcomes is a defect |
| A cancellation comes first | Give a Retry and a Release while a cancellation of the instance is `reserved`, `submitting` or `indeterminate`; anything but 409 `cancelUnderway`, a stored row or an engine call is a defect, and so is the same answer after the cancellation has its end, for another instance, for another cancellation, or for one that was given up for good. In local mode the declined action sends the open cancellation once more, and nothing of itself |
| Honest terminal classification | Return a matching cancelled receipt without a retained Update result; classifying the action committed is a defect |
| Audit durability | Stop after action commit, sink insert, and before acknowledgement; replay must converge without a missing or duplicate logical event |
| Private-fact exclusion | Plant each forbidden host or diagnostic field recursively in contracts, UI models, audit, and configured logging sinks |

## Required, optional, and excluded functionality

Required:

- one dedicated current-incident Product 1 Query and cohesive engine operation over the existing opaque locator;
- complete confirmed registration delivery to Operate and current aggregation that tells what it lacks;
- the exact incident of any generation and engine-published Retry/Cancel interactions;
- the [cancellation of a running instance](#cancelling-an-instance) on its own page;
- configured operator-group authorization, durable content-bound actions, and incident-action audit;
- Operations tabs, responsive collection, full-width detail, diagram highlight, confirmation, and live browser evidence.

Optional:

- manual refresh in addition to ordinary bounded refetch.

Excluded:

- Event History or diagnostic trace as a Product 2 fact source;
- cached or persisted incident rows as current authority;
- cause, exception, stack, retry count, Activity attempt, host retry, raw engine identity, or private locator exposure;
- platform-created occurrence identity, Cancel interaction, action priority other than that [a cancellation comes first](#a-cancellation-comes-first), semantic result, or success from absence;
- [repeating several incidents at once](#many-incidents-after-an-outage), cancelling several instances at once, ending one called instance alone, nested-scope selection, compensation, variable repair, token movement, job editing, or incident migration;
- authentication providers, tenancy, production security, external starts, M5 history/mining, and Temporal operator-console replacement.

## Versioning and implementation boundary

This specification adds one Product 1 public observation through a production Workflow Query and exact incident projection while leaving semantic state, interactions, Updates, receipts, Lean, CIB relationships, checked graph, and IL unchanged.

The Workflow Query is deterministic and read-only over already replayed state. It adds no command, marker, timer, side effect, or history event and selects no Workflow patch or Build ID policy. Stage 1, Stage 2, and nonincident histories replay under the resulting bundle, with exact pre-change histories retained as compatibility evidence. A history-producing branch or version marker reopens this specification.

The rest of this paragraph states the rule of the change that introduced incident operations; how a local data directory reaches a later epoch stands with that epoch ([repeated repairs](#repeated-repairs), [held steps](#held-steps)). The platform remains pre-release. Operate raises its exact SQLite schema epoch from 1 to 2 for private locator/classification plus incident actions and outbox. An epoch-1, unknown, partially upgraded, or structurally divergent Operate store is rejected with the existing reset-required policy; there is no migration, mixed-version reader, or rollback promise. After an approved reset, the startup bootstrap repopulates all confirmed registrations from the unchanged Definitions store, while pre-reset Product 2 actions and audit-outbox rows are intentionally not retained. The separate incident-audit database starts at its own exact epoch 1; the existing Work audit database, `work_audit_events` schema, and bytes remain unchanged. Within one supported epoch, equivalent action replay, submitting/indeterminate reconciliation, and outbox delivery use retained exact content as specified above. Retained production-data compatibility requires a future migration proposal before release.

No new dependency was selected. Existing React Aria, TanStack Query/Table, SQLite, Temporal client, and bpmn-js boundaries are sufficient.

## Reopen conditions

Stop and return to the owner if the dedicated Query cannot be implemented without reading trace/history, if a confirmed producer cannot retain its exact locator, if exact action retry cannot distinguish retained result from unknown delivery, if the platform must invent Retry/Cancel eligibility or ordering, if authorization requires an authentication provider or tenant model, if a future profile introduces another incident generation/effect shape/action set, or if implementation requires a new semantic transition, Lean rule, CIB mapping, BPMN source/checked/IL change, native Temporal cancellation, or M5 transition history.

## Independent cold-review receipt

| Stage | Review target | Isolation | Verdict | Correction audit |
|---|---|---|---|---|
| Proposal | `c3bcd44` | `fork-turns-none` | `approve-with-required-edits` | `fe0e639` |
| Semantic checkpoint | `6e2827b0ade639d5fc58d9be1b69b036d4bde941` | `fork-turns-none` | `approve-with-required-edits` | `c9415167631653c58f15cc6b620354bb989f1a79` |
| Closure | `f55c427d628b0052936969762c93084679832540` | `fork-turns-none` | `approve-with-required-edits` | `914950eb59470b21f44e098145133b41092cdae2` |

Context-cold review of `c3bcd44` required three bounded correction groups. Warm audits of `f66c174` and final correction target `fe0e639` closed them without changing the selected account. The owner approved all nine selected decisions on 2026-08-14. Context-cold checkpoint review of `6e2827b` required one correction to keep the private Workflow-address mint and decoder outside the public engine API; warm audit approved `c941516`. Context-cold closure review of `f55c427` required fail-closed binary review-packet inventory, one shared duplicate-key-safe Product 2 JSON boundary, exact-detail currentness before incident actions mount, and corrected Operations information architecture. Warm audit approved `914950e` with no change to the selected contract, exclusions, or evidence strategy.
