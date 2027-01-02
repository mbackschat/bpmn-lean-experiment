# BPM platform human-work specification

## Status

**Implemented, closure-reviewed, evidence-closed, and graduated for M3.** Product 2 provides the bounded M3 human-work contract over confirmed starts, exact current User Tasks, fake-actor authorization, claims, typed completion, platform audit, HTTP, and the React inbox. The complete repository gate, aggregate Work checkpoint, live Temporal witness, and Chromium acceptance are green at the reviewed closure boundary. The graduated M6 [structured Human Work specification](BPM-PLATFORM-STRUCTURED-HUMAN-WORK-SPEC.md) extends only the definition-bound catalog, task presentation, form-validation, and completion-request arms while retaining this specification's authorization, reservation, retry, outcome, and audit lifecycles.

The implemented [shared-persistence addendum](BPM-PLATFORM-SHARED-PERSISTENCE-AND-PROJECTION-PROPOSAL.md) preserves those lifecycles in PostgreSQL. A shared inbox read takes [one page](#pages-of-the-list) of the stored open tasks over an index in their order, however many instances are open, with freshness headers and no request-time fleet Query. Every previously unseen detail or mutation still performs one exact instance-scoped current-task read before Work state changes, while retained exact-action retries retain their existing precedence. Work audit delivery moves to its independently leased background family. The SQLite, startup, and per-request aggregation passages below describe local mode only, unless they name shared mode.

## Independent cold-review receipt

| Stage | Review target | Isolation | Verdict | Correction audit |
|---|---|---|---|---|
| Proposal | `7444ce3` | `fork-turns-none` | `approve-with-required-edits` | `3b748e2` |
| Semantic checkpoint | `fa53bf9` | `fork-turns-none` | `approve-with-required-edits` | `1626d53` |
| Closure | `c72a3bb` | `fork-turns-none` | `approve-with-required-edits` | `23892a5` |

## Product question

What is the smallest complete Product 2 contract that lets a person find assigned User Tasks, claim one, render its typed input, complete the exact engine occurrence, and see a durable actor audit without turning platform state into BPMN meaning?

The contract is **one atomic human-work contract rather than a temporary read-only API**. Claim identity, typed input, completion recovery, and audit are jointly visible to adopters and agree within the same public contract.

## Selected account

A work item means one currently open User Task obtained from the engine's committed public observation for one Process instance confirmed by Product 2. The engine owns the task occurrence, name, active state, optional assignment/form metadata, input variables, and completion outcome. Product 2 owns cross-instance discovery, actor resolution, claim state, authorization, completion intent recovery, wall-clock audit, HTTP, and UI.

The M3 producer set is the same confirmed-start set as [Process-instance search](BPM-PLATFORM-PROCESS-INSTANCE-SEARCH-SPEC.md#selected-account): direct exact-version start, a one-shot Schedule that reached `started`, and a Message Start publication that reached `accepted`. Instances started outside Product 2 remain absent. Inbox absence is never evidence that no other engine Process or User Task exists.

Definitions owns one durable confirmed-start publication lifecycle containing the exact public instance and private locator. Direct start first asks Product 1 to prepare an immutable start intent, which compiles and admits the stored bytes, returns the canonical locator plus a versioned intent marker, and starts nothing. Preparation also requires the engine's registration of the version: without it the start is `rejected` as `definition-not-deployed` with nothing stored, so a new start succeeds once the version is registered, while a start already in `starting` may never be dispatched again. A version the engine now compiles to another program than the registered one is `rejected` in the same way, as `host.deployment.programChanged`; it needs a new version of the document. The domain-separated v1 marker hashes the exact Workflow type, private Workflow address, Task Queue, `REJECT_DUPLICATE` reuse policy, `FAIL` conflict policy, absent Workflow retry policy, complete Start Process stimulus, and complete Semantic Process program snapshot. Definitions persists the derived Process identity, exact definition binding, canonical locator, and marker, then moves the row to `starting` before asking Product 1 to start that exact prepared intent. Product 1 reconstructs the same snapshots, rejects marker drift before any SDK call, passes those snapshots unchanged as the Workflow arguments, and retains the marker in private Memo key `bpmnLeanDirectStartIntentSha256`. Product 1 gains a handle-free describe operation that compares the Memo marker, Workflow type, and Task Queue and reads the retained start's own verdict from its chain, since a chain that retains the intent may not have committed its start yet ([#141](https://github.com/mbackschat/bpmn-lean-experiment/issues/141)). Once the start call may have been transmitted, the lifecycle never dispatches again: a matching description, which answers only a committed start, confirms the start; a divergent description ends the row as [`addressTaken`](#a-start-repeated-after-the-database-was-restored); a retained start that ended without committing (`notCommitted`) is integrity failure; and a missing, still undecided (`pending`) or unavailable description stays nonpublic indeterminate and remains describe-only retryable. Schedule and Message reuse their existing pre-host durable lifecycle and confirm publication only from `started` or `accepted`.

Each confirmed publication starts with independent `operatePending` and `workPending` delivery markers. The server composition supplies idempotent Operate and Work subscribers, but it does not fan out directly from a producer call. Definitions persists confirmation before invoking either subscriber, marks each delivery separately after that subscriber succeeds, and reconciles every pending marker plus every direct-start indeterminate record on startup and producer retry. Direct start returns HTTP success only after confirmation exists and both subscribers have acknowledged. A crash after host acceptance, after confirmation, or after either subscriber therefore converges after restart without another start, and the durable confirmed Definitions publication set is the independent oracle for exact equality of the Operate and Work confirmed-start sets.

The direct-start lifecycle is closed:

| Stored state | Allowed work | Next state | Public start result |
|---|---|---|---|
| no row | prepare only | rejected preparation leaves no row; admitted preparation reserves `reserved` | existing 422 rejection or no result yet |
| `reserved` | make the start ready and send nothing: after a restart from the retained artifacts and the version's registered deployment, which an interactive start has done before it reserved the row; then one compare-and-set to `starting`, whose winner invokes the exact retained prepared start | a failed reading stays `reserved`; `starting`, then `confirmed`, `indeterminate`, or `integrityFailure`; a start only the deployment keeps back (the version is not registered, what it needs is not served or, as `host.requestLoop`, waits for engine support, its source is over the byte limit or fails in this release's parser) stays `reserved` too; an artifact fault, another intent or a version the engine refuses for itself is `integrityFailure` at once | 503 `startUndecided` where a reading failed for the moment; 503 `operatorNeeded` where the deployment keeps the start back, or the engine has no population or lost the record that names the version's deployment; if another request or recovery sent the start meanwhile, its outcome instead |
| `starting` after the dispatch right is won | never dispatch again; describe after any thrown or interrupted call, and for a request that waited five seconds for the winner | `confirmed`, `indeterminate`, `integrityFailure` or `addressTaken`; an open answer to a request that is not the winner leaves it `starting` | 422 `refused` where the engine refused the start; 503 `startUndecided`, or `startFailing` where the description is failing |
| `indeterminate` | describe only | matching becomes `confirmed`; missing, pending, failing or unavailable stays `indeterminate`; notCommitted becomes `integrityFailure`; divergent becomes `addressTaken` | 503 `startUndecided` while unresolved, or `startFailing` where the description is failing; 422 `refused` for notCommitted; 409 `conflict` for divergent |
| `confirmed` with pending subscriber markers | invoke only the missing idempotent subscriber | `confirmed` with each acknowledgement retained | existing 500 `internalFailure` until both acknowledge |
| `confirmed` with both acknowledgements | no host or subscriber call | stable | existing 201 start response; 200 with the same body for a repeat |
| `integrityFailure` | describe only, for each request | matching becomes `confirmed`, also for other start data that the engine retained at this address; divergent becomes `addressTaken` for a request with the stored start data; anything else is stable | 200 for matching; 409 `conflict` for divergent; 503 `startFailing` or `startUndecided` for an open answer; 409 `conflict` where the engine holds nothing and the start data are others than the stored ones; otherwise 422 `refused`, without a reason where the engine holds nothing any more |
| `addressTaken` | describe only, for each request | matching, for the start data that began the instance, becomes `confirmed`; anything else is stable | 200 for matching; 503 `startFailing` or `startUndecided` for an open answer; 422 `refused` for notCommitted; otherwise 409 `conflict` |

A crash while still `reserved` is safe to dispatch once after restart because no process won the dispatch right. The start is the first request the winner makes of the engine, so a reading that fails cannot pass for a start that may have been sent. Once a process wins `reserved -> starting`, every retry and restart is describe-only, including a crash before the SDK call, which may therefore leave a nonpublic indeterminate row rather than risk duplicate dispatch. A request that loses that compare-and-set, or finds a `starting` row, waits up to five seconds for the winner's outcome. A row that is still `starting` then may have lost its winner, so the request asks the engine about the start, in local and shared mode alike, and sends nothing. It stores only what the engine tells for good: `confirmed`, `integrityFailure` or `addressTaken`, which the winner or the recovery Worker would store as well, and each of them changes the row only by a compare-and-set. Any other answer leaves the row to its winner, because a description answers `missing` while the winner's start is in flight, and the start is told as undecided. The recovery Worker lists a row from its reservation on, so on a busy database it may win against the very request that reserved the row; that request then answers with the instance that recovery started. Every transition and every acknowledgement compares the whole stored start with the one that was judged or delivered; a row that holds another start is not changed, and the request or pass fails with an integrity failure. A preparation rejection happens before reservation; any rejection or constructor failure after an admitted marker ends the row as `integrityFailure`, also where [the engine refused the start](#a-start-that-the-engine-refused). Definitions table access and startup reconciliation occur before route construction. Startup of the local platform lists the open rows by identity alone and reads each one inside its own recovery: a start it cannot recover, or whose row or identity it cannot even read, is reported by itself, stays as it is stored, and stops neither the platform nor another row. Nothing asks for such a start again while the same local server runs, also when the row is sound and only the deployment kept it back for the moment: the next start of the server or the same request is its next attempt, whereas the shared worker asks again after a growing delay. A `confirmed` row that cannot be read is treated alike, since the row was damaged after its confirmation and no later start would read it either. If a subscriber refuses the pending delivery of a confirmed publication that can be read, server composition fails rather than serving a known incomplete confirmed set.

The caller names every direct start: `PUT /api/v1/definitions/{processId}/versions/{version}/starts/{startId}` with the canonical start command as its body. `startId` is caller-owned, nonempty, well-formed Unicode of at most 1,024 UTF-8 bytes, encoded as one URI segment, other than `.` and `..`, which a URL drops, and unique within the definition version. The Process identity is derived from the process, the version and the `startId`, as 122 bits of a SHA-256 digest in the layout of a UUID of version 8 ([RFC 9562](https://www.rfc-editor.org/rfc/rfc9562#section-5.8)), which no other producer's identity has, so one start has one row and one Workflow ID however often it is sent. It is derived without the platform's database, so a `startId` must be unique for the engine's population: a platform whose data was lost or restored, or a second one on the same population, meets the instances of earlier starts with the same process, version and `startId`.

A request reads the row of that identity before it prepares anything, so the platform's row answers a repeat and not the host: a `confirmed` start returns the same instance also after the instance ended, was cancelled or was deleted from the host after its retention time.

- 201: this request sent the start. 200: an earlier request of the same identity sent it, or recovery did. The answer of a started instance has `contentCompared`, which is `true` where the start data of the request was compared with that of the instance. It is `false` only where the platform found an instance under this identity and does not know its start data. The identity is unique for the engine's population for good, so this is the caller's own earlier start; a caller who used the `startId` for other start data as well compares the instance ID with its own records, since the variables do not tell the business key.
- 409 `conflict`: the identity already belongs to another start, and nothing is started. The message says so, and says where it is known that the other start was made when the version number held [another definition](#a-start-repeated-after-the-database-was-restored). It tells whoever repeats their own start to send its original details, since the other one may also be another person's, and to take a new `startId` only for another instance, since a new one for the same order would begin a second instance. Where [the engine refused](#a-start-that-the-engine-refused) the other start, the message says that instead, and that corrected details need a new `startId`: the original ones are refused for ever, and nothing runs that a new one could double.
- 409 `conflict` for another person: a start belongs to who asked for it, so the same `startId` sent by somebody else is refused, also with the same details. The message says that another person used the identity and names nobody, and it says nothing about whether the details were the same. It says that the start stays as it is, and that whoever made it under another name gives the operations group the ID: whoever signs in under a new name meets their own start here and can't reach it by repeating. The web page adds the start ID and gives no advice to send the start again, which would bring the same answer. A program that repeats its starts has to do so under the same user. A start of which [nobody knows who made it](BPM-PLATFORM-PROCESS-INSTANCE-SEARCH-SPEC.md#who-started-an-instance) is compared by its details alone.
- 410 `instanceDeleted`: this start once gave an instance, which ended, and whose data was [deleted](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#deletion-of-ended-instances) once the days of its version were over. Nothing is started, whoever asks and with whatever details, since those of the first start are deleted too. The message names the day of the deletion in UTC and the days, and says that another instance needs a new `startId`. No release can delete an instance yet.
- 422 `rejected`: the start was not given to the engine and nothing was stored, so the same identity may be sent again.
- 422 `refused`: [the engine took the start and refused it](#a-start-that-the-engine-refused). Nothing runs, and the identity is used up.
- 503 `startUndecided`: the outcome cannot be confirmed yet, and the instance may already exist. A start that got no answer [within 24 seconds](../platform/apps/server/README.md#running-the-server) is told the same, since it goes on in the server. Wait, for which `Retry-After` says five seconds, and then repeat the PUT to exactly the same URL with the same body: that cannot create a second instance, and it asks the engine again. Another version or another `startId` can create one. It is a 503 and no 202 with a link, because every 2xx answer of this route carries an instance, and there is no resource to ask for the result but the same PUT. The page repeats the request three times by itself; after that it says that the outcome is unknown, not that the start failed. The answer can stay: [what to do then](#a-start-whose-outcome-stays-open).
- 503 `operatorNeeded`, without `Retry-After`: this request began no instance, and none begins before whoever runs the platform acts, since the engine has no population, lost the record that names the version's deployment, or is kept by the settings from what the version needs. The message says which, and what is known of the start after the failure, for which the platform asks the engine for the instance's address, which takes no population, and then reads the row again. One that is stored and unsent is sent once the engine takes it, by recovery, in local mode by the server's rounds, or by the same request, so another `startId` would give a second instance; where the population has ended it is never sent. [What else a kept start means](#a-start-that-is-kept-until-the-engine-takes-it) is below. Without a row, and where the engine knows no instance at the address, the message says that neither knows a start with this ID, and to use the same ID for any repeat, since another request may be storing it at that moment. It does not say that nothing ever ran: an instance that ended and that Temporal has deleted is unknown too, [after the database was restored](#a-start-repeated-after-the-database-was-restored). In every other case the message says only that this request stored and started nothing and that an earlier one with the same `startId` may have, as after a restored database. The page shows that message alone, and starting there again with the same version, business key and values is the same request. A version whose needs are not served, or that is not registered, is a 422 `rejected` instead as long as nothing is stored. A limit: an engine that stands for another reason, such as a call that Temporal refuses, still names the deployment, so the start is stored and sent. If its first step waits for a Message or a Signal or sends a Signal, it is not confirmed: the request is a 500 when its time is up and a repeat a 503 `startUndecided`, whose `Retry-After` helps nobody before somebody acts. The engine's answer to a start does not say why it is not confirmed; Operations tells that the engine stands.
- 500 `internalFailure`: a failure of the server, such as damaged data, for which a repeat does not help, or a database that failed, for which it does. The outcome may be open here too, so repeat the same request, and use a new `startId` only [where the instance never ran](#a-start-whose-outcome-stays-open).
- 503 `startFailing`: the engine has the start and [failed at least five times in a row](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#steps-the-engine-fails-to-carry-out) to carry it on. The outcome is open, and the engine keeps trying by itself, so a new `startId` would give a second instance; the same request again asks for the same start. The page says so, and that the operations group should be told. Ending the instance in Temporal is no way out: unless its start had committed already, it then stays open for good, with 503 `startUndecided` as its answer.

A start with another `startId` is another instance, also with equal start data. The web page therefore [keeps the `startId` of a start without an answer over a reload](BPM-PLATFORM-UI-DESIGN-SPEC.md#requests-without-an-answer-and-second-presses). A further click on the button starts one more instance with the same values, and [the second click of a quick pair starts none](BPM-PLATFORM-UI-DESIGN-SPEC.md#requests-without-an-answer-and-second-presses).

### A start that is kept until the engine takes it

A direct start or a Message start that is stored and was not sent goes out by itself once the engine takes it, however long that lasts: also days later, when nobody expects it any more. This holds in both modes, in shared mode by the recovery Workers and in local mode by the server's rounds, and may take five minutes more in both.

- **Nobody can take it back.** No request withdraws a stored start. Whoever no longer wants the instance has to watch for it and cancel it once it runs.
- **Kept starts go out together, not in the order in which they were asked for.** Where the order matters, begin the later ones only after the earlier ones run.

### A start that the engine refused

The engine carries a new instance on to where it first waits before it answers the start. Where the instance would hold more than [the engine takes](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#workflow-chain-capacity), or one of these first steps fails, such as a loop whose number of runs is computed as less than zero, the start commits nothing: no instance runs, and none ever ran under this identity. The answer is 422 with `status: "refused"` and a `refusal`:

- `outcome` and `code` are the engine's own words, for whoever maintains the model. What a code quotes of a value is cut off.
- `reason` is one of the [reasons of a refused completion](#completion-lifecycle) that speak of no task: `valueTooLarge`, `resultNotStorable`, `tooMuchData`, `tooMuchForScript`, `tooManySteps`, `tooManyTimers`, `keyMissing`, `keyEmpty` or `keyNotText`. Without one, the model cannot take what the start brought.
- `refusal` is `null` where the reason is no longer known.

The engine keeps the verdict, and the platform does not store it. A repeat is therefore told the same until Temporal removes the ended Workflow after its retention period, and from then on that the start was refused, for a reason that is no longer known. It never starts anything, so a further attempt needs a new `startId`. The page says what to change, and takes a new `startId` by itself for the next start, also for the same values.

### A start whose outcome stays open

503 `startUndecided` stays where the engine holds nothing at the address of a start that was marked as sent: because the server stopped just before it sent the start, or because Temporal has deleted the ended instance since. Nothing tells the two apart, so the start is not sent again. Operations is no proof that an instance never ran, since it lists confirmed starts only. The page therefore names the `startId` in every answer that leaves the outcome open and advises no new start, and [the server's guide](../platform/apps/server/README.md#a-start-whose-outcome-stays-unknown) leads an operator from the `startId` to the instance in Temporal and says when a new `startId` is safe. No public answer names an identity of Temporal.

### A start repeated after the database was restored

A platform whose database lacks a start may still meet its instance in the engine. The same request finds it again: 201 for the first repeat, which stores the start anew, and no second instance. This holds as long as Temporal still keeps the first instance: once it has removed an ended one after its retention period, the repeat is a first start and begins a second instance. A new start identity is no way around that, since it always begins another instance. So where the backup is older than the retention period, a start is sent again only once its caller knows from elsewhere that its instance never ran.

A repeat with other start data, or for a version number that holds another file, semantic profile or overlay by now, cannot be told apart from a first start before it is sent. The engine then refuses it, because the address of the instance belongs to another start, and the request is answered with 409. Its row is stored as `addressTaken`. Neither this row nor one whose outcome is still open is a record of the instance, which [the search](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#instances-without-a-record) goes on telling, and no hindrance either: a request with the start data that began the instance takes the row's place, because the engine retained exactly its intent, and is answered with 200. The same holds while the wrong request is still under way.

Nothing is sent again to an address that was once seen with another start. The engine forgets an ended instance after its retention, and a start sent then would begin a second one. Once it has forgotten the other start, every request with this `startId` is answered with 409, also the one that would have been right, and only a new `startId` starts an instance. If the engine gives no answer about the address, the request is answered with 503 `startUndecided` and may be repeated.

[The search](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#taking-an-instance-up) may take the instance up before anybody repeats its start. The row is then `confirmed` and holds the digest that the engine retained of the start, but no command. A repeat is prepared and compared by that digest:

- The digest is the same: 200 with `contentCompared: true`, and the row keeps the command from then on.
- It differs, and the engine still compiles the version to the program that is registered: 409, because the start data are others.
- It differs or cannot be made, because the engine compiles the version to another program by now or refuses it: 200 with `contentCompared: false`, because nobody can compare them.

Who began the instance is not known from then on. The engine holds the start already when the repeat reaches it, so the platform does not store the person who repeats it as [the one who started it](BPM-PLATFORM-PROCESS-INSTANCE-SEARCH-SPEC.md#who-started-an-instance), and another person may repeat it too. Only where the answer to that one repeat is lost as well does the repeating person stay in the row, because nothing then tells the two cases apart.

A model that asks for its starter with `camunda:initiator` has the name among its start data. There the repeat of another person is another start and gets 409, and whoever repeats their own start is stored as its starter again, because nobody else could have asked for it: a start that gives the same name as a value of its own is another start too. Three cases are as in the paragraph before:

- The engine gives this model no name, which the deployment tells with [`engine.starterNotGiven`](CIB-BPMN-RELATION-REGISTER.md#cib-ext-0062--a-processs-camundainitiator-variable-holds-the-starting-user). Another person who sends the same start data then gets the instance.
- The instance was started before the platform handed the name on.
- The engine cannot compare the start data any more, as above. Another person too then gets 200 with `contentCompared: false` and the instance that somebody else began.

A row that failed as `integrityFailure` before migration 0037 keeps no cause. The next request with its `startId` asks the engine about the address and ends in one of the answers above.

An inbox refresh first builds one complete system-visible aggregation equal to the fresh engine-published task sets for every nonclosed confirmed registration. Actor policy is a separate projection over that complete aggregation. The equality oracle runs before policy filtering, so an authorization rule cannot hide a missing producer or task from the engine-to-platform agreement check. An instance that [the engine began by itself](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#instances-the-engine-began-by-itself) is registered about half a minute after it began, and its tasks appear with the refresh after that.

Three answers of the engine are kept apart (owner, 2026-12-27):

- The instance ended by BPMN: the registration is positively closed and needs no further task Query.
- The instance stopped without a BPMN end, because the engine halted it or its execution was ended outside the engine: the registration is closed as well, since no task of it can be completed any more. That is no completion: its execution view and the metrics keep its last state with the reason ([host publication](kernel/semantics/PUBLICATION-AND-OBSERVATION-SEMANTICS-SPEC.md#host-publication)), and its open steps count neither as running nor as cancelled.
- The engine has no answer, because it cannot be reached or no longer retains the instance: nothing is decided, and the registration stays indeterminate and is one that is not closed. Where the engine does not know the instance, Work asks whether its end is known all the same, because the engine told it earlier or the platform retains the execution to that end, or whether an operator [released the instance](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#releasing-them); only a yes closes the registration, and without an answer it stays as it is.

The platform never treats host absence as completion and never silently drops an active or indeterminate registration whose current engine observation is unavailable. An unresolved nonclosed registration makes the list incomplete, and the list [says so](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#instances-a-list-could-not-read) by the one rule of both lists. The same holds for [how much a list covers](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#how-much-a-list-covers) and [how old it may be](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#how-old-a-list-is): no number of open instances and no age takes it away, and it returns `workSnapshotUnavailable` only where nothing was ever read or stored rows are gone. Server configuration owns two positive numbers: `PLATFORM_MAX_WORK_TASKS`, the tasks on one page of the list, 100 by default, and `PLATFORM_MAX_WORK_PROCESSES`, the instances that one look at a local list asks, 100 by default. The other tasks stand on [the next pages](#pages-of-the-list).

## Private engine address

Semantic Process-instance identity and Temporal Workflow identity remain distinct. Direct and Message starts use the canonical Process Workflow address, while a Timer Schedule may return an opaque execution Workflow address different from its configured base. Querying every Process by semantic identity would therefore miss or misaddress scheduled work.

Product 1 owns an opaque `EngineProcessWorkLocator` and supplies one with each confirmed start. Direct and Message starts mint it from Product 1's canonical Process Workflow address. The Schedule path mints it only from the service-returned `executionWorkflowId`, never the configured Workflow-ID base. Only the engine gateway interprets the locator through three narrowed operations: `observeOpenWork`, `readWorkDetail`, and `completeWork`.

The private locator is stored with the confirmed Product 2 registration and is immutable for that semantic Process identity. Re-recording the same public identity and locator is idempotent; changing either is an integrity failure. The locator, direct-start intent protocol/digest, Memo key/value, Workflow type, Task Queue, and describe result never appear in public contracts, HTTP, browser state, audit, task identity, Process-instance search, or any logger input. Internal diagnostics use the registration identity and classified gateway outcome instead.

The gateway returns only engine public facts and closed host outcomes. It returns `closed` for an instance that ended by BPMN and for one that stopped without a BPMN end, as long as the engine retains it under the addressed identity; unresolved absence returns `unknown`, never `closed`. Product 2 does not import Temporal Event History, derive tasks from state differences, construct task occurrences, infer Workflow completion from absence, or reconstruct a Schedule address from its configured base.

The private registration classification is a closed state machine:

| Stored state | Gateway observation | Next state | Snapshot effect |
|---|---|---|---|
| newly delivered publication | no observation yet | `indeterminate` | remains registered and is asked with the next list |
| `active` or `indeterminate` | successful Query with zero or more exact open tasks | `active` | contributes the exact task set |
| `active` or `indeterminate` | the retained instance ended by BPMN, or stopped without a BPMN end | `closed` | contributes no task and is not queried again |
| `active` or `indeterminate` | unresolved `unknown` or infrastructure `unavailable` | `indeterminate` | contributes no task and is told as missing |
| `closed` | no gateway call | `closed` | contributes no task |

`indeterminate` remains registered and retryable. A successful zero-task Query establishes `active`; zero tasks alone never establishes `closed`.

## Public contract

Every transport type is `DeepReadonly`, strictly decoded, and closed to unknown fields. The examples below show the complete semantic shape; route files own the exact encodings, size limits, and status mappings. The existing public definition and Process-instance contracts remain their single owners.

```ts
type PublicWorkTask = DeepReadonly<{
  task: {
    id: {
      processInstanceId: string;
      elementId: string;
      activation: number;
    };
    name: string | null;
    state: "active";
    /** At least one of both; absent for a task with neither a group nor a form field. */
    metadata?: {
      assignment?: {
        candidates: readonly [{ kind: "group"; id: string }];
      };
      form?: {
        fields: readonly [{
          key: string;
          type: "string" | "boolean";
        }];
      };
    };
  };
  hostingInstance: PublicProcessInstanceIdentity;
  claimGeneration: number;
  claim: null | { actorId: string; generation: number };
  claimableByCurrentActor: boolean;
  lostByRelease?: true;
  businessKeys?: {
    thisProcess?: { processId: string; businessKey: string };
    between?: readonly [{ processId: string; businessKey: string }, ...{ processId: string; businessKey: string }[]];
    originalProcess?: { processId: string; businessKey: string };
  };
  catalogPresentation?: { worklistPriority: number };
}>;

type WorkTaskSnapshot = DeepReadonly<{
  tasks: readonly PublicWorkTask[];
  unsupportedTasks?: readonly [PublicUnsupportedTask, ...PublicUnsupportedTask[]];
  unread?: PublicUnreadInstances;
  unrecordedInstances?: true;
  lostRecords?: number;
  lostRecordsNotCounted?: true;
  aged?: PublicAgedReadings;
  everyInstanceAskedSinceEpochMs?: number;
  allTasks?: { counted: number; isMore?: true };
  nextPage?: string;
  unsearchedBusinessKeys?: true;
}>;
```

`task.id.processInstanceId` is the semantic owner of the task occurrence. `hostingInstance.processInstanceId` is the root Process whose private locator addresses the Workflow. They may differ for a called Process and are never collapsed.

`unread`, `lostRecords` and `unrecordedInstances` say that the list lacks tasks or may lack some: those of [instances it could not read, that somebody just acted on or whose record is lost](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#instances-a-list-could-not-read) and of [instances not taken up](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#instances-that-are-in-no-list-yet). `lostRecordsNotCounted` stands in the place of `lostRecords` while a server that has just started has not counted them. `aged` and `everyInstanceAskedSinceEpochMs` say [how old it is](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#how-old-a-list-is).

`businessKeys` is only in the list and only where a key is known: `thisProcess` is that of the instance the task belongs to, `originalProcess` that of the started one where that is another, at any depth. `between` has keys of the instances between them, the nearest first, and is only in the answer to [a search](#finding-a-task) that found the task by them.

### Business keys

A business key is what a business calls an instance, such as an order number. It is CIB's extension, BPMN has none. An instance gets one from [its start](MUE-PREVIEW-ALPHA-SPEC.md#exact-start-data-contract), also [by a Message](BPM-PLATFORM-MESSAGE-INGRESS-SPEC.md#public-contract), or, where another instance calls it, from the Call Activity; [it inherits none](CIB-BPMN-RELATION-REGISTER.md#cib-ext-0059--a-call-activitys-camundain-businesskey-is-evaluated-into-the-called-instances-business-key). Several instances may have the same key, so the identity of the instance stays beside it.

- The inbox shows the keys as lines below the instance (decided 2026-12-31 after an external review): "This process · Check credit · K-88", then "Original process · Order · 4711". A called instance without a key shows the second line alone, so that nobody takes 4711 for its own. Equal keys are shown once, as "This process", and a task directly in the started instance has one line at most. The process stands there by its ID, as elsewhere in the list.
- What is not known is left out without a remark: an instance without a key, and one from before the platform kept them.
- Whoever sees a task sees its keys, also that of the started instance, whose own tasks may be hidden from them. Nobody else gets them from the list. The operations group also sees them on the page of Process instances, where it can [search by one](BPM-PLATFORM-PROCESS-INSTANCE-SEARCH-SPEC.md#searching-by-a-business-key). The start form says both beside the field.
- The key of a started instance is in the list with its first task. Where a Message started it and the platform stopped before it had recorded the instance, the key comes once its steps are read. That of a called one comes once its steps are read: in the shared mode the recovery Workers read them, and in local mode the server [asks for them by itself](../platform/apps/server/README.md#the-keys-of-called-instances), every half minute. Nobody has to open the instance.
- A Call Activity can compute a key of up to 1,024 bytes. The list shows its first 255 characters and "…".
- Where the keys cannot be read, the list goes on without them, and the server's log says so once.

The tasks stand in the order in which they are [to be worked on](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#how-much-a-list-covers), and come in [pages](#pages-of-the-list). The tasks of one instance follow the exact Unicode scalar order of task Process identity and BPMN element identity, then the numeric activation. No locale collation, normalization, or Workflow identity enters ordering.

### Pages of the list

The list of tasks and the list of claimed tasks give 100 tasks at a time. `nextPage` is there while tasks follow: it is the place behind which the next page begins, and the address of that page is the same one with `after=` and this text. What the text says is known only to the server that wrote it, and every server of an installation reads the places of the others. A place gives no rights: whoever opens it sees only what they may see now. One that cannot be read is refused in words that lead to the first page.

- **How many there are.** `allTasks` is there exactly where the page is not the whole list. It counts up to 1,000 tasks, and `isMore` says that there are more than that. A search counts its matches in the same way. The page says "100 of 250 tasks are shown." or "100 of more than 1,000 tasks are shown."
- **A later page stays where it is.** It begins behind its place, whether the task there is still open or not. So nobody sees a task twice or misses one because others were completed meanwhile. A task that has moved up since, such as one that was claimed, stands on an earlier page, and every later page says that.
- **A task claimed on a later page** leaves it, because the tasks that a person has claimed come first. The page says so and has a button that opens the task.
- **A page can have fewer than 100 tasks, or none, although more follow:** just after many instances were cancelled, for example. It then says that more follow on the next page, and never that there are no current tasks.
- **For programs.** A program that read the whole list with one request has to follow `nextPage` until an answer has none.

### Finding a task

Decided 2026-12-31. The field "Find a task" above the list takes words. A task matches when every word occurs in one of these, whole or in part, in whatever case: its name, its element ID, the ID of the started process and, for a task of a called one of another file, of that process, the ID of its instance and of the started one, its candidate group, and the [business keys](#business-keys) that the platform knows of its instance, of the started one and of every one between them, with the ID of the process each belongs to. There is no language of criteria.

- **All tasks, not only the shown ones.** The server looks through every task that the reader may see, on whatever page it stands. The answer is a list like the other one, with the matches in the usual order and in [pages](#pages-of-the-list), and the page asks for one more word where it does not show all of them.
- **The whole key.** A key is compared as it is stored, not as the row shows it, so also the part behind "…" finds the task.
- **A key between the two.** Where Order calls Payment and Payment calls Credit, a task in Credit is found by the key of all three. The row of a match that needs Payment's key shows it between the two others, "Process in between · Payment · PAY-22" (`businessKeys.between`); without a search, or where the match does not need it, the row shows the two alone. A key of another branch, such as that of a delivery that Order calls as well, does not find it.
- **A called process of another file by its ID.** The row names it beside the called instance, "in called instance … of process Credit". For a called process of the same file the engine publishes no process with the task. Such a task is found by the called process's ID only where its instance has a business key, and otherwise by its own name or ID.
- **What the reader may not see** is neither found nor counted, and no key is read for it. Whoever may read a task can learn by a search whether a process between has a certain key, and then sees that key. That is accepted: they see the key of the started instance already. The operations group also finds the tasks that the list cannot show; the result counts them apart and names the section where they stand.
- **While the page is open** it asks again every 5 seconds, as without a search and [later after a failure](../platform/apps/server/README.md#when-the-database-is-slow), and then shows the tasks it has as they are now: one that somebody else has claimed, that was completed, or that the reader may not see any more is gone at once. Only what has come to match since may be up to 30 seconds late, because the whole list is searched again only after that time (`again=true` in the address says that an open page asks by itself). Whoever types, turns the page, refreshes it or opens it anew gets a new search at once.
- **Nothing found.** The page gives the result first and then the reasons why a match might be missing. "No matches found in the open tasks that you can see." stands there only when every instance and every stored key was read. A key that is not stored yet does not change it: the key of a called instance comes [after its task](#business-keys), and the page names that among the reasons. Where instances are unread, not taken up or lost, where a part of the list is old, or where the keys could not be read (`unsearchedBusinessKeys`, always `true`), it is "No matches found so far." It never says that a task does not exist, and does not hint at one that is hidden. Who looks for an order that has no open task is told so among the reasons: it may have ended or wait for something else than a person, and the operations group can [search by its key](BPM-PLATFORM-PROCESS-INSTANCE-SEARCH-SPEC.md#searching-by-a-business-key).
- **While the page is open** it goes on reading the matches by itself, like the list. What is being typed stays, and so does the focus.
- **How long.** 1 to 200 characters. The page and the API refuse more in words, and the page keeps what was typed.
- **In local mode** with more than 100 open instances one look asks 100 of them. The answer then says "so far", and the next reading, five seconds later, has the others.

**The search is part of the page's address,** as [every submitted filter](BPM-PLATFORM-INFORMATION-ARCHITECTURE-SPEC.md) is, so that a reload, the browser's Back and an opened task keep it and a link leads to it. What somebody types into the address by hand is searched as it stands, a number too: `#/work?find=4711`. Whoever opens such a link finds only what they may see themselves. The part of the address with the search stands behind `#`, and a browser sends that to no server. The request of the page is another matter: `GET /api/v1/work-tasks?find=…` names the search, and [a proxy may log it](../platform/apps/server/README.md#what-a-proxy-may-log). A business key is no reason to keep the search out of the address: leaving it out there would take nothing out of the request, the search of the process instances by a key has it in both as well, and the start form asks to enter nothing confidential as a key. The search also stays in the history of the browser.

## Current actor and authorization

The server resolves one `ActorContext` containing a nonempty actor ID and exact group IDs, for each request anew and before any route sees it. It is there while the work for that request lasts: what the work left running and asks later gets an error, never a person. Requests never choose or override the actor in a body, query, or task identifier. The product selects no authentication provider, keeps no accounts and makes no authentication-strength claim. A shared server must say with `PLATFORM_IDENTITY` who people are: with `gateway` each is the person whom the customer's own web server names in the headers of the request, as the [sign-in guide](SIGN-IN-GUIDE.md) has it set up, and with `singleUser`, as always in local mode, everybody is the one configured person. Behind a gateway a request without its secret gets 401 `notSignedIn`, and one whose person or groups are missing, unreadable or there twice 403 `personNotNamed`; an empty list of groups is a person without groups. A change from a browser is taken only from the configured public address, or refused with 403 `forbidden`, and only for the person for whom its page was opened, or refused with 409 `personChanged`. None of these has done anything. `GET /api/v1/me` answers the person, the groups, whether the person is an operator, and how people sign in. For the one person, server configuration owns `PLATFORM_FAKE_ACTOR_ID`, defaulting to `demo-user`, and `PLATFORM_FAKE_ACTOR_GROUPS_JSON`, defaulting to `["reviewers","operators"]`. The group value must be a strict JSON array of unique nonempty well-formed Unicode strings with no extra JSON value; malformed, duplicate, empty, or non-string members reject startup. Composition snapshots those values and no request can alter them.

The system-visible aggregation contains every task in the fresh engine observations. The actor policy then projects it to the public inbox. The selected metadata candidate group governs claim eligibility, and a task whose model [names a person](#a-task-whose-model-names-a-person) begins as theirs. The policy shows eligible unclaimed tasks and the current actor's claims, hides ineligible tasks and another actor's claims, and shows a task [for which the model names no group](#a-task-for-which-the-model-names-no-group) to the operations group alone. Focused evidence must separately prove the system aggregation still contains eligible, ineligible, and group-free tasks before filtering. Metadata does not become an engine completion precondition.

The engine admits User Tasks this contract cannot carry: with candidate users, several candidate groups, a form key, several form fields, a field type other than `string` and `boolean`, or a name of an assignee, a group or a field outside the contract's form. One such task does not keep the others from the inbox (owner, 2026-12-27). An actor of the operations group gets `unsupportedTasks` exactly when there is one: the hosting instance, the Process instance and element of the step, the called process where a task would have it, and a fixed reason, but no value of the task. The inbox lists them below its tasks and is never called empty while there is one. Everyone else gets no hint of it, and the task can be neither read nor claimed. The [incident specification](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#incidents-product-2-cannot-present) names the one owner of the classification. Notices count toward the task ceiling. A damaged task is no notice: its instance could not be read, and [the inbox says so](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#instances-a-list-could-not-read) to everyone, without naming the instance outside the operations group.

**What else the groups decide** (owner, 1 January 2027). The operations group alone deploys a process model, its decision files and a lost version included, plans or cancels [a start for a date](BPM-PLATFORM-DEFINITION-SCHEDULING-SPEC.md#http-surface), and sends [a Message to a waiting instance](BPM-PLATFORM-MESSAGE-INGRESS-SPEC.md#correlated-messages-of-a-version) or a Signal to everybody, beside [what operators do with incidents](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md) and timers. Everybody signed in reads the definitions, with the Messages a version waits for, and starts a process, also one that begins with a Message. The server looks at the right with every request and before it reads anything of it: whoever has left the group gets 403 `forbidden` also for the repeat of a deployment begun before, and that answer says nothing of the earlier sending. By default the one configured person is in the group. Two settings decide it together: `PLATFORM_OPERATIONS_GROUP_ID`, by default `operators`, names the group, and `PLATFORM_FAKE_ACTOR_GROUPS_JSON` lists those of the person. Neither follows the other, so whoever sets one of them checks that the group stands in the list: `GET /api/v1/me` then answers `"isOperator": true`. Otherwise nobody can deploy, plan or send such a Message or a Signal, so an instance that waits for one goes on waiting; nobody sees [a task for which the model names no group](#a-task-for-which-the-model-names-no-group), and nobody can free [a task that somebody else has claimed](#who-holds-a-task-and-how-an-operator-frees-it). The server says so once at its start, as a JSON line with `"event":"nobodyIsOperator"` on standard error. Where a gateway says who somebody is, the groups come with each request, so the server cannot know this at its start and writes no such line.

Every task read and previously unseen mutation applies the same actor projection immediately before its repository operation. There are two exceptions. An operator sees and frees [every claimed task](#who-holds-a-task-and-how-an-operator-frees-it). The other is the exact retained claim, release, or completion action lookup defined below: it validates the bound actor and content before any current-task refresh. A task already claimed by another actor, an ineligible task, and a task without a group, for everybody outside the operations group, are all policy-hidden and return 404 without revealing which condition applied. A true two-actor race may pass the policy while both observe the task as unclaimed; the claim compare-and-set loser then receives 409. Once the winning claim is visible in a later fresh projection, the other actor receives 404 instead.

Claiming is a platform compare-and-set over the complete engine task occurrence. Every occurrence owns a monotonic `claimGeneration` that increases on claim and release, is never reset or reused while unclaimed, and survives restart. The same actor may retry the same claim `actionId` idempotently only against the currently live generation; the first equivalent retry may durably add one logical `idempotent` audit outcome and later retries reuse it. A changed action ID against a current same-actor claim or a concurrent claim compare-and-set loss receives conflict. Only the claimant may complete, and only the claimant or an operator may release. A release carries its own action ID and the observed generation and refuses stale or foreign claims without changing state. A claim, release, reclaim sequence therefore cannot make a stale generation valid again.

Every claim or release action ID is durably bound to exact actor ID, operation kind, task occurrence, input generation, and for a freed task its holder, before mutation. After a successful release removes the claim, an exact retry returns the retained `WorkReleaseResult` without another generation change. The first equivalent retry may durably add one logical `idempotent` audit outcome; later equivalent retries reuse it. The same action ID with changed actor, operation, task, or generation is conflict. An absent claim without that exact retained release result is 404. This retained action rule is the only absent-claim release success.

Claims are authorization state, not semantic User Task state. Product 2 never reports a claim as a BPMN transition or sends claim/release commands to the engine.

### A task for which the model names no group

The operations group stands in for the group that the model does not name: its members find the task in their inbox, claim, complete and release it like any other, with its form field or without one, and it is theirs alone once claimed. In the group's place the pages say "The model names no group". Nobody else learns of the task, in the list, by its address or by a search, and the answers are the same as for a task that does not exist. So it never waits without anybody who could do it, and no person gets a task that the model did not give them.

The rule is for a missing group alone. A task with candidate users, several groups or a form key names somebody else who is to do it, and stays among the `unsupportedTasks`. One with an assignee is that person's first.

CIB Seven lets whoever has the right to work on the tasks of a process claim such a task and shows it under a filter over all tasks. Here the operations group has that part, and a model that wants other people names their group.

### A task whose model names a person

A task with `camunda:assignee`, a fixed name or what an expression gave as the task opened, begins as held by that person, as in CIB Seven, where the assignee is the holder (`CIB-INT-0099`). Nobody claims it first. It can have one candidate group or none, and the form that every task can have; with candidate users, several groups, a form key or several fields it stays among the `unsupportedTasks`, as does a name that is empty or has a space at its edge. An expression that names nobody leaves the task to its group, or to the operations group where there is none.

With `camunda:initiator="starter"` at the start Event and `camunda:assignee="${starter}"` at the task, it is a task for [whoever started the instance](CIB-BPMN-RELATION-REGISTER.md#cib-ext-0062--a-processs-camundainitiator-variable-holds-the-starting-user). The colleagues in its group see nothing of it until it is freed. Where a date, a Timer, a Signal or a Message sent by its name began the instance, the variable is empty and the task goes to its group.

- **Who sees and completes it:** the named person, also when they are not in the task's group. Nobody else learns of it, neither the group nor by its address or a search, but operators see it among the claimed tasks with the person's name.
- **Who can free it:** the person by a release, and an operator as [below](#who-holds-a-task-and-how-an-operator-frees-it). Then it is an ordinary unclaimed task of its group, or of the operations group. The name does not come back, and it gives no right to the task any more: a person who is not in the group cannot claim it again. Of a task that its holder would lose so for good the answers say `lostByRelease`, which only the server can know, and the page then asks before the release and says what it means. Where the holder can claim the task again, one press is enough.
- **Whether the person exists is not known,** and names count exactly as they are written: a task for `Anna` is not one for `anna`. The platform has no list of users. A task for somebody who has left, or for a name such as `demo` in an example, waits among the claimed tasks until an operator frees it.
- **The answers** have the person as the holder, `claim` with `claimGeneration` 1, without an event in the action history, since nobody did anything. Only who may see the holder is told the name: the public task says nowhere whom the model named.
- **How it is stored:** nothing is, until the first action. Under the lock of its claim, a claim of generation 0 without a holder first becomes the claim of generation 1 of the named person, whatever the action then does. Everything that comes later, a recovery too, finds the stored claim. The named person comes from the engine's answer to this very request.

CIB Seven lets everybody with the right to work on the process's tasks complete an assigned task past its assignee. Here somebody has to free it first. And where CIB Seven checks authorizations, it gives the assignee a right of their own to the task and takes none away when the task is freed (`DefaultAuthorizationProvider.newTaskAssignee`), so that person could claim it again. Here only its group can.

A recovery Worker stores the notice of a task for one person with the instance. One that an earlier release stored may only mean that this release had no such tasks, so the entry has the member `beforeUpdate` until the instance is read again, and the page says that instead of an unsupported name.

### Who holds a task, and how an operator frees it

A claimed task is hidden from everybody but its holder, so it would stay where it is when the holder is ill or has left. The operations group therefore gets a second list, **Operations → Claimed tasks**, `GET /api/v1/claimed-tasks`: every claimed task of every group with the name of its holder, in the order of those names and then as the inbox orders tasks. It is read from the same aggregation as the inbox, has the same marks of what it lacks and how old it is, and takes the same [search](#finding-a-task), which here also looks at the name of the holder. The inbox of an operator does not change. An open page reads the list again every 30 seconds, and every five only while the list is old or an instance is still to be read, since the server orders all claimed tasks for every look. Everybody else gets 403 for the list and for the freeing, before any task is looked up, and the inbox never searches by a holder it does not show.

To free a task is a release by somebody else, `PUT /api/v1/freed-claims/{actionId}`, and keeps every rule of a release:

- **What is freed is the claim that the operator was shown.** The request names its holder and generation. If the task was given back, freed or claimed again meanwhile, the answer is a conflict or 404 and nothing changes, so nobody loses a claim that the operator did not see. The generation rises, as with every release. After a lost answer the page repeats the same action for the same claim, so it gets the first one's result. After a reload it no longer knows that action. It then says that this try changed nothing and that the person may have freed the task already.
- **Nobody becomes the next holder.** The task goes back to its group, and whoever may claim it does so, the former holder too. An operator who is not in the group can free the task but neither claim nor complete it. Where the model names no group, that is every member of the operations group.
- **A completion on its way comes first.** While one is `submitting` or `indeterminate`, the claim stays, as [below](#completion-lifecycle), and the answer is 409 `completionUnderway`. The same holds when the holder gives the task back. Once the completion was refused, the task can be freed.
- **The action history names both.** The event is of the kind `release`, its actor is the operator, and `heldBy` is the person whose claim it was. A release without `heldBy` was the holder's own. Whoever held the task does not find it under their own actions; operators find it in theirs and in the history of the Process instance.
- **The holder may have the form open.** Their next completion is refused, since the claim is gone. The form with the entries stays on the page, and as long as nobody else has claimed the task, **Claim again** stands above it, after which the same entries can be sent. Entries that were not sent are nowhere but on that page, which the operator is told before they free the task.

One function decides who oversees claims, for the list and the freeing alike.

## Task detail and typed form

Task detail is re-read from the engine through the stored locator and exact task occurrence. A form shows of each field the value that completing the task with it replaces. Under a profile with `CIB-EXT-0005` that is the variable nearest to the task that has the name: the task's own input parameter first, then one of a repetition or Sub-Process around it, last the one at the top level of the process instance `task.id.processInstanceId` names. A task of a called process never shows its caller's. Under `bpmn-2.0.2`, whose completion writes where the task's Data Output Associations point (BPMN 2.0.2 §10.4.2), it is the item that the Data Output of the field's name is copied to, read in the occurrence of the Scope that declares the item; a variable that only shares the field's name, such as a start variable, is not shown. Nothing is shown where that item has no value, where the name is no Data Output of the task or its output data item, and where several associations copy the output, since no one value is then the field's. So confirming a form that shows a value changes no value. Task and value are read in one answer of the engine, so they are of one moment. The legacy M3 arm carries the current task plus the one metadata-declared field and that Process variable's exact current state:

```ts
type PublicFormValue =
  | DeepReadonly<{ kind: "absent" }>
  | DeepReadonly<{ kind: "null" }>
  | DeepReadonly<{ kind: "string"; value: string }>
  | DeepReadonly<{ kind: "boolean"; value: boolean }>
  | DeepReadonly<{ kind: "integer"; value: number }>
  | DeepReadonly<{ kind: "stringList"; value: readonly string[] }>
  | DeepReadonly<{ kind: "unsupported" }>;

type PublicFormField =
  | DeepReadonly<{ key: string; type: "string"; currentValue: Extract<PublicFormValue, { kind: "absent" | "null" | "string" }>; compatibility: "compatible" }>
  | DeepReadonly<{ key: string; type: "boolean"; currentValue: Extract<PublicFormValue, { kind: "absent" | "null" | "boolean" }>; compatibility: "compatible" }>
  | DeepReadonly<{ key: string; type: "string"; currentValue: Extract<PublicFormValue, { kind: "boolean" | "integer" | "stringList" | "unsupported" }>; compatibility: "incompatible" }>
  | DeepReadonly<{ key: string; type: "boolean"; currentValue: Extract<PublicFormValue, { kind: "string" | "integer" | "stringList" | "unsupported" }>; compatibility: "incompatible" }>;

type PublicTaskDetail = DeepReadonly<{
  workTask: PublicWorkTask;
  form: null | { fields: readonly [PublicFormField]; valueVersions: readonly [string] } | PublicStructuredTaskFormV1;
  emptyCompletion?: PublicEmptyCompletion;
}>;

/** There only beside `form: null`; without it, completing the task asks for nothing and takes over nothing. */
type PublicEmptyCompletion =
  | DeepReadonly<{ kind: "refused" }>
  | DeepReadonly<{ kind: "missing"; names: readonly [string, ...string[]] }>
  | DeepReadonly<{ kind: "takesOver"; values: readonly PublicTakenOverValue[]; computed: readonly string[]; copiedNowhere: readonly string[]; version: string }>
  | DeepReadonly<{ kind: "notKnown" }>;

type PublicTakenOverValue = DeepReadonly<{ from: string; value: PublicFormValue; to: string; replaced: PublicFormValue }>;
```

Absence, semantic null, Boolean false, and string `"false"` remain distinct. A string field renders as a text field. A Boolean field renders as an unselected `true` or `false` choice when the current value is absent or null, rather than as an unchecked checkbox that would silently convert absence to false.

A variable's value never makes its task unreadable. The engine publishes more than a form carries, so the detail translates each value once, for both kinds of form. An Integer loses its Java class and a null its type, because neither changes what the field shows. The class is also lost on submission: a structured completion writes every visible field back, an untouched one too, and its Integer names no class. A later Java `equals` in an expression that compares it with an equal Integer is then `unsupported` (`juel.integerCarrier`, [expression semantics](kernel/semantics/EXPRESSION-SEMANTICS-SPEC.md)). A Decimal, a Double, a Date, a List, a Map, an opaque value, and a string list of more than 16,384 canonical bytes become `unsupported`: the field is `incompatible`, the detail tells nothing of the content, and the form explains itself as it does for any other mismatch. Nothing is converted, so a List of strings is no string list and a Decimal 5 no Integer. Only a value of an unknown kind, or not of the form its kind names, is a failure: the engine never publishes one, so the detail answers 503 and the platform reports it.

Each form also carries `valueVersions`, one opaque version per field in the order of the fields: a digest of the value the field shows, or of the engine's own value where the form cannot show it, so that a change of such a value is noticed too. A value that a person cannot tell from the one before, such as an Integer of another Java class, keeps its version. The page sends the versions back with the completion as `shownVersions`, and a value that was changed since stops it ([a value changed while the form was open](BPM-PLATFORM-STRUCTURED-HUMAN-WORK-SPEC.md#a-value-changed-while-the-form-was-open)), for the generated form of one field as for a structured one.

E2 metadata is passive, so the observed value may disagree with the declared field type. The legacy detail preserves the raw value of a kind it carries as `incompatible` and never stringifies, parses, defaults, or hides the mismatch. The page tells the value beside an empty field, as the structured form does, and the person leaves it, removes it, or replaces it by an entry. Legacy completion requires exactly the published field key and exactly one value: a string or Boolean matching the published field type or, only where the stored value is incompatible, `kept`, which leaves it as it is at the completion, or null, which removes it. Any other value is refused as `formValueIncompatible`. An erased text is submitted as the empty text, like a text field that stayed blank, because this form has no null for a value that fits. A string above the 8,192 UTF-8 bytes that the engine stores is refused as `formValidationFailed` with `valueTooLarge` at that field, and the page says while one types how much still fits. This is Product 2 request validation for its generated form, not an engine form-validation claim.

### Tasks without a form

A task that has neither kind of form asks for no entries. Its page says so and offers the completion, whose request has an empty list of values; the server takes the empty list only while the task has no form of either kind (`formValueIncompatible` otherwise). A task with a form key stays among the `unsupportedTasks`: its form belongs to another application, which alone knows the entries that later steps read, so a completion without them could lead the instance astray.

A User Task with a Data Output has no form here either, and the engine refuses its completion without a value (`output-unavailable`); it writes no null and keeps the task open. Under `bpmn-2.0.2` nothing stands in for the value. Under `cibseven-2.2.0` a variable of that name which the task sees does, and its value then replaces what the target of the Data Output Association holds ([CIB-LIM-0013](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0013-pinned-cib-ignores-the-data-input-and-output-associations-of-an-activity-or-a-catch-event)). The open task does not tell its Data Outputs, so the detail reads them from the stored definition version, compiled once per server and version, and says in `emptyCompletion` what the page tells before the completion:

- `refused`: a value is missing and nothing can ever stand in for it. The page offers no completion and says whom to tell, a claim from the list is not sent, and the server refuses a completion with `formValueIncompatible`.
- `missing`: the variables of these `names` would stand in and are not there, which can change, since another step of the instance may store them. The server refuses a completion as for `refused`. The page says that the task cannot be completed at the moment, reads the detail again every five seconds and offers the completion once the values are there. The first press on Claim says the same and claims nothing; the next one claims, for a person who wants to wait.
- `takesOver`: each value with the variable it comes from, the one it goes to and what it replaces there. Of several outputs of the task with one target, a `camunda:outputParameter` included, the engine keeps the last, so only that one is told. A parameter that passes a value on unchanged (`${Name}`) is told like any other copy. `computed` names the variables whose value a parameter computes from such a value (`Dear ${Name}`), and the page says that the process model computes what they hold then; it tells no value, so the version does not follow one either. `copiedNowhere` names the variables that the engine needs as well and that go nowhere because something else is written in their place, and the page says so. What a parameter writes without reading one of these values is the model's own and is not told. The completion sends the `version` it was shown as `shownVersion`; where the values are others by now, nothing is completed and the page shows the new ones.
- `calledVersionUnknown`: the task belongs to a process that came with another file, and the platform does not have that version of it, nor the same file under another number. The page names process and version and says that the file may hold a form. The completion stays possible, and the engine refuses it where a value is missing.
- `notKnown`: the task belongs to a called Process of the caller's own file, which nothing here names, or the version cannot be compiled. The page says that it cannot tell, and leaves the decision to the engine, which refuses a missing value with the reason `entriesExpected` and names it. A failed compilation is reported once and not tried again for ten minutes.

While the engine does not answer, or the form catalog of the version cannot be read, the detail is no answer at all (503) instead of a wrong one. Where only the catalog cannot be read, the list goes on without its priority, and the task can still be claimed and released. Opening, claiming, giving back, completing and [freeing](#who-holds-a-task-and-how-an-operator-frees-it) a task each ask the engine first whether the task is still open. Without an answer 24 seconds after the request came in they get 503 `workSnapshotUnavailable`, and nothing was stored or changed: the same request can be sent again. So nobody can claim, give back, complete or free a task of an instance that does not answer, and the platform keeps no completion for later. The web page asks once and then says so. Before it claims a task without a form it reads the detail, to keep a person from a task that nobody can complete here: where that reading fails, the first press says so, and the next one claims without reading, unless the answer was that the task is gone or nobody is signed in. An opened task whose detail could not be read has the button **Read again** under the same condition.

A deployment, and later `GET …/versions/{version}/notices`, answers with a notice for each User Task that nobody, nobody but the operations group, or not at once its group can claim: `platform.taskWithoutGroup` where it names no candidate group, so that only the operations group can claim it, or, with the `detail` `assignee`, only after the person it can name; `platform.taskForOnePerson` where it can name a person beside its group, which sees nothing of the task until that person or an operator frees it; `platform.taskNotClaimable` where a fact such as candidate users, a form key or several groups keeps everybody from claiming it, with a group or without, and `platform.taskPerhapsNotClaimable` where only an expression decides that. That is no refusal: another program may complete the task.

They also tell with `engine.starterNotGiven` of each start Event at which the variable that the model names with `camunda:initiator` stays empty, because the name could begin an Event Sub-Process of the process a second time.

The same answers tell with `platform.entryNotKept` of each entry of a User Task, with a form or without one, that does not stay in the instance: where it ends, which part of the model it ends by, and what can still use it. It says "is lost" only where nothing can. An entry stays where an output of the task that stays passes it on or computes from it.

- Under `bpmn-2.0.2` an entry is lost where an output parameter of the task, or a later copy of another entry, writes over every item it is copied to. No condition sees an entry there, so nothing can still use it.
- Under `cibseven-2.2.0` an entry stays in the instance as the variable of its name, which is set like any other: in the nearest scope that has one of that name, or else in the process instance. It does not stay where an output of the task writes that name without reading the entry. Nor does it where the task or a Sub-Process around it has an input parameter of that name, or a loop there gives its element that name: the entry then ends with the task, the Sub-Process or the round. An output parameter there that reads it passes it on, and what it is passed on to is followed the same way through every Sub-Process around; the notice names the outermost one that the entry ends with. CIB Seven does the same (`AbstractVariableScope#setVariable`, `InputParameter#execute`, `MultiInstanceActivityBehavior#setLoopVariable`), so this is no reason to refuse the model.
- What can still use an entry that ends with a Sub-Process are the steps inside it, whether one reads it or not. The conditions on the flows leaving the task or the Sub-Process, the condition that ends the loop and, for an entry that an output of the task writes over, a Conditional Event are named where one of them reads it.
- An entry that is read in one branch alone, as in `${ok ? A : ''}`, counts as used, also when the other branch runs.
- Nothing is told of an entry in a Property or Data Object that a Sub-Process declares: the model says there that the value stays inside.
- Nothing is told either at a Call without a `camunda:out` for what is entered in the called process: the model says there that it stays in that process.

They tell with `platform.entryNotDeclared` of an output parameter that reads, under `bpmn-2.0.2`, a name that is no Data Output of its task: only a completion that brings a value for that name is taken, which another program can send and a person cannot. Such a task with a structured form is refused ([`SHW-CATALOG-06`](BPM-PLATFORM-STRUCTURED-HUMAN-WORK-SPEC.md)).

A deployment is refused with `platform.fieldNamedLikeLoopCounter` where a field of a generated form is named `loopCounter`, `nrOfInstances`, `nrOfActiveInstances` or `nrOfCompletedInstances` and the task or a Sub-Process around it is repeated under a CIB profile, unless an input parameter or a Property in between has the name. The entry would replace the counter of the loop, which the engine refuses each time ([CIB-LIM-0020](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0020-a-target-named-like-a-multi-instance-counter-inside-an-instance-is-refused)), so nobody could complete the task with its form. The answer names the field and the loop and says to give the field another name. Outside a loop such a field is one like any other, and under `bpmn-2.0.2` a loop keeps no counter as a variable. A version that the platform lost comes back all the same, with the same code as a notice.

### Structured Human Work extension

The M6 structured arm joins one immutable Human Task definition by exact `{processId, version, sourceSha256, semanticProfile}` plus the engine-published BPMN element ID. A task of a process that another file brought is joined by that file's version and never by the caller's, which may use the same element ID for a task of its own; its stored completion names the same version, so a repeat finds the same form. Its public detail includes the complete catalog binding, task description, static Product 2 worklist priority, ordered form definition, and exact current values for Text, Boolean, safe Integer, Date-as-String, Single choice, and ordered String-list Multiple choice fields. A missing or mismatched catalog, an unknown task element, or a value that was changed since the person saw it fails closed without changing the engine task.

Product 2 is the only structured-form authority. Its catalog-selected Zod contract applies literal defaults, action-dependent visibility and requiredness, scalar and collection bounds, calendar-date validity, option membership, and duplicate-selection refusal. It canonicalizes Multiple choice into catalog option order, emits tagged null for a visible optional blank, adds the selected action's fixed resolution String, sorts one atomic patch by the existing binding order, and rejects every configured byte ceiling before reservation or engine dispatch. Product 1 receives only that generic patch and knows no form field, action, validation, priority, or Zod concept. The [structured Human Work specification](BPM-PLATFORM-STRUCTURED-HUMAN-WORK-SPEC.md#public-contracts) owns the complete contract and exact bounds.

## HTTP resources

The public surface is:

- `GET /api/v1/work-tasks` for one page of the tasks that the actor may see now, with `?find=` for [those that match](#finding-a-task) and `after=` for the page behind a place. An open page that asks for its search again adds `again=true`;
- `GET /api/v1/work-tasks/{taskProcessInstanceId}/{elementId}/{activation}` for current task detail;
- `PUT /api/v1/work-tasks/{taskProcessInstanceId}/{elementId}/{activation}/claim` for an idempotent current-actor claim;
- `DELETE /api/v1/work-tasks/{taskProcessInstanceId}/{elementId}/{activation}/claim?actionId={actionId}&generation={generation}` for claimant-only release;
- `GET /api/v1/claimed-tasks`, with the same three, for the operators' list of all claimed tasks;
- `PUT /api/v1/freed-claims/{actionId}` for one retry-safe freeing of a claimed task by an operator;
- `PUT /api/v1/work-task-completions/{actionId}` for one retry-safe completion action;
- `GET /api/v1/work-audit` for exact-filtered, opaque-cursor platform audit.

Every path component uses ordinary percent encoding and strict well-formed scalar validation. Query keys are unique and closed. `GET` and `DELETE` accept no body. Mutation bodies have a 4,096-byte decoded JSON ceiling, a legacy completion 28,736 bytes and the closed structured-completion arm its separately guarded 131,072 bytes. The first is three bytes for each of the 8,192 that a text has, because a client that writes its JSON in ASCII alone sends the two bytes of a letter such as ä as the six of an escape, with 4,096 for the rest of the request and 64 for `shownVersions`. The second is twice the 65,536 bytes that one completion can write, so that entries too long together are told by the form. Wrong methods, duplicate keys, malformed encoding, private fields, unsafe activations, and unknown fields fail before a service call.

The completion action contains the exact task occurrence, observed claim generation, and submitted value. The caller-generated nonempty `actionId` is the engine command identity. Reusing an action ID with byte-equivalent public content is idempotent; changing the task, generation, key, type, or value is a conflict, and for a [structured form](BPM-PLATFORM-STRUCTURED-HUMAN-WORK-SPEC.md) so is leaving a field out or adding one. An `actionId` takes at most 1,024 bytes in UTF-8; a request with a longer one is answered 400 with the limit named, and does nothing. That holds for claims and releases as well. A completion stored under a longer one by an earlier version ends as rejected where its task is still open, and as indeterminate where an answer of the engine was lost and the task is not.

Every completion action is durably bound before dispatch to the resolved actor ID, operation kind `completion`, exact task occurrence, observed claim generation, field key, declared field type, and submitted tagged value. Completion handling first looks up an existing action by `actionId`, before refreshing task visibility. An equivalent retry by the bound actor returns or reconciles its retained result even after commitment has removed the task and cleared the claim; a foreign actor receives 404 and changed content receives 409. Only an unseen action proceeds through fresh engine observation, actor policy, current claim, field-compatibility, and reservation checks. This narrow precedence preserves idempotency without making a completed task newly visible.

The closed mutation and audit contracts are:

```ts
type WorkClaimRequest = DeepReadonly<{
  actionId: string;
  expectedGeneration: number;
}>;

type WorkClaimResult = DeepReadonly<{
  taskId: PublicWorkTask["task"]["id"];
  claim: { actorId: string; generation: number };
}>;

type WorkReleaseResult = DeepReadonly<{
  taskId: PublicWorkTask["task"]["id"];
  claimGeneration: number;
  released: true;
  heldBy?: string;
}>;

type WorkFreeRequest = DeepReadonly<{
  taskId: PublicWorkTask["task"]["id"];
  heldBy: string;
  generation: number;
}>;

type WorkReleaseRequest = DeepReadonly<{
  actionId: string;
  generation: number;
}>;

type LegacyWorkCompletionRequest = DeepReadonly<{
  taskId: PublicWorkTask["task"]["id"];
  expectedClaimGeneration: number;
  submittedValues: readonly [{ key: string; value: Extract<PublicFormValue, { kind: "string" | "boolean" | "null" }> | { kind: "kept" } }];
  shownVersions?: readonly [string];
}>;

type WorkCompletionRequestWithoutEntries = DeepReadonly<{
  taskId: PublicWorkTask["task"]["id"];
  expectedClaimGeneration: number;
  submittedValues: readonly [];
  shownVersion?: string;
}>;

type StructuredWorkCompletionRequestV1 = DeepReadonly<{
  schemaVersion: "bpmn-lean-structured-work-completion/v1";
  taskId: PublicWorkTask["task"]["id"];
  expectedClaimGeneration: number;
  resolutionActionId: string;
  fields: Readonly<Record<string, unknown>>;
  shownVersions?: readonly string[];
}>;

type WorkCompletionRequest = LegacyWorkCompletionRequest | WorkCompletionRequestWithoutEntries | StructuredWorkCompletionRequestV1;

type WorkCompletionResult =
  | DeepReadonly<{ state: "committed"; actionId: string; taskId: PublicWorkTask["task"]["id"] }>
  | DeepReadonly<{ state: "rejected"; actionId: string; taskId: PublicWorkTask["task"]["id"]; engineResult: { kind: "semantic"; outcome: "rolledBack" | "rejected" | "semanticFailure" | "unsupported"; reason?: "taskNotOpen" | "valueTooLarge" | "resultNotStorable" | "tooMuchData" | "tooMuchForScript" | "tooManySteps" | "tooManyTimers" | "keyMissing" | "keyEmpty" | "keyNotText" | "entriesExpected"; names?: readonly string[] } | { kind: "processClosed" } | { kind: "notTaken"; waitsForService?: true } }>
  | DeepReadonly<{ state: "indeterminate"; actionId: string; taskId: PublicWorkTask["task"]["id"] }>;

type WorkAuditAction =
  | DeepReadonly<{ kind: "claim"; actionId: string; outcome: "claimed" | "idempotent" | "conflict" }>
  | DeepReadonly<{ kind: "release"; actionId: string; outcome: "released" | "idempotent" | "conflict"; heldBy?: string }>
  | DeepReadonly<{ kind: "completion"; actionId: string; outcome: "reserved" | "committed" | "rejected" | "indeterminate" }>;

type WorkAuditEvent = DeepReadonly<{
  eventId: string;
  actorId: string;
  recordedAt: string;
  hostingProcessInstanceId: string;
  taskId: PublicWorkTask["task"]["id"];
  action: WorkAuditAction;
}>;

type WorkAuditPage = DeepReadonly<{
  events: readonly WorkAuditEvent[];
  marks: readonly HistoryMark<WorkAuditEvent>[];
  completeness: HistoryCompleteness;
  nextCursor: string | null;
}>;

/** Beside the events, in the order of `position`: the index of the event it is about, or before which it stands. */
type HistoryMark<Event> = DeepReadonly<
  | { kind: "oneRecord" | "notCopied"; position: number }
  | { kind: "inDoubt"; position: number; versions: Event[] }
  | { kind: "unreadable" | "missing"; position: number; count: number }
>;

type HistoryCompleteness = DeepReadonly<{
  comparison: "compared" | "oneRecordRead" | "oneRecordUsable";
  damaged: number;
  missing: number;
  notCopied: number;
}>;

type WorkAuditRequest = DeepReadonly<{
  actorId?: string;
  taskProcessInstanceId?: string;
  hostingProcessInstanceId?: string;
  actionKind?: "claim" | "release" | "completion";
  order?: "newestFirst";
  cursor?: string;
  limit?: number;
}>;

type WorkApiErrorCode = PublicApiErrorCode | "forbidden" | "formValueIncompatible" | "formValidationFailed" | "workSnapshotUnavailable" | "operatorNeeded" | "completionUnderway" | "instanceDeleted";

type PublicApiErrorResponse<Code extends string> = DeepReadonly<{
  error: { code: Code; message: string };
}>;

type WorkApiErrorResponse = PublicApiErrorResponse<WorkApiErrorCode>;
```

### Audit search

Audit uses an opaque `v1.` plus nonempty unpadded base64url cursor, default limit 50, and maximum limit 100. It sorts by a private, monotonically increasing insertion ordinal. A cursor identifies the last returned ordinal exclusively.

| `order` | Sorts | The next page returns | An event recorded while somebody pages |
|---|---|---|---|
| absent | ascending, the oldest event first | only later ordinals | comes on a later page, once the reader reaches it |
| `newestFirst` | descending, the event recorded last first | only earlier ordinals | is on no further page; a request without a cursor begins with it |

In both orders a later event never duplicates or reorders earlier pages. No other value of `order` is valid, the ascending order has no name, and a cursor belongs to the order in which it was given: in the other one it is refused like a malformed one, since it would skip or repeat events. The Action history page asks for `newestFirst`; the [per-instance export](BPM-PLATFORM-OPERATOR-HISTORY-AUDIT-EXPORT-SPEC.md) is always ascending.

Filters are exact, query keys are unique, and an unknown or malformed cursor is invalid. `eventId` is a globally unique opaque public identity with no encoded order. `recordedAt` is the canonical UTC RFC 3339 form `YYYY-MM-DDTHH:mm:ss.sssZ`; offsets, missing milliseconds, and noncanonical equivalents are rejected.

The default fake policy permits an actor to read only audit events whose `actorId` equals its resolved actor ID. Omitting the filter implicitly selects that ID; explicitly selecting the same ID is equivalent; selecting another actor is 403 before repository search. Hosting-Process, task-Process, and action-kind filters narrow only that self-owned set. M3 has no administrator, cross-actor audit role, or audit-export authorization. A uniform-404 visibility failure is audit-silent: hidden, ineligible, another-actor, no-longer-current, and unknown tasks create no audit event or outbox item. `conflict` is retained only after the task was actor-visible, or named by an operator who frees it, and an observable compare-and-set race or same-actor action-content collision occurred.

The new error codes extend the single project-owned code catalog and generic `PublicApiErrorResponse<Code>` envelope rather than introducing a parallel error shape. The single public error-decoder owner accepts an explicit route-owned readonly code set and returns the corresponding parameterized envelope. Existing clients pass their exact legacy subsets and keep byte-identical error bodies and accepted codes; the Work client alone passes the Work subset. The no-argument global decoder is replaced rather than broadened.

`GET` success is HTTP 200. A new claim is 201 and an idempotent claim or release is 200. A completion is 200 for `committed` or `rejected` and 202 for `indeterminate`; an engine nonsuccess is a typed domain result, not an invented HTTP failure. Hidden, unknown, no-longer-current, or policy-filtered tasks are uniformly 404, and a task of which nobody can tell at the moment [whether it is gone](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#one-entry-without-the-list) is 503 with a message that says so, to try again in a moment, and that a claim on it stays as it is. No task lookup reads the list. A disallowed cross-actor audit filter, and the list of claimed tasks and the freeing of one for anybody but an operator, are 403, a claim race loss, stale generation, changed action content, a release while a completion may still be taken, or a completion beside another one that is not decided yet is 409, incompatible current form value or structured form validation failure is 422, and an unavailable snapshot is 503. Transport errors are 400, 405, 415, or 413 as applicable; a noncanonical numeral anywhere in the request, including a structured field, is a 400 under the [exact scalar boundary](../contracts/README.md#exact-scalar-and-json-boundary) before form validation; an unclassified repository or gateway failure is 500. A completion that was stored and sent and has no answer of the engine after 24 seconds is answered 202 `indeterminate`: the sending goes on and its end is recorded, and the same request tells it. `formValidationFailed` adds an ordered nonempty issue list with only stable code and field/action/form target, while every other error uses `WorkApiErrorResponse`; neither exposes private evidence, Zod internals, source XML, stack data, or submitted values.

## Completion lifecycle

Product 2 durably reserves the exact completion action before any engine call. The lifecycle is closed:

```text
reserved      -> submitting -> committed
                            +-> rejected
                            +-> indeterminate
indeterminate -> submitting | committed | rejected
```

Only `reserved` may initiate the first engine call. Reconciliation may move `indeterminate` back to `submitting` only for the byte-equivalent retained action. A possibly transmitted action never becomes a different dispatchable action. Exact retries use the same content-bound engine command, so response loss or platform restart cannot create a second semantic completion. A chain that had no room for the completion at that moment (`host.capacity.updatesInFlight`, `host.capacity.updates`, `host.capacity.history`), that moved on to a new Run each time it was sent (`host.chain.movedOn`), or whose Worker skipped it each time (`host.worker.inputSkipped`), judged nothing, and the engine answers `notTaken`, unless the chain remembers that the completion committed: its answer is then still owed, and the engine throws as for a lost one ([repeated inputs](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#repeated-inputs)). If the action was never submitted before, nothing was taken: the action ends as `rejected` with `notTaken`, gives the claim's place free, and the user, told that the instance is busy, may complete the task again under a new action. If an answer to an earlier submission of the action was lost, that submission may have committed, so the action stays `indeterminate`. The stored action decides between the two, not the memory of a server: it has a result from the first lost answer on, and a server that takes over a `submitting` action nobody answers for stores that loss before it submits again.

A refusal and an ended instance are judged alike, by the rule of the [incident actions](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md): they are the fate of a first submission, all of whose transmissions [meet the same Run](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#repeated-inputs), and prove nothing about an earlier one whose answer was lost. The engine [remembers a bounded number of inputs](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#repeated-inputs), so a completion that committed and yielded since is judged as a new one, and its task is gone or its instance over. Such an action stays `indeterminate` unless the engine still shows its task open after the refusal: an occurrence that completed never opens again, so nothing committed, the action ends as `rejected` with the engine's outcome, and its user can correct the values under a new action. An engine that does not answer that read leaves the action `indeterminate`. An incident action ends as `outcomeUnknown` instead, since it keeps no place from another one.

Two servers may send one retained action at the same time, and each records what its own submission learned. The first final outcome stands: a lost answer, a refusal or a closed instance reported after it changes nothing, writes no audit event and is answered with the recorded outcome. While the action is `indeterminate`, a submission still on its way decides it as one that is `submitting`. Only a commit reported after a recorded refusal contradicts the record; it is an integrity failure and leaves the record as it is.

The retained-action lookup and actor/content binding run before current-task authorization only when `actionId` already exists. That rule applies equally to retained `committed`, `rejected`, `indeterminate`, and `processClosed` results. It lets an exact response-loss retry observe the original result after the engine task and platform claim have disappeared, while a new action still requires a fresh visible task and live claim.

The existing engine result maps exactly:

| Engine result | Platform action | Claim and registration effect |
|---|---|---|
| `semantic/committed` with matching command identity | `committed` | increment the claim generation, clear the claim, retain the terminal action result, and await the next fresh task observation |
| `semantic/rolledBack`, `semantic/rejected`, `semantic/semanticFailure`, or `semantic/unsupported`, at the first submission of the action or while its task is still open afterwards | `rejected` preserving the exact semantic outcome | retain the current claim, retain the terminal action result, clear its active-action slot, and permit a new action after refresh |
| `processClosed` with an exact matching retained receipt, at the first submission of the action | `rejected` preserving `processClosed` | close the registration, increment the generation, clear the claim, and retain the terminal action result |
| `notTaken` at the first submission of the action | `rejected` preserving `notTaken` | retain the current claim, retain the terminal action result, clear its active-action slot, and permit a new action at once. With `waitsForService`, there only where true, the instance takes none before a service that it waits for answers, and the page says so instead of "busy" |
| `processUnknown`, retention-indistinguishable absence, infrastructure loss after possible transmission, or, after an earlier submission whose answer was lost, `notTaken`, `processClosed` or a refusal without its task still open | `indeterminate` | retain the claim and active-action slot; permit only the same action to reconcile, which the recovery Worker no longer does once the instance was [released](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#releasing-them) |

`reason` says why the engine refused, where the person who sent the completion can act on it: the task is no longer open; a value or all of them are more than the engine stores; an output of the task itself or a later step computes from the instance's data a value that the engine cannot compute or store; the instance would hold or pass on more data at once than the engine takes; the task leads to a Script that names more text than the engine hands to one, or may name any variable; it would run more steps at once than the engine takes, as in a loop, or in many Calls that each pass on a long business key, the one text that counts there; it would wait for more Timers at once than the engine keeps; it would wait for a [correlated Message](BPM-PLATFORM-MESSAGE-INGRESS-SPEC.md#a-wait-needs-its-key) while the value by which the Message finds it is missing, empty or no text, each told as itself; or the process model expects a value that the completion did not have. In that last case `names` has the variables that the outputs of the task read, whatever way their expressions take, and that neither the completion nor, under `cibseven-2.2.0`, a variable gives, for a person as for another program. It is there where the engine could tell them within two seconds after the refusal. A value that only a later step lacks is no entry of the task and has neither `reason` nor `names`. It is the platform's own closed vocabulary, translated once in the engine gateway from the codes the engine API names, and never the engine's refusal code. A refusal that none of them fits has no `reason`, and the page then tells the person by the outcome that nothing was changed, whether other entries can help and whom to tell. The reason is retained with the action, so a repeat is told the same. Where the page sends the person to somebody else, it names the action, and the platform server or the recovery Worker, whichever sent the completion, writes one line `{"event":"completionRefused",…}` for each refused action to its standard error, with the action, the hosting instance, the task, the outcome, the reason and the engine's code. Neither the submitted values nor a text that follows a code stand in it.

The `processClosed` receipt is checked against the exact hosting Process before classification and remains engine evidence rather than a new Work HTTP field. Its public engine discriminator is preserved as `processClosed`; success is never inferred from a closed Process.

The public completion result is a closed union. `committed` alone reports success. `rejected` reports the engine's public command outcome without inventing a reason. `indeterminate` returns HTTP 202 and exposes no success claim. Changed-content retry, stale claim, another actor, mismatched current task, or a value-type mismatch never calls the engine.

No database transaction spans the engine call. The reservation, result, claim update, and audit-outbox writes use explicit compare-and-set transitions. At most one nonterminal completion action may occupy a task occurrence and claim generation. Two distinct action IDs racing through independent connections produce exactly one reservation and at most one engine call; the loser receives conflict.

The platform also decides open actions without their user, who may never ask again. Recovery takes an action one submission further by its stored binding alone: it resolves no actor, reads no form, sends the byte-equivalent request to the address of the action's own registration, uses the same compare-and-set transitions as a request, names the bound actor in the audit event and never derives a result from Workflow history. A `submitting` or `indeterminate` action is always sent again, since only the engine knows what became of it. A `reserved` action was never sent; recovery sends it, because the user asked for it and the claim's place would otherwise stay taken. A user who meanwhile sends the action again receives the same outcome.

While an action of a claim is `submitting` or `indeterminate`, releasing the claim is refused as `completionUnderway`, with a `conflict` event in the audit: the engine may still take the values, and they would then complete the task of the next holder. A `reserved` action was never sent and does not hinder a release. It is sent only while the bound actor still holds the claim at the bound generation, which the step to `submitting` checks under the claim's lock; once the claim has passed on, the action stays `reserved`, its user receives a conflict and recovery has nothing to do.

A claim has at most one completion that is not decided. Another one under its own `actionId` gets 409 `completionUnderway` as well, and is neither stored nor sent: it comes from a page that was loaded again, or from a second window or program of the same person. The page says that the earlier completion is on its way and nothing of this one was sent, keeps the entries, and lets the person send them again. It does not know the `actionId` of the earlier one, so it cannot tell how that one ended: a committed one takes the task from the list, and a refused one leaves it open, which only the action history tells. An open completion is taken further whenever it is sent again under its `actionId`, which the button **Ask again** does, and by the recovery Workers; local mode has none and takes it further only at a start of the server at which the engine answers. Until then nobody can complete the task in a page that was loaded again, give it back or free it there.

Local mode recovers every open action once, at startup, and then delivers the pending audit events once. It sends all of the actions at once and waits at most ten seconds; a later answer is still recorded by the running server, and an action that cannot be recovered, or whose row or identity cannot be read, goes to the operator log without stopping the start.

In shared mode the recovery Worker's `work.completion` family does the same continuously, each write behind its lease. It leaves a `reserved` or `submitting` action to the process that has it for 60 seconds after `submission_started_at`, which the database clock sets when the action is reserved and again whenever a submission begins; an `indeterminate` one has nobody left to wait for. The database checks these 60 seconds again when the Worker takes a `submitting` action over, since its user may have sent it again after the Worker listed it. An engine that stays silent for three quarters of an attempt counts as a lost answer. Nobody waits for that submission any more, so it sends nothing from then on, even when it was only still looking for the instance; the same holds for a request's own submission once its 60 seconds are over ([rule](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#repeated-inputs)). What was sent before may still arrive. An instance that does not answer [holds up no completion of another one](../platform/apps/recovery-worker/README.md).

An action nobody can decide, such as one whose instance the engine no longer knows, or one refused after a lost answer when its task is gone, stays `indeterminate`: its user keeps reading HTTP 202 for it, and the claim and the active-action slot stay taken. The engine completes a task only once, but it may still take this action's values: were the place free, another user could claim the task meanwhile, and it would be completed with the values of the earlier one. The shared family asks for the action again after a delay that doubles with every attempt up to 5 minutes; local mode asks once at every start. The pages of the family continue behind such actions, so they never keep another one from its turn. An instance that does not answer [holds up the completions of no other one](../platform/apps/recovery-worker/README.md#actions-and-completions). An action whose stored values contradict each other, or whose registration is missing, is retained as permanently failed in shared mode.

The first final outcome of an action stands. The engine remembers that a completion committed but not that it refused one. When the connection repeated a request and the repeat was refused, the engine reports [a lost answer instead of the refusal](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#repeated-inputs), so the action stays `indeterminate` and the next submission finds what became of it. What remains are two submissions that are on their way together, a copy that Temporal's own services or a proxy made, and a transmission that is still on its way after a whole later submission was refused with the task still open: the later copy can commit after the refusal was recorded. An open task shows only that nothing committed so far, so neither the refusal nor that reading promises that completing the task under a new action is free of this risk. This is rare. The action and its audit then keep saying `rejected` although the task is completed with its values, even if the claim has passed on since the refusal; the instance's own history shows the completion. When a second submission brings the commit to the platform, the platform reports the contradiction as an integrity failure, HTTP 500 to a waiting user and a permanently failed action in the recovery family, and changes neither record. When nobody waits for that answer any more, the platform does not notice the contradiction: a rejected action is never submitted again.

### Marks and completeness

Each entry stands in two records: the outbox of its producer and the sink of the audit. A look answers with every whole entry, a mark in the place of every other one, and how whole the history is (owner, 2027-01-01; before, one damaged entry closed the whole history). Work audit, [incident audit](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#platform-audit) and the [export](BPM-PLATFORM-OPERATOR-HISTORY-AUDIT-EXPORT-SPEC.md) share these rules.

| Mark | The two records | What is shown |
|---|---|---|
| `oneRecord` | one is whole, the other damaged, refused by the database, without the entry, or with two rows under its number | the event, from the whole one |
| `inDoubt` | both are whole and differ, or a column says something else than the event it stands beside | every version, or none of them where the reader may see only their own actions and one is not theirs |
| `unreadable` | none is whole | the number of such entries in a row |
| `missing` | none has the entry, whose number only the head counts | the same |
| `notCopied` | the sink does not have it yet | the event; this is no damage |

- **No entry is passed over and the order never changes.** A mark takes the place of its entry, on the page to which its number belongs, and counts toward `limit`. Nobody decides between two whole versions.
- **An entry of which nobody can tell whose it is stands in every selection,** since leaving it out would hide that one is missing. That holds too for an entry that waits for its copy or stands in the only usable record, where no other text tells of it: one whose text is no JSON object, does not begin as an event does, or lacks the member that a filter asks for is read and judged instead of being left out. Of the entries that wait, each look reads and judges the first 10,000 whatever their texts say. **In the only usable record, and behind those 10,000, two kinds of damaged entry get no mark and are not in `completeness`,** since finding them would take decoding every entry at each look: one whose text names another value than the filter asks for, and one that the selection includes and whose damage lies elsewhere, in its text or in its columns. The second kind is marked and counted only in a look whose page shows it, so `completeness` can name fewer on the next page. Behind the 10,000 the daily check finds both kinds; where only one record can be used it cannot compare.
- **A look compares the newest 10,000 entries,** counted by their number and whomever they concern, and reads every other entry that it shows from both records. All older ones are compared by the [daily check](BPM-PLATFORM-SHARED-PERSISTENCE-AND-PROJECTION-PROPOSAL.md#the-daily-check-of-the-action-history) alone (owner, 2027-01-01; before, each look compared everything, and was refused once that took too long). It names the damaged ones it finds. Every look judges those anew that stand among the newest or where its page reaches, so one that was repaired loses its mark at once. All others it counts as the check found them, so `completeness` counts a repaired one until a page reaches it or the next check has ended. A history without a filter shows a range of numbers, so an entry that neither record has shows there as missing.
- **`older`** says what that leaves open, and is absent where the look compared every entry: `newestCompared`, how many of the newest it compared, `upTo`, the number of the last entry that is not among them, and `lastCheck`, what came of the last daily check. Its `state` is `compared`, with the number `through` up to which it went, when it began, whether it is late, and `unmarked`, how many damaged or missing entries it counted that are neither marked nor counted here. These are what it found beyond the 1,000 that it names. With one of them no history is whole, and an export says `INCOMPLETE`. It is `notComparable` where the last one could not compare, and `none` where none has ended, which is late too once it began two days ago. The page has a sentence for each, and names the numbers between `through` and `upTo`, which nobody has compared yet. Where no check compared any of the older entries the sentence never looks like that of a sound history.
- **`incompleteIndexes`** is how many of the indexes that can serve this look held fewer entries than their table when the daily check counted them last, or could not be used, and is absent without any. The look may then lack entries without a mark, so the history is not whole, the sentence on top says so and an export says `INCOMPLETE`.
- **The entries of one instance are looked up in both records,** so an old one that either lost is shown and marked at once, and an export says `INCOMPLETE` without waiting for a check. An entry that both lost names no instance any more, and the daily check finds it. An entry from before the first record had a column for the instance (migration 0052) is found through the sink alone.
- **An entry that the sink lost since the last check does not show in any other selection,** such as the actions of one person, because the platform takes these from the sink. Only if it is among the newest 10,000 it does. The page says so beside the time of the last check.
- **`completeness` counts the whole history as far as it is known,** not the selection or the page, so a page without a mark can say that the history is incomplete. A damaged entry that only a page shows is counted in the answer with that page. An export counts only what concerns the instance or may concern it. An answer whose marks contradict its `completeness` is refused by the decoder. **Three kinds of damage among the newest entries are not in it until a look shows the entry or selects by it, or the daily check has found it:** an entry that both records hold alike and damaged, a column of the sink that says something else than its event, by which no filter of the look selects, and a process that the outbox names beside an event of another.
- **What the database refuses to read counts as a damaged copy,** so that one lost page of a table, some 25 entries, hides nothing that lies beside it. A look halves the part that was refused until it knows which entries those are, and shows them from the other record. That takes it about 150 short statements for a page. With about 40 lost pages of a record among the newest 10,000 entries the record counts as lost, and everything is shown from the other one alone.
- **`comparison`** is `compared` in shared mode. It is `oneRecordUsable` where exactly one of the two records is complete by its own count and its texts can be read, which reading them decides and not their number, since PostgreSQL can count in an index. It is the same where both are and the shorter is exactly the beginning of the longer, as one is that was put back alone from an older backup. Everything is shown from the one record or the longer one. Local mode reads the sink alone, `oneRecordRead`, so it does not notice an entry that was changed into another sound one, and its `notCopied` is always 0.
- **Still refused,** with 503 `operatorNeeded`: both records are complete by themselves, differ in more than 1,000 of the newest entries and neither is exactly the beginning of the other, neither can be used, or more than 1,000 entries of the only usable one are damaged. Likewise, with a sentence of its own, where the database took more than five seconds for one question, or where the look could not tell lost entries apart within 20 seconds and no record can be shown alone. In local mode also while [an event that cannot be read](#platform-audit) waits in the outbox.

Damage is told in the log of the server whenever a look finds damage that was not told, and every day by the [daily check](BPM-PLATFORM-SHARED-PERSISTENCE-AND-PROJECTION-PROPOSAL.md#the-daily-check-of-the-action-history). The [guide](BACKUP-AND-RESTORE-GUIDE.md#when-entries-of-the-action-history-are-damaged) says what an operator does.

## Platform audit

Audit is an append-only Product 2 record of an authorized or retained action's actor, wall-clock instant, exact established task occurrence, action identity, action kind, and closed logical platform outcome. It is distinct from BPMN semantic history and Temporal Event History.

The first claim, release, idempotent retry, compare-and-set/content conflict, completion reservation, commitment, rejection, or entrance into indeterminate produces one exact typed logical outcome. A unique `(actionId, outcome)` key makes equivalent retries idempotent without collapsing different logical outcomes. It also means that the audit keeps only the first refusal of an action ID: whoever uses the same ID for another task, person or claim and is refused again gets the same 409, nothing changes, and the audit does not show this second refusal. Reconciliation from `indeterminate` through `submitting` and back to the same `indeterminate` outcome is an internal retry, not a second logical audit outcome; a later `committed` or `rejected` result remains a distinct event. Claim and release use their caller-supplied `actionId`; completion uses its content-bound command identity. Audit exposes no Workflow ID, Run ID, Task Queue, Schedule identity, command transport payload, Temporal status, Event History field, private locator, direct-start intent protocol/digest, Memo field, or describe result.

Work owns a durable audit outbox in the Work SQLite database. Every audited claim, release, or completion transition commits its exact event snapshot and globally unique `eventId` in the same `BEGIN IMMEDIATE` transaction as the Work state/action compare-and-set. The audit repository idempotently inserts that event by `eventId`, rejects changed content under the same ID as integrity failure, and the Work repository then retains delivery acknowledgement. A crash after the Work commit leaves a pending item; a crash after the audit insert but before acknowledgement repeats an equivalent insert and then acknowledges. The start and every action reconcile pending items once, after what they had to do, and every look at the audit does so first. An event whose action is answered later than the start waits stays pending until the next of these. The list and the detail of a task do not (decided 2026-12-31): they read Work's own state, in which the pending item is stored beside the transition, so they show an action that the audit does not have yet. No action fails with the delivery in either mode (the root's decision, 2026-12-31). In local mode, where every action also delivers, one that fails for whatever reason is told in the log and the action goes on, since its events stand in the outbox beside it and a later delivery takes them. A look at the audit does wait, and answers 500 `internalFailure` when the delivery fails for a reason that can pass, as a locked file. **An audit that contradicts the outbox,** or whose own rows are damaged, never passes by itself: its look [marks](#marks-and-completeness) the entries, or is refused with 503 `operatorNeeded` where nobody can tell which record is right, and the log says so in words of its own. **An event that cannot be read** in local mode ends the delivery there: those before it are delivered, it and all behind it stay pending in their order, and none is ever passed over. Until the event can be read, a look at the audit is refused, with 503 `operatorNeeded`. The log names the event once by its number, as damage or as one at which the program makes a mistake. The outbox of the [incident actions](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md) is delivered by the same rule on its own. In shared mode neither a server nor the recovery Worker waits for a delivery: each event commits with its transition, and the `work.audit` family delivers it. A look at the audit that has waited two seconds for that delivery in vain shows what is not delivered from the outbox and marks it `notCopied`, or `unreadable` where it cannot be read there either.

Audit paging uses an opaque insertion cursor and exact filters for actor ID, task Process identity, hosting Process identity, and action kind. It adds no claim that its wall-clock order is semantic execution order.

## Persistence and concurrency

Product 2 persists only confirmed Process registrations with their private locators and positive active, closed, or indeterminate observation classification, plus claims, completion actions, durable audit-outbox items, delivery acknowledgements, and audit. `closed` requires that the engine retains the instance and tells that it ended or stopped. It may cache the latest task snapshot for one request, but a cached task row is never semantic authority and is never returned as current without a fresh successful engine observation.

Independent database connections must serialize two-actor claims on the complete task occurrence. Exactly one claimant wins. Equivalent same-actor retries converge. Release and reclaim advance the durable generation, so an old release cannot affect a later claim. A single active-action slot serializes distinct completion action IDs before the host boundary; only the winning reservation may call the engine. Product 2 records the returned committed or rejected outcome without rewriting it. Work-state and outbox rows are inspected independently from audit rows in crash evidence so neither store acts as the other's oracle.

The pre-release database schema is exact and fail-closed. Corrupt identities, locators, claim generations, action content, state transitions, or audit values block the affected operation. Rebuilding semantic task state from Temporal Visibility or Event History is prohibited.

## User interface and selected stack

The web surface is a global inbox plus one task-detail form. It remains an HTTP-only static React client. The selected stack is:

- `react-aria-components` for accessible buttons, text fields, radio groups, dialogs, focus, and keyboard behavior;
- TanStack Table for deterministic inbox table mechanics;
- TanStack Query for request state, invalidation, and ordinary explicit or interval refetch;
- CSS Modules compiled by Vite to ordinary CSS, with platform CSS variables for tokens.

No router is required for this slice. TanStack Virtual is not added until a measured list requires it. No form library, component theme framework, WebSocket, server-sent event, or still-unapproved long-polling contract is added.

The inbox renders Process identity, definition version, task name and occurrence, assignment group, claim state, and the optional Product 2 worklist priority. The tasks stand in the [order of the list](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#how-much-a-list-covers): the reader's own ones, then by priority, then those of the instance that Product 2 has known longest. A task beside one that somebody just completed in the same instance [says that it may no longer be open](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#how-much-a-list-covers), since a parallel review can end with one answer. The detail surface preserves absent/null/current value distinctions, requires an explicit Boolean choice, exposes pending or indeterminate completion honestly, and never renders a private host field. The M6 structured arm additionally renders all six selected field kinds and ordered resolution actions, reveals conditional inputs only for their selected actions, and focuses the first exact client or server validation target.

The page releases a completion action after an error only when its first submission is answered with a 4xx error or with 503 `workSnapshotUnavailable`, and code and status agree: this submission has then sent nothing new to the engine and never will, although 404 and 409 can name an ID that is already bound, and 409 can follow a reservation that lost its claim before it was sent. After such a 503, and after 409 `completionUnderway`, the same form may be submitted again as a new action, and the page says that nothing was sent, that the entries are still there and that the task can be completed once it could be read again. A completion that ended without success, a failed form validation included, outdates the shown details of its task and claim generation: their form cannot be submitted until a reading that started afterwards has succeeded, whichever task or page is shown meanwhile. A failed reading keeps the form closed and offers another. The field issues of a failed validation stay visible. A second submission while the first is on its way shares its answer. Every other error, and every error answer to a repeat, leaves the action uncertain and offers only the same action again, because the earlier submission may still be on its way or have completed the task. One answer to a repeat is an exception: `formValidationFailed` whose issues are all `currentValueChanged`, and for a completion without entries `formValueIncompatible`, as long as no earlier answer said that the server holds the action (`indeterminate`). The server compares only an action that it does not hold, for a task that is still open, so the earlier submission had not been carried out when it read the task. It may still be: a request that had been compared before the change and was not reserved yet goes on, and one that arrives after the value was changed back is accepted. The page therefore releases the action, reads the task again, keeps the entries, and says for as long as it shows the task that the first submission may still complete it as it was sent then, and that this may be the reason if the task turns out to be closed. The engine completes a task once, whichever of the two is first. While the outcome is open the way back to the tasks is closed, and the page always shows beside it what resolves the outcome: that the submission is under way, or the exact retry. Neither depends on the claim, the form or whether the task can still be read.

## Required evidence

The contract is accepted only with all of the following:

1. direct, Timer Schedule, and Message Start producers durably publish exact public identity plus the correct private locator once, with direct-start reservation before host dispatch, describe-only recovery after possible transmission, independent Operate/Work delivery markers, failure after host acceptance and after either subscriber, restart convergence, direct-start success suppression until both acknowledgements, and a configured-Schedule-base mutation failing;
2. one live system snapshot discovers tasks from all three producers without Event History, including metadata-free Timer/Message controls and one E2 metadata-bearing direct task, then actor policy exposes only its authorized projection;
3. Worker and platform restart preserve discovery, claims, actions, audit outbox/delivery acknowledgements, and recovery from indeterminate observation or completion;
4. independent connections prove same-actor idempotency, exactly one winner in a two-actor claim race, claim-release-reclaim ABA refusal, the same for a freed task, and at most one host call for two distinct completion actions;
5. candidate mismatch, nonclaimant release/completion, stale generation, cross-host task identity, changed action content, extra/missing field, and Boolean stringification fail before or at their owning boundary, while every uniform-404 policy failure leaves both Work audit stores unchanged;
6. response loss after engine acceptance converges to one committed completion and one logical audit outcome even after claim removal, while `processClosed` preserves its exact retained rejection for an action submitted once, retention-indistinguishable absence remains indeterminate and retryable, a foreign actor sees 404, and changed action content conflicts;
7. active, zero-task active, closed, unknown, unavailable, unreadable, and configured-ceiling observations prove the snapshot state machine and its note of what is missing;
8. absent, null, Boolean false, string `"false"`, Boolean-under-string, and string-under-Boolean form values prove exact preservation and fail-closed rendering without coercion;
9. audit equivalent retries and repeated same-outcome reconciliation deduplicate, distinct logical outcomes remain distinct, Work commit/audit append/audit acknowledgement crash points reconcile, exact filters page with an opaque cursor, and engine results are asserted independently before the Work result and audit projections;
10. recursive HTTP, browser, and adopter-log scans exclude Workflow, Run, Task Queue, Schedule, history, locator, and transport command fields;
11. Chromium acceptance uses the production server, Worker, public HTTP client, React Aria controls, TanStack Table/Query, and CSS Modules as one user journey: deploy and start the exact metadata-bearing Process, observe the task as unclaimed with no completion entry point, claim it, open and complete its exact Boolean form, observe the task disappear, and verify the resulting public audit and terminal Process state. A fixed-fixture companion holds a claimed task stale and requires its definite 409 refusal to remain distinct from uncertain delivery.

The rule-to-evidence matrix is:

| Rule | Separating executable failure |
|---|---|
| Exact three-producer addressing | Replace the Schedule execution locator with its configured base, omit any producer publication, or fail after direct host acceptance, confirmation, or either durable subscriber; the Definitions lifecycle must use describe-only direct recovery, retain missing delivery, and reconcile Operate and Work before public success |
| Exact system set before actor policy | Compare an independently captured gateway task multiset before filtering; eligible, ineligible, and metadata-free controls must all be present even when two are hidden publicly |
| Observation classification | Unknown or unavailable registration silently omitted; zero-task Query classified closed; indeterminate cannot recover to active or closed |
| Monotonic claim generation | Claim, release, reclaim, then replay the first generation from an independent connection; the later claim must remain unchanged |
| Claim and completion serialization | Two actors claim or two action IDs complete through independent connections; only one claim or active action may cross its owning CAS |
| Exact form domain | Collapse absent/null/false/`"false"`, coerce either cross-type value, or submit a value different from the published type |
| UI mutation prerequisite and delivery certainty | Hold an actor-visible task unclaimed and require Claim to be the only mutation entry point; after claiming, race or stale the generation and require a definite 404/409 refusal with no exact-retry control or unknown-delivery message |
| Completion reconciliation | Independently capture every Product 1 result, then require the exact Work state, claim effect, actor decision, HTTP result, audit-outbox item, and audit event across retained-action retry after task removal; no shared projector serves as the oracle |
| Audit identity, delivery, and paging | Retry the same logical outcome, cycle through the same indeterminate outcome, change content under one action ID, stop after Work commit and after audit append before acknowledgement, inspect both stores independently, filter every key, and insert beyond a cursor without duplication or reordering |
| Private-fact exclusion | Plant locator, Workflow, Run, Task Queue, Schedule, and history-shaped fields in every public decoder, browser model, and configured log sink |
| Restart durability | Stop after reservation and after possible engine acceptance; reopen the same SQLite files and reconcile without a different command or duplicate audit outcome |

## Required, optional, and excluded functionality

Required by the closure-reviewed M3 floor:

- private exact observation locators for every confirmed Product 2 start producer;
- current engine observation, exact task detail, and exact completion through the engine gateway;
- actor resolution, candidate-group claim authorization, durable claim concurrency, retry-safe completion, and platform audit;
- one exact string or Boolean generated field with absent/null preservation;
- strict public HTTP contracts, global inbox and detail UI, restart/live evidence, and browser acceptance.

Optional only if it changes no public or semantic claim:

- an explicit manual refresh control in addition to bounded interval refetch.

Superseded for the implemented M6 structured extension are the M3-only exclusions on multiple fields, labels, defaults, requiredness, bounded constraints, dates, safe integers, static choices, flat String-list multiple choice, one strict form schema, and multiple resolution actions. The [structured Human Work specification](BPM-PLATFORM-STRUCTURED-HUMAN-WORK-SPEC.md#scope) owns that exact bounded replacement.

Still excluded from this specification and M6:

- Process instances started outside Product 2, engine-wide discovery, or completeness beyond the confirmed producer set;
- authentication provider, single sign-on, external directory, tenancy, organization hierarchy, or production security claim;
- candidate users, handing a task to a person, delegation, escalation, due dates, mutable BPMN task priority, notifications, task-local variables, or multiple candidates;
- files, date-times, decimals, nested objects or arrays, remote or separately deployed forms, arbitrary expressions, custom scripts, dynamic options, form designer, drafts, comments, attachments, or mutable rendering templates;
- claim/release as engine commands, metadata as engine completion admission, or any new BPMN transition or value meaning;
- Event History, Visibility, Search Attributes, Workflow status, Run identity, Schedule identity, or state differencing as task facts;
- virtualization, routing, live push transport, offline UI, or production release packaging.

## Versioning consequences

This specification changes the Product 1 client and engine API narrowly enough to prepare, start, describe, observe, and command an exact Process by opaque intent and locator, then adds Product 2 gateway, HTTP, persistence, policy, audit, and UI contracts. The direct-start Memo changes host request metadata only; it changes no Workflow code, Workflow argument, or engine public fact. It also uses the tuple-preserving `DeepReadonly<T>` from one neutral type-only workspace package because both product contracts require the single project-owned utility without reversing the product dependency. It does not change BPMN source admission, checked graph, Semantic Process IL, semantic runtime state, engine public `OpenUserTask`, completion stimulus, Workflow definition, Lean, CIB evidence, or registered semantic artifacts.

Product 1 adds a cohesive `process-work` engine API and Temporal client subpath rather than growing the existing Process client. Their closed operations accept only `EngineProcessWorkLocator` and return existing `OpenUserTask`, `UserTaskDetail`, and `ProcessCommandResult` facts. The Product 2 engine gateway wraps that contract without importing Temporal. The locator type is opaque outside Product 1 and the gateway.

The existing public Process-instance search response remains byte-identical. The private confirmed-start output port is replaced by a durable Definitions-owned publication lifecycle. Direct start persists reservation plus private intent before Product 1 dispatch and confirms through start or describe; Schedule and Message confirm from their existing durable terminal states. Direct and Message paths receive Product 1's canonical locator; Schedule receives a locator minted from its stored service-returned `executionWorkflowId`. Definitions knows only two structural subscriber ports, never Operate or Work implementations. It tracks each idempotent subscriber acknowledgement independently and reconciles direct-start indeterminate state plus both deliveries after restart. Operate records only `instance`; Work records both. No definitions module imports Operate or Work.

The platform is pre-release. The new Definitions publication tables participate in the exact shared Definitions schema epoch; Work and audit databases use their own exact schema epochs. None has a compatibility reader. Any retained production-data compatibility promise would require a separate version, migration, rollback, and mixed-version contract before release.

## Reopen conditions

Stop and return to the owner or engine boundary if:

- a confirmed producer cannot supply the actual private Workflow address, especially the service-returned Schedule execution address;
- current task observation or completion requires Event History, Visibility inference, state differencing, or platform-created occurrence identity;
- a task completion requires metadata to become an engine precondition or requires a new semantic value kind;
- M3 must discover Process instances started outside Product 2;
- implementing the contract requires an unselected router, form, authentication, transport, database, broker, or UI dependency;
- exact retries cannot distinguish committed, rejected, and retention-indeterminate completion without claiming success from absence.
