# Conformance risk register

This register holds the rewrite-risk assessment of every BPMN 2.0.2 and CIB Seven `2.2.0` feature that is not explicitly out, so that Product 2 can select any subset and a later addition never forces a rewrite through a new finding ([owner intents](../OWNER-INTENTS-REGISTER.md#conformance-goal-2026-12-10)). K5b's main proofs wait for it ([order gates](../PLAN.md#order-gates)). It decides build order only: no CIB-executed feature leaves the goal through it.

Status: in progress on branch `risk-analysis` (2026-12-10). The complete inventory has landed (below); rows are the verdicts and open spikes so far.

## Method

1. **Denominator.** Every element and attribute of the BPMN 2.0.2 normative machine-readable metamodel, every CIB `2.2.0` extension element and attribute, and every CIB engine operation on running instances (modification, migration, restart, tenancy, job and incident operations, external variable changes, correlation and broadcast entry points). The first pass (2026-12-10) covered the kernel's 471 refusal codes (361 admission, 28 reader and codec, 78 run-time, 4 host); it misses features no refusal code names, so it is a lower bound.
2. **Assessment.** Per feature: kernel state (accepted, slice, refused, not carried), design state (designed, shape only, undesigned), risk mechanism and demand (goal census, retained scenarios, the external corpus under `../oss`).
3. **Risk.** A feature is risky when admitting it later could need a new runtime state or pending-work kind, a change to the commit invariant (a job keeps no begin request or token across a commit), a new re-entry point, a change to the step's result, a new concurrency or footprint obligation, or an edit to a hook body K5b's footprint lemmas, U1 sites or E-units unfold.
4. **Design.** Every risky feature gets a design and, where the design is unproven, a spike (a Lean sketch built narrowly plus `scripts/hub-census.ts`). It is then placed **before K5b** (adding it later would reopen K5b or core state) or **after K5b** (an admission or local proof change in its normal stage).

## Inventory (2026-12-10)

2,165 items from the shape ledger's guarded denominators (the `camunda:` and `fox:` reads, the service operations, `Semantic.xsd`) joined to `BPMN20.cmof`: 453 BPMN metamodel items, 175 schema rows no metamodel item reaches, 53 diagram-only items, 197 CIB extension items, 755 CIB operations and 532 query and statistics operations. Of the operations, 456 are engine behaviour and 831 API shape only (history, batch, administration, queries, standalone DMN, forms, standalone tasks, custom incidents). Risk by item: 1,546 none, 299 local, 207 touching K5b's proved families, 113 needing new state, a new input kind or externally placed state; 133 of the last two classes were already covered, and the rest form groups N1–N6 below. Counts are per denominator row, so risk is read per family.

## Out

| Feature | Reason |
|---|---|
| Full JUEL beyond the declared expression subset | Owner, 2026-12-10: no benefit to representing it in Lean |
| Java support: delegates, classes, beans, Java-hosted script engines | Owner, 2026-12-10; behaviour points use TypeScript handlers or the declared subset |
| Drop-in replacement of CIB's Java, REST, plugin, persistence or administration APIs | [PROJECT-DESIGN](../PROJECT-DESIGN.md#cib-compatibility-and-polyglot-effect-execution) |
| Variants CIB `2.2.0` does not execute (Complex Gateway, Ad-Hoc Sub-Process, Standard Loop, asynchronous compensation, among the [source-grounded exclusions](../PRACTICAL-CIB7-COVERAGE-TARGET.md#optional-integrations-and-exclusions)) | Outside the CIB ceiling |
| CIB behaviour that contradicts BPMN | Classified in the [relation register](../CIB-BPMN-RELATION-REGISTER.md), not imitated |

## Verdicts

| Feature | Risk mechanism | Design and evidence | Placement |
|---|---|---|---|
| Multi-Instance loop `asyncBefore` (per-instance job) | New job phase; instance numbering at generation | Async-kinds spike (2026-12-10), `JobPhase.instance` | Before K5b |
| Multi-Instance body `asyncAfter` | Body finish as a job | Async-kinds spike | Before K5b |
| `asyncAfter` on an element with no outgoing flow | Finish as a job | Async-kinds spike, `JobPhase.finish` | Before K5b |
| Multi-Instance loop `asyncAfter` (per instance) | Counting deferred to a job; adds a Multi-Instance completion route that K5b's idle discharge enumerates (`Kernel/Proofs/Concurrency/Idle.lean:230-238`) | Design (d): the instance completes, an anchor job stands in its scope, the ownerless idle scope routes to a new `Hooks.instanceIdle` that counts; sketch built green with placeholders (22 min), census: new sites only in the Multi-Instance family | Before K5b, about 1 agent-day (unmeasured) |
| Synchronous effect inside a job's run | Today a kernel-only key (`job.synchronousEffect`) | Classified as a CIB deviation: the effect keeps its wait and opens its own incident | Before K5b |
| Event Sub-Process `asyncBefore` | Was believed to need a payload stored across a commit | CIB stores nothing across the job: the payload is written as variables at trigger (`EventHandlerImpl.java:56-62`; job configuration holds only the operation, `AsyncContinuationJobHandler.java:132-135`). A job on the Event Sub-Process's own job counter, run as the queued begin `fireEventStart` already makes; about 1 agent-day | Open: depends on whether K5b's statements enumerate `JobPhase`; the `JobPhase` guard built before K5b settles it |
| Compensation Event Sub-Process `asyncBefore` | New pending work in a compensation run | Hold and release as for the loop `asyncBefore`; about 1 agent-day, after it | Open, as above |
| `asyncAfter` on end and intermediate events | Every anchor placement breaks the rule that an event never anchors a job (`EventRoles`, 39 uses in 12 files) or shifts activation numbering; the commit invariant holds | Sketch and hub census pending | Open |
| Abnormal scope end under the standards profile, Sub-Process, Call and Event Sub-Process owners (45 of 60 scenarios) | A new completion kind would be read by Scopes, Calls, compensation and Multi-Instance | Reuse `Leave.raised`: no outputs, retention or outflow; the parent completes through the ordinary idle check; census (uncompiled sketch): no hub, no case added to `Leave` | After K5b, with the K5b constraint below |
| Abnormal scope end, root-only interrupting Event Sub-Process (10 scenarios) | Admission narrowing | Needs a cold interpretation review (does an Error-start handler leave the instance failing?) | After K5b |
| Abnormal scope end of a Multi-Instance instance (4 scenarios), and an uncaught Error in a Task instance (CIB-INT-0013) | `Hooks.cancelled` is proved the identity, so filling it breaks a law | Guarded `Signal.ended` plus `Hooks.instanceEnded`; 8–18 Laws/Proofs files enumerate `Signal`; one E-unit | Shape (refusing body, about 2 h) before K5b; behaviour after |
| Abnormal end of a compensation handler (1 scenario) | Under the standards profile the compensation run would stall | Needs an interpretation | Open: interpretation before K5b |
| Interrupting work that fires before an earlier handler reaches its wait (`interrupted-before-wait`) | Finishing it inside the signal batch breaks per-unit keys and the L0 layer; dropping it makes the stale arm a settling no-op that L1/L2 must prove schedule-independent; CIB's form needs a new `Token` case | Standards: drop with a journal record (about 2–4 h). CIB (runs the earlier handler to its first wait, CIB-LIM-0055): a deferred work-stack token, over one agent-day, unmeasured; needs a spike reading CIB's conditional dispatch plus one probe | Before K5b (both forms' statements) |
| Input/output mappings on Events (`event.inputOutput`, `throw.message.ioMapping`) | Thought to need a new `ActivationRole` | No new case: an Event's local scope uses the Task mechanism; `Step.activityLocal` widens to Events (rename it); the published `ScopeRole.activity` is renamed atomically | After K5b, about 4–8 h |
| Listeners, notification only after commit (tier 1) | None in the kernel | Derived on the platform from the published journal (start, end, cancel, take); task assignment, update and timeout are platform events | After K5b |
| Listeners writing variables in the transaction (tier 2), TypeScript handlers | Call points inside about 20 hook bodies K5b's footprint lemmas unfold; the end point precedes output mappings in CIB (`PvmAtomicOperationTransitionNotifyListenerEnd.java:40-58`, then `ExecutionEntity.java:518-525`) | `HostRequest.listener` answered as content-keyed input, writes through the outward writer, declared write sets for the concurrent-write analysis; one start site sketched and built (94 lines, 2 theorems break, census: no hub). Placement of end listeners and the cancellation snapshot is being calibrated | Before K5b (shape and every call site; admission keeps refusing until needed; K5b proves arbitrary answers within declared writes) |
| Listeners raising a BPMN error (tier 3) | About 6 new raise paths for K5b's L1 layer | The existing `.raise` signal from the begun, completing or flow-scope occurrence; process start and end, cancellation and delete roll back as in CIB | Before K5b, with tier 2 |
| Process-instance modification, start at chosen activities, restart (N1, 43 operations) | Thought to need a begin with no flow or start origin | No new `BeginOrigin` arm: a placed begin is an ordinary queued begin, which the placement lanes already accept (`Laws/Flow/Sources.lean:89-190`); the static concurrency account is falsified by placed tokens, but every settle-agreement statement is premised on `orderInvariant` (`Proofs/Concurrency.lean:21,252`), under which modification is refused (CIB-only operation). Design: `CommandAction.modify`, instructions queued as deferred begins in reverse order (LIFO reproduces CIB's each-to-its-wait order, `ModifyProcessInstanceCmd.java:66-80`), `BeginRequest.placed` through `ScopeEntry`, a Multi-Instance entry with one instance, a root flag deferring idle completion to the command's end; start-before a converging gateway refused (CIB-DEV-0001). Sketch repaired green (Scopes about 20 min measured); census: no hub. Cancel after a start in one command needs a deferred-work token (shared with `interrupted-before-wait`, being spiked) | Shape before K5b (about 20 min measured plus 1.5–3 h, Multi-Instance argument threading extrapolated); handler after K5b (3–5 agent-days, unmeasured) |
| Migration of running instances between definition versions (N5, 17 operations) | Remaps every state component to another program; CIB keeps activity-instance ids (`MigratingActivityInstance.java:448,548,590`) | Three steps, one commit: a closure on the source removes unmapped scopes, a pure total re-key through the plan, a closure on the target arms and adopt-enters new scopes (N1's entry). Total under CIB-validated plans except parked join arrivals (same flow id or refuse, classified), `Occurrence.incoming` (falls back to none) and called subtrees (target must carry their digest or refuse). Identity: publish a rename-map journal fact instead of element-free keys. A standalone law "migrate preserves `WellFormed`"; no K5b statement touched (refused under `orderInvariant`) | After K5b, except the adopt entry, which lands with N1's shape |
| The User Task as engine-visible mutable state: assignee, owner, delegation, task-local variables, timeout task listeners (N4) | New open-item or frame kinds; CIB-LIM-0130's premise ("only listeners read them") fell with T25's re-premise | Spike: task fields and a local frame as `CommandAction` arms; a timeout as a non-interrupting Timer subscription of the task occurrence that only emits an effect request | Open |
| Multi-tenancy (N2, 24 operations, 2 attributes) | Tenant filters correlation and defaults a Call's callee; `ProgramIdentity` has no tenant; earlier excluded by D38 | Spike: a tenant in `ProgramIdentity` and the population registry key, read as a filter in selection, correlation and delivery; any new lemma kind in `Laws.Population` or K5b's population footprints? | Open |
| External-task worker protocol (N3, 59 operations, 7 extension items; 58 external and 7 goal-census files) | CIB writes the worker's variables, then evaluates `camunda:errorEventDefinition` and throws the first match (`ExternalTaskEntity.java:375-427, 519-540`) | Spike: the existing Service effect item with lock, extend and unlock held by the host; does the Error-definition evaluation at the effect result add a raise path L1 does not enumerate? | Open |
| File, Bytes, JSON and XML variable values (N6) | `Value` has no case for them | Spike: one opaque, uncoercible `Value` case without a hub, or handles kept by Product 2 | Open |

## Constraints on K5b's statements

- K5b's L1 statement for a `.raised` completion is generic over occurrences that own a scope occurrence, so abnormal scope end lands after K5b as an admission change.
- K5b's idle discharge covers the Multi-Instance completion route through `Hooks.instanceIdle` (loop `asyncAfter`).

## Disclosed costs

- Listener tiers 2 and 3 before K5b (2026-12-10): 20–55 h raw for the shape and call sites (unmeasured, extrapolated from one site; 50–140 h at the project's historical factor), 5–13 h added to K5b, and the host request loop, which does not exist yet for scripts either, 1–2 agent-days unpriced. The end-before-outputs placement and the cancellation snapshot are calibrated first.
- The CIB form of `interrupted-before-wait`: over one agent-day, unmeasured.
- Migration (N5): 6–10 agent-days, unmeasured, of which its `WellFormed` law is 25–60 h raw; after K5b.
- Modification handler (N1): 3–5 agent-days, unmeasured; after K5b.
- A deferred-work `Token` case is wanted by two features (the CIB form of `interrupted-before-wait`, a cancel after a start in one modification); one shared design is being spiked before K5b.

## Open work

- Spikes for N1–N6, then the listener row extended with transition `take` listeners, end listeners on the cancellation path, `skipCustomListeners` and script listeners, and suspension extended with definition suspension including its instances and its scheduled form.
- A completeness guard: a maintained generator that rebuilds the inventory from the shape ledger's denominators and fails when a row has no register family.
- Unclassified: `scope.multiInstance` (CIB behaviour unread), `skipIoMappings` (whether CIB runs output mappings when deletion ends an activity), `reader.unknownProperty` on `startQuantity`, `completionQuantity`, `isClosed`, `supports` and `ThrowEvent.dataInputs`.
- The remaining refusal groups: Call binding at invocation and recursion, suspension and withdrawal, Call `variables="all"`, asynchronous Signal throw, compensation order beyond dependencies, failure across an asynchronous boundary, Event Sub-Process input release.
- The refusals that were permanent only by an earlier project decision (tenants and version pins, order-dependent options, the order-free-only standards profile, declared restrictions), external tasks and connectors.
- One cold review of the completed register.
