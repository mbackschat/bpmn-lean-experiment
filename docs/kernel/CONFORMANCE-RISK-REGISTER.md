# Conformance risk register

This register holds the rewrite-risk assessment of every BPMN 2.0.2 and CIB Seven `2.2.0` feature that is not explicitly out, so that Product 2 can select any subset and a later addition never forces a rewrite through a new finding ([owner intents](../OWNER-INTENTS-REGISTER.md#conformance-goal-2026-12-10)). K5b's main proofs wait for it ([order gates](../PLAN.md#order-gates)). It decides build order only: no CIB-executed feature leaves the goal through it.

Status: in progress on branch `risk-analysis` (2026-12-10). Rows below are the verdicts reached so far; the complete inventory replaces the partial denominator when it lands.

## Method

1. **Denominator.** Every element and attribute of the BPMN 2.0.2 normative machine-readable metamodel, every CIB `2.2.0` extension element and attribute, and every CIB engine operation on running instances (modification, migration, restart, tenancy, job and incident operations, external variable changes, correlation and broadcast entry points). The first pass (2026-12-10) covered the kernel's 471 refusal codes (361 admission, 28 reader and codec, 78 run-time, 4 host); it misses features no refusal code names, so it is a lower bound.
2. **Assessment.** Per feature: kernel state (accepted, slice, refused, not carried), design state (designed, shape only, undesigned), risk mechanism and demand (goal census, retained scenarios, the external corpus under `../oss`).
3. **Risk.** A feature is risky when admitting it later could need a new runtime state or pending-work kind, a change to the commit invariant (a job keeps no begin request or token across a commit), a new re-entry point, a change to the step's result, a new concurrency or footprint obligation, or an edit to a hook body K5b's footprint lemmas, U1 sites or E-units unfold.
4. **Design.** Every risky feature gets a design and, where the design is unproven, a spike (a Lean sketch built narrowly plus `scripts/hub-census.ts`). It is then placed **before K5b** (adding it later would reopen K5b or core state) or **after K5b** (an admission or local proof change in its normal stage).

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
| Execution and task listeners in TypeScript form | Lifecycle points inside hook bodies K5b unfolds | Design per tier in progress | Open |

## Constraints on K5b's statements

- K5b's L1 statement for a `.raised` completion is generic over occurrences that own a scope occurrence, so abnormal scope end lands after K5b as an admission change.
- K5b's idle discharge covers the Multi-Instance completion route through `Hooks.instanceIdle` (loop `asyncAfter`).

## Open work

- The complete inventory from the metamodel, the CIB extensions and the CIB runtime operations, with a completeness guard.
- The remaining refusal groups: Call binding at invocation and recursion, suspension and withdrawal, Call `variables="all"`, asynchronous Signal throw, compensation order beyond dependencies, failure across an asynchronous boundary, Event Sub-Process input release.
- The refusals that were permanent only by an earlier project decision (tenants and version pins, order-dependent options, the order-free-only standards profile, declared restrictions), external tasks and connectors.
- CIB runtime operations: instance modification and migration first, as the likeliest rewrite traps.
- One cold review of the completed register.
