# Owner intents

The owner's standing intents, priorities, concerns and working mode, in the owner's terms. Agents are assessed by how well they follow and honor them. A later owner statement supersedes an earlier one only where it says so; where this record and another document disagree, raise it with the owner rather than choosing.

## Goal and scope (2026-11-17)

- The goal is Product 2: the BPM platform, deployed and used by a third party on their own BPMN models, on the engine. [Practical CIB7 Coverage](PRACTICAL-CIB7-COVERAGE-TARGET.md) was a milestone on the way, not the goal.
- Scope is settled in the documents and is not re-derived in conversation: [PROJECT-DESIGN](PROJECT-DESIGN.md) (mission, the CIB Seven `2.2.0` implemented-breadth ceiling, no drop-in API replacement), the [conformance target](BPMN-CONFORMANCE-TARGET.md), the [BPM platform proposal](BPM-PLATFORM-PROPOSAL.md) with its exclusions, and the [showcase milestone ladder](SHOWCASE-MILESTONE-LADDER-DECISION.md). Any exclusion list is at most a subset of their exclusions. Before a decision is raised with the owner, or marked as an owner decision in any document, it is checked against these documents and their wording is quoted. A true technical fact never narrows settled scope: for example, both profiles stay selectable even though P6 binds only the standards profile.
- The product is gap-less and issue-less, built on the promised design, with a clean codebase.

## Priorities and concerns (2026-11-17)

- **No more surprises.** Every costly topic is disclosed up front, with evidence and a real cost, before work depends on it; the promise holds at all times until the plan is written, and after it under [CLAUDE.md's goal and milestone rules](../CLAUDE.md#goal-and-milestones).
- **Preparation first.** Before a second rewrite is approved: a full disclosure of all costly topics; a full design based on the current one with the discovered fixes built in; proof that every costly topic is well prepared, properly designed and its cost real (measured calibration, not estimate alone); one cold review; then a plan the owner approves. Being well prepared for all costly topics is the first priority; reuse of the current code is welcome where the disclosure shows no costly topic forces a change.
- **Cost proportion.** The first rewrite took about 7 agent-days; spending about three times that on one proof (P6) is unacceptable, and so is discovering the next costly issue only after committing.
- **Milestones serve the goal.** Design for the goal and build toward the milestone; every milestone acceptance presents a priced ledger of what remains to the goal; a disclosed limit is debt, not an end state.
- **Kernel design risk first (2026-11-19, 2026-11-20).** The highest risk is the Lean kernel's design against the CIB7/BPMN 2.0.2 coverage: bad core designs found late caused both earlier rewrites. Product 2's finishing (UI, operator surfaces) carries far less risk. The Lean core and its proofs are assessed in breadth, over every CIB7/BPMN 2.0.2 feature in scope, before the core is built on, so no gap or design decision rests on features not yet seen; kernel-touching breadth is built before the platform.
- **Bounds change later (2026-11-17).** Every value, state and capacity bound is expected to change later; the architecture keeps each in one owner and changeable without rework.
- **Own models (2026-11-17).** The owner may add their own models to the goal's census at any time; the plan does not wait for them, and the root asks for them at a later stage.
- **Docs are part of the product.** `docs/` and `docs/kernel/` are reworked with the design; every document gets a keep, revise, replace or retire verdict.
- **No cost jumps mid-work (2026-11-23).** A design choice is accepted only once its costs and downsides are measured, not estimated; a finding during the work that adds several agent-days is a show stopper. An accepted range is a ceiling: the causal compensation order (candidate (i)) was accepted at about 18–39 agent hours, never more than 40 in total; after the measuring spikes, up to about 48 is acceptable provided the follow-up work it leaves (the cost it adds to later features, kernel changes and proofs) is small.
- **No new hubs (2026-11-23).** A mechanism that makes every feature carry a cross-cutting obligation, or that makes later changes costly, repeats the first rewrite's cause ([why delivery slowed](kernel/ARCHITECTURE-SPEC.md#why-delivery-slowed)); that downside counts against a design whatever its hours.
- **Safer over cheaper (2026-11-23).** Extra hours are acceptable for the safer solution, within a measured bound.
- **The highest risk is measured first (2026-11-23).** P6's unproved settle-agreement diamond is assessed in depth, with measured spikes, before work builds on it.
- **No third rewrite (2026-12-08).** The owner's one wish: prevent the design and coding risks that led to the two rewrites. A risk found is understood to its root cause and consequences, and every design risk it opens is addressed before work builds on it.

## Conformance goal (2026-12-10)

- The goal is full conformance with BPMN 2.0.2 as CIB Seven `2.2.0` executes it: every behavior BPMN defines and CIB executes is designed now; Product 2 implements a subset first and the rest follows ("all will come"). Conformance means executing models as CIB does; drop-in replacement of CIB's Java, REST, plugin, persistence or administration APIs stays out ([PROJECT-DESIGN](PROJECT-DESIGN.md#cib-compatibility-and-polyglot-effect-execution)), variants CIB does not execute stay out, and a CIB difference from BPMN stays classified, not imitated.
- Every risky part of that goal gets its design, and a spike where the design is unproven, now, so Product 2 can safely select any subset and every later feature addition carries no rewrite risk from a new finding. A refused feature whose later admission could reopen core state, the commit invariant or a proved family is designed now to add later without that rework, or, where no such design exists, built before the proofs it would reopen. This decides build order only; it never removes a feature CIB executes from the goal.
- Full JUEL beyond the declared expression subset and Java support (delegates, classes, beans, Java-hosted script engines) are out: representing them in Lean has no benefit. Their behavior points (listener points, Service and Script Tasks) are designed with TypeScript handlers or the declared expression subset.
- T25 is re-premised: its "decided out" ([rewrite-2 proposal](REWRITE-2-PROPOSAL.md)) followed the [practical target's optional integrations](PRACTICAL-CIB7-COVERAGE-TARGET.md#optional-integrations-and-exclusions), a milestone scope. Execution and task listeners, external tasks and connectors are designed for in TypeScript form; Java delegates are out under the previous point.

## Working mode (2026-11-17)

- Decide autonomously in the session, but only after double-checking the premise of the decision (the findings) and the recommendation itself. Record the decision and its rationale, and report it.
- Push back, offer alternatives, or ask for a decision when warranted; escalate only a real blocker: something the owner would not like or expect and that changes the game.
- Every question put to the owner carries its rationale and a recommendation, each double-checked against the goal, these intents and the governing documents before it is asked: the owner usually follows the recommendation, so it must hold up (2026-11-30). A decision the governing documents leave to the root is decided, not asked.
- The owner delegates the owner items to the root (2026-12-08): the root double-checks each finding and recommendation, then decides and records the decision with its rationale; only an item the owner reserves explicitly is asked.
- When the owner says stop, stop every agent and background job, verify with the agent list that none runs, and wait.
