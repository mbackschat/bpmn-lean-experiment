# Hub classes and why hubs escape detection

A working record (2026-12-11) of the shapes a hub can take, why the [hub census](ARCHITECTURE-SPEC.md#hub-census) missed one for six design rounds, and how a design is checked against every class until the census measures them. The census's three forms remain the binding adoption gate; the classes beyond them are checked by hand, and become binding only when a guard or the [census tool](../../scripts/hub-census.ts) measures them and the owner approves the change to the gate.

## Why this matters

Both rewrites came from design debt found late: a mechanism that made every feature carry a cross-cutting obligation ([why delivery slowed](ARCHITECTURE-SPEC.md#why-delivery-slowed); [No new hubs](../OWNER-INTENTS-REGISTER.md)). K5b's footprint lemmas unfold hook bodies ([PLAN](../PLAN.md), K5's split), so a hub found after K5b is paid in rewritten proofs. A hub is cheapest to remove while its contract has few consumers.

## Classes

| Class | What makes it a hub | Example or evidence | Detection |
|---|---|---|---|
| H1 New case in a type consumed outside its owner | Every consumer must learn the case | `ActivationRole`, guarded with a site budget | Census form 1 (tool); exact count by the dispatch guard |
| H2 New kind of obligation per hook or law field | Every filler or caller must supply it | R-01 round 2's `WellFormed` clause tying an instance job to its reservation | Census form 2 (tool counts new fields only; a premise added to an existing field or a changed field type is checked by hand) |
| H3 A fact proofs dismiss becomes possible | Every dismissing proof reopens | R-01 round 1: run-order numbering made `NumberedInOrder` false | Census form 3 (tool counts emptiness and absence facts only) |
| H4 Over-wide law field | A field quantifies over a whole open type while its feature produces a subset, so a fact relating that value to another input has no owner, and the first row needing one puts a premise on every filler | The item-opening fields `FlowOps.openJob`, `WorkOps.openItem`, `SubscriptionsOps.openItem`, `PropagationOps.openItem` and the two `rekind` fields accept any item kind on any anchor (R-01 round 6) | By hand; sweep 2026-12-11 |
| H5 Independently chosen coupled inputs | A primitive takes parameters whose valid combinations are restricted, but each caller chooses them separately, so the restriction is every caller's promise | `State.openSubscription` takes the item kind and the anchor's role separately | By hand; sweep 2026-12-11 |
| H6 Facts a registered row will falsify | Admitting the row breaks a fact other proofs rely on; keeping the fact means telling the new state apart at every use site, which needs provenance from other features | R-01's held instance falsifies `UnbegunUnlooped` (`Kernel/Laws/MultiInstance/Rules.lean:236`) and "a job anchors a job-role occurrence" | By hand per design; row × fact sweep 2026-12-11 |
| H7 Invariant-preservation burden | A feature-specific clause in a shared invariant must be preserved by every mutator of every feature | Clauses of `Laws.State.WellFormed` | By hand; sweep 2026-12-11 |
| H8 Runtime check resting on argued unreachability | A placeholder whose unreachability is unproved, or provable only with premises on other features; the owner rule makes such a design not hub-free | R-01 rounds 3–5; the `semanticFailure .invariant` sites | By hand; classification sweep 2026-12-11 |
| H9 Unguarded type consumed outside its owner | A new case reaches every consumer silently | Candidates in the sweep | Census tool's strict-hub column, by hand for guard status |
| H10 Record with many fillers | A new field forces a fill in every filler | `FrameAlongside` (9 fillers in R-01 round 4) | By hand; sweep 2026-12-11 |
| H11 Parallel dispatchers | Several functions must change together for every new kind, phase or signal | `JobPhase` was matched in `fireJob`, `Host.publicJob`, `trigger_keeps` and `Run.jobFields` until it was guarded (2026-12-11), its publishers now reading `State.Wait`'s `side` and `mapFlows` | Dispatch guard with a scratch owners entry; sweep 2026-12-11 |
| H12 Broad write set | A state component many features write directly needs a frame lemma per writer | D10's widened `rekindItem` write set | By hand; sweep 2026-12-11 |
| H13 Import hub | A module everything imports makes every change rebuild and re-check everything | Guard 15's declared hubs and modules at its cap | Guard 15; sweep 2026-12-11 |
| H14 Option reach | A profile option read by many features makes each new option touch them all | IL options | By hand; sweep 2026-12-11 |
| H15 Coupling outside the kernel | The runner, host or platform mirrors kernel rules per feature, so every feature changes them too | The CIB runner's numbering rules (`CibSevenOccurrences`) | By hand; sweep 2026-12-11 |
| H16 Schedule-bound proof | A law valid under one ordering profile only breaks when a row brings the other into play | `declarationDepthFirst` against `orderInvariant` | By hand; sweep 2026-12-11 |
| H18 Producer fan-in | A fact keyed on a producer's arguments costs one premise per law field that produces it | 19 fields produce `Signal.complete` and six open items; R-01's anchor fact needed a premise on each opener | Census form 4 (tool's `# fan-in` section) |
| H19 A flag read as a classification | A field set for one reason is read elsewhere as meaning another, with no fact behind it, so a feature setting it for a new reason changes behaviour silently | `passive` read as "Event Sub-Process start" and `attachedTo` as "Event-Based Gateway arm" (`Kernel/Feature/Subscriptions/Conditions.lean:98-106,208`, `Kernel/Feature/Subscriptions.lean:381-384`) | By hand; sweep 2026-12-11 |
| H20 A broken relation published as a refusal | A mismatch that should be an invariant failure becomes a stable `.rejected` code, hidden from review and failure accounting | `not-a-signal-subscription` and its siblings (`Kernel/Feature/Subscriptions.lean:312-338`) | By hand; sweep 2026-12-11 |
| H17 Mirror representation | A stored copy of a derivable fact must be kept equal by every writer | D10 candidate B: an `OpenItem` field mirroring the `after` job's flow, not adopted | Guard 4 for enumerations; by hand for stored copies |

Defaults on coupled parameters (`reserve … (role := .element)`) are an instance of H5: a new caller inherits the common case and the census counts no site.

## Sweep findings 2026-12-11

Three read-only sweeps and one calibration gave these dispositions (verified by the root where marked); the [conformance risk register](CONFORMANCE-RISK-REGISTER.md#open-work) tracks the work.

| Finding | Class | Disposition |
|---|---|---|
| The opener and rekind law fields accept any kind on any anchor and element; nine runtime checks pay for it, three of them carrying a proof's premise (verified) | H4, H8 | Opener reshape P landed before K5b (owner): every field states one kind's payload, `WellFormed.sited` places each kind, four checks are proved unreachable; a Conditional's category stays open |
| A job's phase against its element's flows | H4, H8 | P proves `before` and `finish`; the `after` fit rests on admission and on `.complete`'s producers (verified: a Link completes with its catch's flows) |
| A firing against its item's kind; host and passive flags against the element | H5, H19, H20 | The site value landed (2026-12-11): an open item stores a guarded `ItemSite` (owner budget 6 Lean and 6 TypeScript) from which its host, passivity and counter role are read, `boundary-without-host` is gone, and `ItemsSited`'s `SiteFits` proves `trigger`'s site checks unreachable but a queued `.fire` at a wait site, unconstrained as before. The dispatch lemmas (A3) landed (2026-12-12, `ee75e8fa0`): `FireSound` states every open item under a queued `.fire` fits its firing (`Laws.State.FiredFits`), `SiteFits` keeps jobs at job sites, and the two fire law fields are stated over their one product each (Subscriptions' Conditional firing, Propagation's broadcast), so `not-a-timer`, `not-a-message-subscription`, `not-a-signal-subscription`, `not-a-conditional-subscription`, `job-not-due` for a non-Timer firing and `activity-message-without-message` are proved unreachable and kept as checks; `activity-timer-without-timer`, `activity-signal-without-signal` (element identifiers unique across elements and boundaries) and `activity-condition-without-condition` (a Conditional's category) stay unproved |
| Which occurrences and flows a queued `.complete` may name | H18 | One spike with R-01's `held-instance-not-first` |
| R-37, R-06, R-07 and R-N4 need facts of R-01's shape | H6 | R-37 and R-06 begin fresh (owner); R-07 and R-N4 through P's clause |
| The Temporal host owns the kernel's state codec, against the module table (`IL.Codec` owns `State`; verified) | H15 | The codec moved into the kernel (owner, 2026-12-12): `packages/kernel/src/state/codec.ts`, TypeScript only under guard 8's one named exemption, its oracle a round trip over every corpus scenario's committed states and a compile-time check that the wire covers every State field ([state-codec.test.ts](../../packages/differential/test/state-codec.test.ts)) |
| Guard 4's host clause (the host imports only the contract types and the host interface) is checked for no host: the Temporal host imports about 95 names from the kernel's package index, about 70 of them in `population-port.ts`, which drives the population's fan-out machinery (2026-12-12) | H15 | Define the host interface before enforcing the clause, since the population drive would cross it; unmeasured |
| `BranchSchedule` unguarded, read across 11 families (verified) | H9, H16 | Guarded (2026-12-12) at its measured sites (owner), 35 Lean and 35 TypeScript, with `TakeOrder` at 1 and 1. Schedule-neutral queries not built (2026-12-12 design, read-only): K5b's ordering proofs hold under `orderInvariant` only (`Proofs/Concurrency.lean:253`), so a query layer would move five feature sites (`consumed`, `queued`, `retainedBefore`, `queueInstances`, `ownReceivers`) into one derived `Hooks` record without removing a proof case, and four sites (`continuing`, `parksOnly`, `newlyReady`, `ending?`) are behaviour a query would only rename; reopen on a third schedule, a proof lane over both schedules, or a change to Step's queue discipline, at about 2–3.5 agent-hours (unmeasured, scaled from R-70), never as a `Ctx` field Step fills (H4) |
| Frame obligation matrices (`FrameAlongside` 15 fields × about 13 properties, verified; `HookContract` 38 fields) | H10 | Calibrate derived frame instances before K5b |
| Modules at guard 15's cap grew from 27 to 59; `State` reaches 274 of 358 modules | H13 | A transitive-cone measure for guard 15 |
| `JobPhase` and `Token` unguarded before their planned cases | H9, H11 | Both guarded (2026-12-11) at their measured sites (owner): `JobPhase` 5 Lean and 4 TypeScript, `Token` 4 and 3 |
| The CIB runner re-derives kernel numbering per element kind | H15 | Owner decision later: publish the reservation cause, or accept |
| CIB modification adds inner instances, breaking `SnapshotFixed.count` (verified); A5b's held body; migration's program transport | H6 | Constraints on K5b's statements |
| 84 of 97 core runtime checks rest on argued unreachability, 37 of them across features (sweep count; the root verified the three job checks) | H8 | P retires the opener-dependent ones; the rest are classified for K5b's settle work |
| `HookContract.outflow` admitted a raised leave its one caller never hands it, a runtime check paying for it (A5) | H4, H8 | The field takes `leave ≠ .raised`, which `Step.continueAfter` discharges by its own match (2026-12-12); `outflow-of-raised-occurrence` is unreachable and kept. The premise is not on `LeavesFrom`, which every queued completion, a raised one included, must meet. A raised Multi-Instance instance still continues nowhere: a body boundary's catch reaches that arm, and R-12 owns the uncaught end |
| `QueueSound.arm`/`armGateway` and `HookContract.arm`/`armGateway` dropped the element the producers' Ops fields state of their host (A8) | H4 | The clauses state the host is of the armed element (2026-12-12), discharged from the Ops fields and, for a gateway, from `GatewayOf` with `parkedRecord`; `CountersEntered` takes `HookContract.arriveMultiInstance`'s `header.id = occurrence.element` to keep its arming sound. `arm-without-envelope` and `arm-gateway-without-gateway` stay unproved: the element clause does not say the element has an envelope or is a gateway, which needs a program-indexed queue clause beside `RaisesSound`, one more premise on the Work, Scopes and Multi-Instance arming fields, and about 30 `WellFormed` constructions (about 2–4 h, unmeasured) |

## Why the census missed H4 for six rounds

- The census measures what a change adds (new cases, new fields, newly possible facts). An over-wide contract adds nothing: it is already there, and it costs nothing until a row needs a fact the contract leaves unowned.
- The tool counts consumption of types, not ownership of relations between values; `OpenItem` showed as heavily consumed, which says nothing about who may pair an item kind with an anchor.
- The tool misses a premise added to an existing field and a changed field type; the round reports said so, and the manual census done by the implementer of a design is anchored on that design.
- The earlier sweep for existing hubs used the same three forms, so it shared the blind spot.

## Why R-01's design rounds failed (2026-12-11)

- The residue moved instead of disappearing: run-order numbering, then a job-counter anchor with a looked-up reservation, then runtime checks, then provenance by search, then a shared anchor whose kind-to-anchor fact needed premises on four features. A residue that moves is the signal of an unsound mechanism; it was read as progress for four rounds.
- R-01 creates a state existing facts declare impossible (H6). Every round kept those facts and told the new state apart at the use sites, which always needs provenance, obtained by search, by a premise on other features or by a runtime check.
- Facts keyed on the anchor (its `continuation := .multiInstance`, set only by Multi-Instance) were provable by the owner's own operations; facts keyed on an item's kind were not, because of H4.
- Each brief started from the previous sketch, carrying its assumptions, placeholders and guard debt forward, and named the options ruled out rather than the facts the new state breaks.
- Designs were built first and censused after; a paper census of who must establish each fact would have exposed the hub before code.
- A public law was presumed to over-claim and defended with runtime checks; round 6 found it true. Whether a law over-claims is checked against its statement before a design works around it.

## How a design uses this from now on

1. A design spike's brief names the facts the new state breaks (H6), the owner of each and every operation that establishes or could break it, before any code.
2. Before building, the spike checks its design against every class above on paper and states, per class, none or the finding; after building, it runs the census tool and the manual forms.
3. Facts are restated inside their owner so the new state is an admitted case, rather than told apart at use sites; a fact keyed on a value some other feature may choose (H4, H5) is a hub until an owner alone establishes it.
4. A route whose residue moves to a new check or premise is stopped at once.
5. Sweep findings, verified, are recorded here with their disposition; a class enters the census tool or a guard when it can be measured, and the gate in [the hub census](ARCHITECTURE-SPEC.md#hub-census) changes only with owner approval.
