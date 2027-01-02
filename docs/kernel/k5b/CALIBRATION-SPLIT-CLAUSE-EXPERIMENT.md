# K5b calibration spike: split clause for `complete-without-element`

Spike branch `spike/k5b-split-clause` in `<session scratch>/a2/lw`, base `2a379666b5e7337eb4aa5e7958292c43f9190d8d`. Outcome: **design stopped by the hand census (H8, second form); nothing committed, nothing built, clone reset to base.** Wall clock 13:31:14 → 13:52 CET on 2026-12-20, so about 0.35 h measured.

## Design measured

- `Laws.IL.Declared` is renamed `Laws.IL.Sourced` (`(program.element? e).isSome ∨ BoundaryOf program e`, with `sourceType?_isSome ↔ Sourced`, Laws/IL/Types.lean).
- WellFormed gets `known : Known program s` with `Known.occurrences : ∀ o ∈ s.occurrences, o.continuation.body? = none → Sourced program o.element`. It reads the owner accessor `Continuation.body?`, so it adds no guarded case split outside `Continuation`'s owners. The continuation test passes.
- The MI-owned side is `Proofs.MultiInstance.InstancesSourced : ∀ o ∈ s.occurrences, ∀ body, o.continuation = .multiInstance body → Sourced program o.element`. It sits beside `AnchorsAwait`, on that relation's template (frame, occursAlongside, stores, closureAlongside, runOrder, pipelinePhases, initial, ops).
- The MI relation needs three things:
  - `InstanceReserved.awaited` gains an element fact (`looping : Sourced program element`);
  - `MultiInstanceOps.standAfter` gains `∃ loop, LoopOf program run.element loop` (its callers hold `Stands.looped`);
  - `BodyAlongside.begin` gains `program.sourceType? request.element = some sourceType`, which costs about 30 enumerating fillers.
- `Step.complete` reads the element fact from whichever clause applies.
- Saved patches:
  - `<session scratch>/a2/split/split-design-sketch.patch` is the census sketch: WIP plus contract edits, conflict markers resolved textually, never built.
  - `<session scratch>/a2/split/split-known-wip.patch` is the WIP as applied before the sketch edits.

## Hand census

Each producer of an occurrence and where its element fact comes from:

| Producer | Element fact | Clause |
|---|---|---|
| Flow `openJob` / `openBefore` / `openAfter` / `openFinish` | `declares` premise already on the Flow law | WellFormed |
| Subscriptions boundary / arm / start / `Signal.occur` boundary | `Reservable`, `BoundaryOf` | WellFormed |
| Timer rekinds (Subscriptions.lean:180) | `reservable` | WellFormed |
| Work timeout (Work.lean:153, 169) | `timeoutsOf` / `reservable` | WellFormed |
| Compensation handler job / occur resume | `standsHandler`, `PendingIn` | WellFormed |
| `Step.begin` / Step occur reserve | its own `sourceType?` check, pending | WellFormed |
| MI `openInstanceJob` (staged) / `openInstanceAfterJob` (anchor) | excluded by `body? = some` | MI's `InstancesSourced` |
| **Subscriptions `scheduleDelivery` (R-35, Feature/Subscriptions.lean:585; field `SubscriptionsOps.schedule`; filler Proofs/Step/Subscriptions.lean:318–325)** | **none: it reserves `item.element` for an arbitrary open item** | **gap** |

**Stop finding.** `schedule` reserves a `.delivery` job of `item.element` with `continuation := .delivery held.id`, so `body? = none`, and that job falls into WellFormed's clause. WellFormed cannot give `Sourced item.element` for two kinds of item:

- an MI after-job anchor's `.job` item (`JobPhase.Stands .counted` carries only `place.role = .job ∧ place.intoBody = true`, no element fact, State/Wait.lean:273);
- a wait item of a begun MI instance, whose occurrence continues into the body.

The base used `formed.itemDeclared member`, which the split removes. Closing the gap needs one of two things:

- (a) a premise on `SubscriptionsOps.schedule` that the item is a signalled wait or an arm. The Subscriptions law callers have it, as in `scheduleDelivery_hosted`. But it is a premise on another feature's law, so the brief's stop rule and the hub census's second form (H8) apply.
- (b) the MI anchor's element in WellFormed, which is the hub the original design already hit.

The variant that splits by "begun" instead of by continuation has the same gap (MI anchor items) and also adds a `PipelinePhases.startReserved` known binder, about 17 fillers.

**Verdict.** The split is strictly worse than the original design. Both need exactly one cross-feature premise: the original needs MI `standAfter` `looped`, the split needs Subscriptions `schedule`. The split also costs the MI relation, the `InstanceReserved.awaited` field and the `BodyAlongside.begin` binder. No hub-free design was found for this row. Recommendation: reclassify `complete-without-element` as X (H8) unless the owner accepts one premise. In that case take the original design with the `standAfter` `looped` premise (MI's own caller has `Stands.looped`), priced at about 0.5–1 h because its WIP is about 75 % done, against about 2–3 h for the split. I did not edit the register, since this is a spike.

## Tool census

`node scripts/hub-census.ts --base 2a379666b5e7337eb4aa5e7958292c43f9190d8d` run on the sketch (WIP plus `standAfter` `looped`, `InstanceReserved.awaited` `looping`, `BodyAlongside.begin` known, `SubscriptionsOps.schedule` item-site premise, `InstancesSourced` stub):

```
hub-census: 1 types with new strict (i) consumers outside their owner family, 0 new obligation fields, 0 vacuity facts changed, 1 producers with changed fan-in, 0 State producers added, removed or reclassified, 6 types with a changed shape, 4 retyped record fields, 7 law theorems with changed premises
```

Reading of the delta:

- **New strict (i) consumers.** `Laws.IL.Sourced` shows 0→8 because the rename defeats the census's base match, so this is the renamed `Declared` and not a new consumer.
- **Fan-in.** `signal` 85→86 with the new field `SubscriptionsOps.schedule`, which is the stop: a premise on Subscriptions' field.
- **Retyped record fields.** `standAfter`, `BodyPhases.begin`, `schedule` and `BodyAlongside.begin` (30 enumerating declarations).
- **Changed premises.** Seven `+declared` premises on `Laws.State` wellFormed laws: `begin`, `reserve`, `openJob`, `openHandlerJob`, `openSubscription`, `openSubscription_fired`, and `slots_wellFormed` (+exits, which is pre-existing from b89095e62). Callers sit in Proofs.Step, Proofs.Cancellation and Proofs.MultiInstance. These are State-law premises discharged by each feature's own IL fact, not cross-feature ones.
- **Stop criteria.** No new obligation field and `vacuity_discharge_uses` unchanged, but one premise change on another feature's laws (`schedule`). Full delta: `<session scratch>/a2/split/census-split.txt`.

## Measured hours

About 0.35 h (13:31:14 → 13:52) for: applying the WIP, the hand census of every producer, the sketch, the tool census, and settling the published row. The register prices the row at 2–4 h. That price is void: the row is not deliverable hub-free under either design, so the hours do not calibrate a delivery.

## Published row `~published-instance-not-begun` (Kernel/Publish.lean:100–126)

The error fires when `scopeName?` gives `.item body _` but no non-job occurrence of `body.element`, and no occurrence continuing into a body, stands in the instance's scope. In other words, the run lists the instance as active (`State.instanceIndex?`, State.lean:525) but nothing hosts it.

**Removal frames drop the run together with its scope: yes.**

- `Laws.State.Clear` `bodies` (Laws/State/Clear.lean:76): `after.slots.multiInstances = before.slots.multiInstances.filter (!(before.inside scope).contains ·.scope)`. `FeatureSlots.clear` drops a run through `clearRuns owner … inside` (State/Slots.lean:542, State/MultiInstanceRun.lean:197–208).
- Instance scopes are children of the run's body scope (`Placed`: `entry.parent = some run.scope`, Laws/State/Invariant.lean:637), so they go in the same subtree.
- MI's own leaves change the scope and the run in one expression: `setRun (state.leaveScope … scope) run` at Feature/MultiInstance.lean:471 and 519.
- So the scope→run direction is frame-safe.

**The row's direction (run → host) is not settled by frames.**

- `BodyAlongside.cancel : ∀ le s id, WellFormed program s → rel s → rel (s.cancelOccurrence le id)` takes an arbitrary `id`.
- `removeOccurrence` leaves only the scopes the cancelled occurrence owns, and an instance scope is unowned (`InstancesUnowned`).
- So cancelling an instance's host would leave the run listing a hostless instance. A relation "every active instance hosts its occurrence or a body-continuing job" fails its cancel frame.

**Evidence that no producer cancels an instance host:**

| Producer | What it cancels |
|---|---|
| Subscriptions boundary host (Feature/Subscriptions.lean:362) | The boundary host. Boundaries attach to the body's scope, not instances (Feature/MultiInstance.lean:11). |
| Propagation `cancelHost` (Feature/Propagation.lean:99) | The host of a caught boundary. The search skips boundaries for `role == .multiInstanceInstance` (Feature/Propagation.lean:402). |
| Compensation `run.leave` (Feature/Compensation.lean:303) | Only the Cancel boundary's owner (Feature/Propagation.lean:300), which is again the body. |
| Scopes `heldStart` (Feature/Scopes.lean:74) and Subscriptions reservations (Feature/Subscriptions.lean:366, 426, 457) | Unbegun reservations of starts and boundaries. |

- Staged instances are published by their staged job: `stageRequests` → `openInstanceJob` with `.multiInstance body`, so `hosts.find? (·.continuation.body?.isSome)` finds it.

**Finding.** The row is argued unreachable, but proving it needs a fact keyed on `Signal.cancel`'s argument ("never an instance host"). That is the hub census's fourth form, and the census gives `cancel` a fan-in of 12 fields in 7 records across 6 files. The other route is a premise on four features' cancel producers (H8). Keep the row S/argued, or reclassify it X (H4/H8). It is not closable by existing frames.

## Projections under the split pattern (unmeasured)

**`listener-take-without-source` (Kernel/Feature/Listeners.lean:191).**

- Producer: Flow (`emit`/`leaveBy`, and an after job's `released` set by `openAfter`). Reader: Listeners.
- The split pattern buys nothing, because no subclass of tokens is owned by a third feature that could take an owner clause. The clause would be "a queued flow token has some source, and an after job's anchor has `released.isSome`".
- Hub question: does `FlowOps.emit` need a premise from its caller (Step's leave) that the leaving occurrence has a source? If Flow's own fields carry it (`leaveSource` is `some` for element and body roles; `jobSource` for after jobs), the design is hub-free. If not, the premise lands on the Step/Flow boundary.
- Price: 2–4 h hub-free, or 1–2 h plus an owner decision if one premise is accepted. Unmeasured. A hand census of Flow's `emit` callers comes first: one census pass, about 0.3 h.

**`~published-scope-unnamed`.** Unnamed means not a root, not called, no owner, and neither an active instance nor a compensation context.

- The split fits here: a WellFormed clause "an unowned non-root, non-called scope is an instance or a context", divided into an MI-owned "an instance scope is listed active by its run" and a Compensation-owned "a context is listed by its run".
- Unlike the host direction above, the scope→run direction is frame-safe: runs go only with their body subtree (Clear.lean:76), and MI's leave removes scope and run together.
- The remaining risk is MI's `fill`/`leave` ordering and Compensation's `eraseRun` versus context leave (Feature/Compensation.lean:302).
- Price: 3–5 h unmeasured. This is the one row of the three where the split pattern looks hub-free on a hand pass. Calibrate it first, with a check-first census of `eraseRun` and `fill`.

## Gates

Skipped because nothing was committed: guard 25, the fast guard suite, `test:kernel`, the dispatch and composition scans, guard 8 pairing and the file ceilings. No Lean build was run. The clone is clean at the base. No push was made, since there was nothing to archive.
