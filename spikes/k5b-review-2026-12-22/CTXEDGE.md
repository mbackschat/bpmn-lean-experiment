# K5b calibration: the compensation-context edge (2026-12-22)

## Verdict

Stopped by the second stop trigger. The run started at 08:50:43 and stopped at 09:08:11, about 18 min of the 2.5 h line.

The narrow edge holds at the C5 witness: `NestsC p s4` is proved through the real `Step.step` results, and the edge's entry by Compensation's handler entry is proved. Then the corpus search found a reachable admitted state that neither reason C nor the edge places, and that state is not the C5 shape. I made it exact in Lean, stopped, and ran nothing after that: no census, no removal bridge, and no orderInvariant `dropWithin` test.

The new shape: under `localValues = .activityLocals` (the `cibseven-2.2.0` profile), a Compensation throw stands its own frame (R-16). It queues its run in that frame, so every compensation context it begins stands directly under an Event's scope occurrence.

- The corpus has 2,161 such parent pairs in 101 admitted scenarios. All of them run under `declarationDepthFirst` with `activityLocals`.
- Reason C's `NestedInv` (`step_nested`, `reaches_nested`, `HookContract … NestedInv`) carries no `orderInvariant` premise. It is therefore false on admitted CIB-profile programs, with or without the edge.
- The `orderInvariant` domain has no frames:
  - admission refuses `localValues = activityLocals` outside `declarationDepthFirst` (`Kernel/Admission/Profile.lean:123`, `unclaimed`);
  - `Program.framesElement` is `false` under `outputSet` (`Kernel/IL/Types.lean:944-947`);
  - the corpus shows 0 frame pairs on `orderInvariant`.

**Recommendation for the root.** Restrict reason C's `NestedInv` and its contract to programs with `branchSchedule = .orderInvariant`, then resume this calibration at item 3's `dropWithin` test and item 4.

- Why it fits: every K5b consumer of the removal bridge already carries that premise (`EqualComposed.lean:638`, `EqualLawful.lean:155`, `EqualFire.lean:56`), and admission makes that domain frame-free.
- What would tip it the other way: the owner wanting `NestedInv` as a statement about CIB-profile programs. That needs a frame edge: a context directly under the frame of the throw whose run holds its record. Group subject contexts (301 pairs, `handler:false`) would need it too, so it is not narrow.
- Cost: unmeasured. It is a binder change on `step_nested` and `reaches_nested`, and their callers owe the premise.

## The stop: program, stimuli and state

- Scenario: `scenarios/open-rows/compensation-eligibility/completed-then-throw.scenario.json`, profile `cibseven-2.2.0`, compiled by the project reader (`review-c/leaves/dump.ts`).
- Fixtures: `spikes/k5b-ctxedge/fixtures/completed-then-throw.{program,stimuli}.json`.
- Model: root-level `UserTask_Work`, `UserTask_TimedOut`, `Gateway_Merge`, then the untargeted throw `IntermediateThrow_All`, `UserTask_After`, `EndEvent_Done`, with handler `UserTask_UndoWork`.
- Stimuli: start, then complete `UserTask_Work`. That is the first two inputs of four.
- States: `s1` and `s2`, the committed results of `Step.step Registry.hooks p` (`ran1`, `ran2`).
- At `s2`, the scope tree is:
  - `root`
  - under it, the scope occurrence of `IntermediateThrow_All`, owned by the throw's occurrence (`State.eventFrame p holder = true`)
  - under that, `UserTask_UndoWork`'s context
- The run `IntermediateThrow_All` holds the record (subject `UserTask_Work`, handler `UserTask_UndoWork`) running in that context.
- `ilParent UserTask_UndoWork = none`, and `compensationEsp p IntermediateThrow_All = false`.

The CIB twin of the witness, `throws-parent-activity.scenario.json`, shows the same placement (`review-c/ctxedge/beyond-2.log`):

- At state 3, `EventSubProcess_Group`'s handler context stands under `IntermediateThrow_All`'s frame.
- At state 4, `UserTask_UndoTask` stands under `IntermediateThrow_FromEsp`'s frame, which is not under the Event Sub-Process directly.
- The standards witness instead places it directly under the Event Sub-Process.

Lean evidence, in `spikes/k5b-ctxedge/CtxEdge.lean`, namespace `K5bCtxEdge.Frame`:

| Theorem | Statement |
|---|---|
| `admitted` | `AdmissionRegistry.admit p = none` |
| `options` | `localValues = .activityLocals ∧ branchSchedule = .declarationDepthFirst` |
| `ran1`, `ran2` | the openings, the real `Step.step` |
| `shape` | as stated above, including that the run in the frame holds the record running in the child |
| `before_nests` | control: `Nests p s1` |
| `not_nestedC` | `¬ NestedKeyC p s2`: no `PlacedIn` case places the child (both continuations decided), and the edge's Event Sub-Process condition fails |
| `not_nested` | `¬ NestedKey p s2` |

The mechanism is `Feature.Propagation.throwCompensation` (`Kernel/Feature/Propagation/Throws.lean:40-49`), which queues `.compensate (state.ownScope occurrence.id occurrence.scope) …`. Its doc comment reads: "The run lies in the throw's own frame (R-16)". Compensation's `beginHandler` then enters the context under `run.scope`.

Why earlier work missed it: the hubs calibration swept only `orderInvariant` scenarios (`review-c/hubs/corpus-hubs.ts`, `if (… branchSchedule !== "orderInvariant") continue`). The leaves calibration did not check `NestedKey` corpus-wide.

## Item 1: design (verdict: designed, fact (a))

The design is in `spikes/k5b-ctxedge/CtxEdge.lean`, namespace `K5bCtxEdge`. `EnteredUnderC program runs holder child` keeps reason C's `intro` unchanged and adds one case:

```lean
| context {id esp : ElementId} : child.element = some id → (program.element? id).isSome = true →
    handles program id = true → holder.element = some esp → compensationEsp program esp = true →
    ContextHeld runs holder child id → EnteredUnderC program runs holder child

def ContextHeld (runs : List CompensationRun) (holder child : ScopeOccurrence) (id : ElementId) : Prop :=
  ∃ run ∈ runs, run.scope = holder.id ∧ ∃ record : Compensable,
    (run.running[child.id]? = some record ∨ ∃ completion : Issue, run.pending[completion]? = some record) ∧
      record.handler = some id
```

`NestedKeyC` reads `s.slots.compensation.runs`.

- **Where the fact comes from:** (a), the Compensation-owned run in the holder, which is what `RunsOps.enter`'s `RecordAnchor` reads.
- **Why pending is admitted:** `beginHandler` enters the context while the record is pending. `RunsOps.enter` demands the invariant right after `enterScope`, and `advance` and `ready` move the record to `running` under the context's key only afterwards (`Kernel/Feature/Compensation.lean:266, 331, 425-427`).
- **What it excludes:** group subject contexts (`handler = none`), and every holder that is not a Compensation Event Sub-Process.
- **Shape cost:** `EnteredUnder` gains a `runs` argument, and `NestedKey` starts reading a slot. Every `Nests` frame lemma (`Shrinks`, `Nests.same`, `put`, `queue`, `enter_nests`) needs a runs clause. That cost is not measured.

## Item 2: the witness (verdict: proved)

The theorems are in `spikes/k5b-ctxedge/CtxEdge.lean`, namespace `K5bCtxEdge.C5`. The openings `ran1`–`ran4` are the real `Step.step` results on the C5 fixtures in `spikes/k5b-leaves/fixtures/`. It took 08:57:54–09:00:33, three elaborations of about 10 s each.

| Theorem | Statement or outcome |
|---|---|
| `nestsC` | `NestsC p s4`: the edge places the C5 pair; `ScopePlaced` holds, decided |
| `before_nests` | `Nests p s1 ∧ Nests p s2 ∧ Nests p s3` (kept) |
| `before_nestsC` | the same for `NestsC` |
| `not_nested` | `¬ NestedKey p s4`: reason C alone still fails, so the pair is placed by the edge only |
| `edge_only` | any `EnteredUnderC` of the C5 child under a holder that no `PlacedIn` case fits is the edge, with its holding record |
| `held4` | positive control: the holding record is read off `s4`'s run (subject `UserTask_Task`, handler `UserTask_UndoTask`, running in the child, `record4_shape`) |
| `control_no_record` | negative control 1, **refuses as required**: `¬ EnteredUnderC p [] holder child` (same context, same Event Sub-Process holder, no run) |
| `control_other_handler` | negative control 2, **refuses as required**: `¬ EnteredUnderC p [otherRun] holder child`, where the same run's record running in the child has handler `UserTask_UndoGroup` and nothing is pending |
| `control_not_esp` | negative control 3, **refuses as required**: the same runs, but the holder's element is `UserTask_Pause`, which is not a Compensation Event Sub-Process |
| `control_reparented` | reason C's control, kept: a holder of `SubProcess_Group` places the child by `intro` (`inside`) for both continuations |

Command: `nice -n 10 timeout 1800 ./scripts/lake.sh env lean spikes/k5b-ctxedge/CtxEdge.lean`. The logs are `review-c/ctxedge/e-1.log` to `e-7.log`, and the final run (e-7) exits 0 with no `sorry`.

Axioms: every witness theorem depends on `[propext, Classical.choice, Quot.sound]` plus the `native_decide` auxiliaries of `pair`, `i1`–`i4`, `s1`–`s4`, `child`, `holder` and its own decisions. `control_no_record` and `control_other_handler` add those of `edge_only`'s decisions.

## Item 3: preservation (verdict: producer proved; writers enumerated; `dropWithin` breaks the edge as stated, reachability untested)

The proofs took 09:00:33–09:02:02. All three lemmas are in namespace `K5bCtxEdge` and depend on `[propext, Classical.choice, Quot.sound]` only.

| Theorem | Statement |
|---|---|
| `enterContext_nestsC` | Compensation's handler entry, `State.enterScope handler scope record.snapshot.toList none` (`Feature.Compensation.beginHandler`, `some handler` branch, `Kernel/Feature/Compensation.lean:266`, found by write site), keeps `NestsC`. Its premises: `WellFormed`, `NestsC`, the parent stands, `handles handler`, the holder is a Compensation Event Sub-Process, and a run in the parent holds a pending record with that handler (`RecordAnchor`'s handler disjunct). `occursIssued` is reason C's existing premise of `enterScope_nests`, whose supplier is D3 (`ReservationsClaimed`). |
| `enter_nestsC` | `enter_nests` with the edge, for a writer that keeps the runs. |
| `runs_nestsC` | A writer that changes only the runs keeps `NestsC` if every standing pair keeps `ContextHeld`. This is the obligation each run writer owes. |

`enterContext_nestsC` is not applied at the reached pre-entry state. That state lies inside `s3`→`s4`'s closure and is reachable only by copying a step prefix.

Writers of `slots.compensation` runs, found by write site:

| Writer | Removes the holding record while the context stands? | Status |
|---|---|---|
| `putRun` via `advance`'s `storeRun` (`Compensation.lean:331`) | No: the record moves from pending to `running[context]` | By reading; needs a Compensation slot fact: the record `beginHandler` returned with the context is the one stored under it |
| `putRun` via `ready`'s `storeRun` (`:425-427`) | No: `pending.erase completion`, `running.insert context record` | By reading, same supplier |
| `startRun` in `compensate` (`:386`) | No: a new key `{scope, trigger}` | By reading; key uniqueness is Compensation-owned (`RunKey` comment, #103) |
| `removeRun` via `advance`'s `eraseRun` (`:302`) | Only when pending and running are empty, so no record is held | By reading |
| `unholdContext` via `leaveContext` (`:190-191`) | No: `leaveScope context` runs first | By reading |
| `unholdContext` in `ready`'s end (`:430`) | No: `holdEnd` left the context first (`:228-229`) | By reading |
| `dropScopes` via `FeatureSlots.clear` in `leaveScope` (`Kernel/State/Slots.lean:544`) | Drops only runs whose scope is in the left subtree, and the context (a descendant) leaves with it | By reading; premise: `inside` is the standing subtree (`State.inside`, `Tree.lean:36`), not verified |
| `moveRuns` in the commit rename (`Kernel/State/Rename.lean:126`) | Renames run and context keys | **Unverified** that it renames them consistently with the scope keys |
| **`dropScopes` via `Compensation.dropWithin`** (`Compensation.lean:437`), called by Propagation's `hooks.dropRuns` at an interrupting catch (`Propagation.lean:115, 309, 414`) | **Yes** | See below |

**The `dropWithin` sequence, by reading:**

1. A handler context stands under a Compensation Event Sub-Process occurrence.
2. An Error raised elsewhere is caught by an interrupting catcher whose scope occurrence contains that holder.
3. `searchScopes` or the boundary path calls `hooks.dropRuns ctx occurrence.id state` (`Compensation.dropWithin`), which drops every run in the subtree at once ("its interruption is still queued").
4. The raise hook returns with the interruption queued. The context still stands, but no run holds its record, so `NestedKeyC` is false at that hook-output state, which `HookContract … NestedInv` covers.

Consequences:

- The edge, stated as a hook-boundary invariant, is unsound across Propagation's raise unless the queued interruption is admitted as a justification. That would be a premise on Propagation's producers: form 4, a hub.
- Two alternatives are unmeasured: a kernel order change (drop the runs when the interruption removes the scopes), or a static case condition.

Reachability is untested:

- My model `review-c/ctxedge/models/drop-root-error.bpmn` adds a parallel failing branch and a root-level interrupting Error Event Sub-Process to the witness.
- Under `bpmn-2.0.2` it is refused (`profile.interruptedScopeEnd.terminated`).
- Under `cibseven-2.2.0` it is admitted, but its contexts sit under the throw's frame (the stop shape), not under the Event Sub-Process.
- The corpus shows 115 `dropWithin` calls and 0 contexts orphaned under a Compensation Event Sub-Process.
- The next test, not run because of the stop: set that compiled standards program's `options.interruptedScopeEnd` to `"completed"`, a value every schedule admits (`Profile.lean` comment). Then rerun `review-c/ctxedge/probe.ts` on it.

## Item 4: removal (verdict: stopped, not measured)

Not started. What reading and the probe give:

- `MayRemove.begun` (`Kernel/Laws/Flow/Walk.lean:439-444`) needs a thrower `t` with `Compensates t`, `HandlersOf t handler` and `MayRemove region t`.
- Fact (a) names the handler, not the thrower. The thrower is `run.trigger.element`. That `t`'s IL parent is the holder's element, and that `HandlersOf t record.handler` holds, both come from the `.compensate` signal's scope and trigger. Those are produced by `Propagation.throwCompensation`.
- So the removal half needs design (b): form 4 by reading, not measured.
- The probe shows that every one of the 20 edge pairs has a direct compensation thrower in the holder's Event Sub-Process, and a run in the holder triggered by an element of that Event Sub-Process.
- No existing proof links run records to `HandlersOf` (`HandlersOf` appears in `Proofs/Concurrency/EqualLawful.lean:128` and `Paired.lean:450` only, statically).

## Item 5: census (verdict: not run, stopped)

`node scripts/hub-census.ts --base d37321b9f8ca84b0dd59bd786a7db51f3175fe8f` was not run. The delta is spike-only (`spikes/k5b-ctxedge/`, outside `Kernel/`), so by the earlier gates' experience every count would be zero. An as-if-landed census of the `EnteredUnder` shape change is still owed.

New premises the design introduces, with their suppliers:

| Premise | Supplier | Class |
|---|---|---|
| `ContextHeld`, at entry | Compensation (`RecordAnchor` in `RunsOps.enter`) | owner |
| `ContextHeld`, across run writers | Compensation (a slot invariant linking `running` keys to standing contexts) | owner, costly per the README (over one agent-day) |
| `ContextHeld`, across `dropWithin` | Propagation (the queued interruption) | **hub (form 4)**, unless the kernel order changes |
| `occursIssued` | D3, `ReservationsClaimed` | State, existing |
| Thrower fact for `MayRemove.begun` | Propagation's `.compensate` producer | **hub (form 4)**, by reading |

## Item 6: search (verdict: searched; it found the stop)

`review-c/ctxedge/probe.ts` runs every admitted corpus run plus the extras on a copy of the built TypeScript kernel. The copy is instrumented at every signal dispatch, every micro-step, every commit, and `dropWithin`. The copy was deleted after the runs; it is rebuilt by copying `packages/kernel/dist` of the clone (built 2026-12-22 08:20, after the last `packages/kernel/src` commit `0df2561fb`) and applying the three patches quoted in the probe header.

Placement uses the hubs calibration's `LiesIn` approximation. That approximation over-approximates Lean's `LiesIn`, so "unplaced" is sound for reason C.

Command: `nice -n 10 timeout 900 node --max-old-space-size=1024 review-c/ctxedge/probe.ts review-c/ctxedge/kdist review-c/ctxedge/extra`. Outputs: `probe-1.out` and `probe-2.out` (the latter with the option classification), both exit 0.

| Measure | Count |
|---|---|
| Runs swept | 1,956 admitted (reader-refused 9, admission-refused 363), 0 thrown |
| States checked | 269,960 |
| Parent pairs | 120,854 |
| Unplaced by reason C | 2,181 |
| Edge-shaped pairs (Compensation Event Sub-Process holder, handler child) | 20, in the 3 known `-standards` scenarios: `throws-parent-activity` 4, `esp-consumes-one-of-two` 4, `region-parallel-stops-with-the-last` 12 |
| Edge-shaped pairs held by a record running in the child | 20 at every checked state |
| Held by a pending record only | 0 |
| Orphaned (no holding record) | 0 |
| Beyond the edge | 2,161, all `declarationDepthFirst/activityLocals` with the holder an Event's owned frame |

The 2,161 split as follows: 947 Activity handler contexts, 913 Scope handler contexts and 301 group subject contexts. They occur in 101 corpus scenarios plus the CIB variant of my extra model. None is under a non-Compensation Event Sub-Process, and none is on `orderInvariant`.

Zero-hit shapes, untested:

- an orphaned edge context (the `dropWithin` sequence);
- a pending-only holding record at a micro-step boundary;
- edge pairs under `orderInvariant` with `interruptedScopeEnd = completed`.

## Premises assumed but not verified

- That the TypeScript kernel's states equal Lean's for the probe's counts. Lean confirms the stop and the C5 witness independently.
- That `State.inside` is the standing subtree.
- That the commit's `moveRuns` renames run scopes and running keys consistently with the scope keys.
- That `orderInvariant` admits `interruptedScopeEnd = completed`. This is read from the `Profile.lean` comment, not tested.
- That restricting `NestedInv` to `orderInvariant` suffices for every K5b consumer. This is read from the three cited premises, not enumerated.

## What remains to land the edge (unmeasured)

Each item would be a separate decision or measurement.

1. The root decides `NestedInv`'s domain.
2. Land the case in `Kernel/Laws/State/Nested.lean`:
   - every `Nests` frame lemma gains a runs clause, and each phase of `Laws/Step/Nested.lean` must show that;
   - rebuilding `Proofs/Step/Contract.lean`'s cone (139 modules per the README) is the measured risk;
   - the spike's 3 preservation lemmas (about 110 lines) took about 1.5 min of edit-and-elaborate; the kernel version is unmeasured, a guess of 3-8 h.
3. The Compensation slot invariant for the run writers: over one agent-day per the README.
4. Settle `dropWithin`: test first. If it is reachable on `orderInvariant`, it is a hub or a kernel change.
5. The removal half, #422: form 4 by reading.

## Repository

| Item | Value |
|---|---|
| Branch | `spike/k5b-ctxedge` in the clone, from `d37321b9f8ca84b0dd59bd786a7db51f3175fe8f` |
| `28a8223d61891fbe76c2f64b84b455cdcd9fe443` | the edge, its witness, controls and preservation lemmas |
| `79b6d44f4e2953649ccdff8eafae35f8da608553` | the frame counterexample and fixtures |
| Archive | `git -C ../../archive.git rev-parse refs/heads/spike/k5b-ctxedge` = `79b6d44f4e2953649ccdff8eafae35f8da608553` |
| Kernel modules edited | none, so no importer was rebuilt |
| Lean runs | `lake.sh env lean` on the spike file only, one at a time |
| Not run | full builds, `kernelRun`, JVM, Docker |

## Resume after the root's #422 decision (`NestedInv` restricted to `orderInvariant`), 2026-12-22

Resumed at 09:11:58 and ended at 09:31, inside the 45-minute budget. Same clone and branch. No Kernel module was built or committed. The as-if-landed census edit was made, measured and reverted; it is saved as `review-c/ctxedge/asif-landed.patch`. Every Lean run was `./scripts/lake.sh env lean` on one file, under `nice -n 10` and `timeout`. Logs `e-8` to `e-14` and `e-asif` are in `review-c/ctxedge/`.

### Item 1: `dropWithin` is reachable on the `orderInvariant` domain

**Verdict: reachable.** On an admitted `orderInvariant` program, the edge (`NestedKeyC`) is false at a closure state the relation reaches. The cause is that the raise's micro-step drops the run (`dropWithin`) while the handler context it held still stands, and the queued interruption removes that context only in a later unit.

**Model.** `models/drop-root-error.bpmn` is compiled under `bpmn-2.0.2` with two options changed: `interruptedScopeEnd = completed` (admitted under every schedule, `Admission/Profile.lean:117`) and `branchSchedule = orderInvariant`. `localValues` stays `outputSet`.

- `admit` returns `none` for it.
- Its `bpmn-2.0.2` reading with `terminated` is still refused (`profile.interruptedScopeEnd.terminated`).
- The fixture is `spikes/k5b-ctxedge/fixtures/drop-root-error-oi.*`.

**Probe** (`probe-3.out`): the full corpus plus the three extra models, with `dropWithin` instrumented for held contexts in the dropped subtree.

| Corpus | `dropWithin` calls under `orderInvariant/outputSet` | Calls with a held context still standing |
|---|---|---|
| Repository corpus | 3 | 0 |
| The constructed model | 1 | 1 |

In the constructed model's call, `UserTask_UndoTask` is left under `EventSubProcess_Group` with no run. The probe flags it ORPHAN twice: at `signal:raise` and at the micro-step.

The seven corpus calls with held contexts still standing are all `declarationDepthFirst/activityLocals`, that is, outside the restricted domain. They are 6 scenarios plus the CIB variant of the model.

The committed state is unaffected: the interruption removes the context in the same closure, and every commit checked keeps the edge.

The variant with `asyncBefore` on the root Event Sub-Process is refused (`job.asynchronous.eventSubProcess`). So under `orderInvariant` the orphan is a closure-interior state, not a committed one.

**Lean witness** (`namespace K5bCtxEdge.Drop`). The axioms are the standard three plus `native_decide` reads of the witness.

- **Prefix:** `s1`–`s5` are `Step.step`'s own results (`ran1`–`ran5`).
- **Opening:** the fifth input's closure is opened as `OpensAttempt`'s command form opens it:
  - `cleared`;
  - `advanceClock` (`clockedOk`);
  - `admitHead` (`admitHead_ok`);
  - the input's `microStep` (`opened`).
- **`reaches`:** `Reaches Registry.hooks ctx none … start u3.draining … a3` by three `fire` units, each the first enabled one.
- **`third_is_raise`:** the third unit is a queued `.raise`.
- **`admitted` and `scheduled`:** `orderInvariant`, `outputSet` and `completed`.
- **`orphan`:** `¬ NestedKeyC p a3`.
  - The child is `UserTask_UndoTask`, and its parent is the `EventSubProcess_Group` occurrence (`linked`, `shape`).
  - `.intro` fails by `Check.placed_complete`.
  - `.context` fails because `a3.slots.compensation.runs` is empty, while `a2`'s is not.
- **Controls:**
  - `around`: `NestsC` holds at `s4`, `a1`, `a2` and the committed `s5`.
  - `control_restored`: the same pair is placed by `.context` against `a2`'s runs, so the refutation rests on the dropped run alone.

**Cure A: a Propagation premise (form 4).** Relax `.context` to admit a context whose run was dropped because an interrupting catch has decided to remove an enclosing scope occurrence.

- **Why it is form 4:** the fact is the decided interruption still queued, which is Propagation's producer (the raise's `catchDecided`/`withdrawHeld` and the queued interruption). That is form 4, and so a hub.
- **Measured cone:**
  - the `SearchHooks.dropRuns` obligation (`Laws/Propagation.lean:56`) and its 4 use sites in `Laws/Propagation.lean` (`:362`, `:437`, `:530`, `:645`);
  - its discharge in `Proofs/Step/Contract.lean` (`:531`, `:564`, `:973`; 20 `dropRuns` mentions in that file);
  - the three Propagation call sites (`Feature/Propagation.lean:115`, `:309`, `:414`);
  - plus the queued-interruption fact's preservation at every signal-queue writer, which is the `allSignals` fan-in; that part is unmeasured.
- **Recommendation:** stop on it, per the census rule.

**Cure B: a kernel order change.** Make the raise's `dropWithin` withdraw the handler contexts its dropped runs hold, together with the runs, so that no context outlives its run. The alternative, deferring the drop to the interruption's removal, is excluded: the `PropagationHooks.dropRuns` doc comment (`Feature/Propagation.lean:58-60`) places the drop at the raise "so that a handler's leave queued before the interruption advances no run the interruption removes". Under `orderInvariant` any pick of layer 0 is admitted, so that leave can run first.

- **Measured cone, counted as `dropRuns|dropWithin` mentions per file:**

  | Module | Lean mentions | TypeScript pair mentions |
  |---|---|---|
  | `Feature/Compensation` | 6 | 7 |
  | `Feature/Propagation` | 6 | 6 |
  | `Laws/Compensation` | 4 | — |
  | `Laws/Propagation` | 18 | — |
  | `Laws/State/Summarized` | 3 | — |
  | `Proofs/Compensation/Registered` | 33 | — |
  | `Proofs/Compensation/Hooks` | 3 | — |
  | `Proofs/Compensation/Raise` | 2 | — |
  | `Proofs/Compensation/Roots` | 2 | — |
  | `Proofs/Step/Contract` | 20 | — |
  | `Registry`, `Laws/Registry`, `State/Summarized`, `Step/Stale` | 1 each | `registry`, `state/summarized`, `step/stale`: 1 each |

  That is 14 Lean files and 5 TypeScript files.
- **What it adds:** the writer then removes scope occurrences, so the removal-law family (`Shrinks`, `WellFormed`'s items and waits under the withdrawn contexts) joins the cone.
- **It changes behaviour:** a handler's waits leave at the raise's micro-step instead of at the interruption's. That needs a cold interpretation review and a relation-register entry before code.
- **Cost:** unmeasured, estimated above one agent-day, since it crosses the Compensation, State-removal and Propagation laws. It is not a hub by form, but it is a costly item under "no surprises".

**Recommendation:** neither cure inside this calibration. Cure A is a hub. Cure B is a semantic change that needs its own interpretation review.

The cheaper move to weigh first is a scope restriction: a refusal of a Compensation Event Sub-Process whose handlers' records an interrupting catch outside it may drop. It would be one admission code. It is unmeasured; it needs an owner decision because it narrows admitted models, and the forward-compatible-restriction rule asks for a stable refusal code.

### Item 2: the removal half (`MayRemove.begun`), measured

**Step lemma: proved.** `K5bCtxEdge.Removal.covered_context`, standard axioms, 30 lines.

- It defines `CoveredM`, which is `Covered` with `MayRemove` for `Removes`. Under the edge, `removes_of_run` (T55) can conclude only `MayRemove` for work in a handler context.
- It concludes `CoveredM program region anchor child` for any child with `child.element = some handler`, from one isolated premise:

  ```lean
  def Begun (program : Program) (region : Region) (handler : ElementId) : Prop :=
    ∃ thrower element, thrower ∈ program.elements ∧ Compensates program thrower ∧ HandlersOf program thrower element ∧
      MayRemove program region thrower.header.id ∧ element.header.id = handler
  ```

- It covers all five `LiesIn` cases, the `called` one through `MayRemove.called` over `.begun`.

**At the C5 witness: `Begun` proved from the program alone.** `K5bCtxEdge.C5Begun.begun` takes about 120 lines. The facts are:

| Fact | What it records |
|---|---|
| `compensates` | `IntermediateThrow_FromEsp` is a Compensation throw |
| `level` | `HandlerLevel` at `SubProcess_Group`, its inner-ancestor clause through a parent-chain completeness lemma, `within_chain` |
| `declared` | `DeclaredIn`, the handler among the level's children |
| `subject` | `UserTask_Task` names the handler |
| `HandedUp` | holds `.here` |
| `mayThrower` | `Removes.inside` for the region `{root := EventSubProcess_Group, inclusive := false}` |

Negative control: `undo_outside` proves `¬ Removes p region UserTask_UndoTask`. So the region removes the handler only through `begun`; the static IL nesting does not place the handler inside the Event Sub-Process.

**The missing premise, exactly:** the link from the run that holds the context (`ContextHeld`) to a `Begun` thrower. Stated as a run invariant: for every run, its `trigger.element` is a program element that `Compensates`, lies in the run scope's element, and has `HandlersOf` for every pending or running record's handler.

- **No current invariant supplies it.** `CompensationRun.trigger` is copied from the `.compensate` signal.
- **Its producers:**
  - `Feature/Propagation.lean:301` (a cancelled Transaction's boundary);
  - `Feature/Propagation/Throws.lean:48` (the Compensation throw);
  - `State/Removal.lean:295` (exit compensation).
- **Measured fan-in of `compensate`** (census baseline `census-base.out`): 14 record fields, 11 records, 7 files.

A premise keyed on those producers is form 4, so the removal half, as specified, needs a hub. That confirms item 4's reading by measurement.

Moving the static part into the `.context` constructor (a `∃ thrower within esp, Compensates ∧ HandlersOf` premise) moves the obligation to `beginHandler`'s hook law but does not remove it: the hook still needs the run's trigger to be that thrower. A purely static admission premise would avoid it; that is unmeasured.

### Item 3: as-if-landed hub census, restricted to `orderInvariant`

**Edit.** `EnteredUnder` gains a `runs : List CompensationRun` parameter and the `.context` constructor; `compensationEsp` and `ContextHeld` move into `Kernel/Laws/State/Nested.lean`; `NestedKey` passes `s.slots.compensation.runs`. The restriction to `orderInvariant` is a contract premise recorded in docs, not a shape, so the edit carries none.

Census output, `node scripts/hub-census.ts --base HEAD` (`census-asif.out`), verbatim:

```
# types delta
type	strict_i_sites	strict_i_files	groups	new_files	gone_files	shape
Kernel.Laws.State.EnteredUnder	-	-				+ctor context;~ctor intro;head
Kernel.Laws.State.NestedKey	0->0 (+0)	0->0 (+0)				body

hub-census: 0 types with new strict (i) consumers outside their owner family, 0 new obligation fields, 0 vacuity facts changed, 0 producers with changed fan-in, 0 State producers added, removed or reclassified, 2 types with a changed shape, 0 retyped record fields, 0 law theorems with changed premises
```

**Second pass.** I added the `runs` equality premise that the owner's generic preservation lemmas need: `Nests.shrink`, `Nests.same`, `Nests.put` and `Nests.queue`. The census still printed the same summary line (`census-asif2.out`).

**What the census counts.**

- `EnteredUnder` is below the types table's tier-L floor (broad consumers in fewer than 3 files), so no consumer row prints for it.
- It is consumed outside its owner only by `Proofs/Concurrency/Removal.lean:203`.
- `Nests` is consumed outside its owner only by:
  - `Laws/Step/Nested.lean`: 25 phase sites, each getting one more `rfl`, since no phase writes compensation runs;
  - `Proofs/Step.lean`;
  - `EqualCatch.lean`.

**Owner-file breakage.** Elaborating the edited `Laws/State/Nested.lean` alone (`e-asif.log`, no olean written) gives 7 errors:

- `Nests.shrink` (`:249`);
- `Nests.put` (`:280`);
- `Nests.queue` (`:383`);
- `enter_nests` (`:479`, `:507`);
- `enterScope_nests` (`:537`);
- `enterCalled_nests` (`:557`).

All are the runs mismatch the new parameter causes, and all are owner-family work.

**Verdict: no hub from the shape change.** The hubs this calibration found are in the obligations, not the shape:

- the `dropWithin` hook obligation is false on the domain (item 1);
- the removal half's thrower link is a form-4 premise on `compensate`'s producers (item 2).

The `HookContract … NestedInv` that `step_nested` takes is discharged nowhere in Kernel today. The edge adds to it the obligations of every runs writer. One of them, `dropWithin` through `SearchHooks.dropRuns`, is false.

### Commits (resume)

| Commit | Content |
|---|---|
| `bf03f21bf58a041b39f32ba7723455baa1097ee6` | the `Drop` witness, the removal step lemma, `C5Begun`, the `orderInvariant` fixture |
| Archive | `git -C ../../archive.git rev-parse refs/heads/spike/k5b-ctxedge` = `bf03f21bf58a041b39f32ba7723455baa1097ee6` |

## Resume 2, after the root chose Cure B (2026-12-22)

Started at 09:33:21; the results are recorded by 10:00, inside the 60-minute budget. Lean ran through `./scripts/lake.sh` only, one module target per call, under `nice -n 10` and `timeout`. Node ran through the capped `scripts/pnpm.sh`, copied from `cibprobe` and never committed.

The Cure B Lean edit lived only in the APFS scratch copy `k5b-cureb`; it is saved as `review-c/ctxedge/cureb-lean.patch` and `cureb-spike.patch`, and that copy was deleted after use. The TypeScript edit was applied to a copy of the built kernel, `kd-after`, against an untouched copy, `kd-before`.

### 1. Cure B: `dropWithin` withdraws the contexts its dropped runs hold

**The change, identical in TypeScript and Lean.** After `dropRuns(state, inside(scope))`, every context that a dropped run holds running, and that still stands, is left by `leaveScope(ctxPositionLe(ctx, …), context)`. In Lean:

```lean
def dropWithin (ctx : Ctx) (scope : ScopeOccurrenceId) (state : State) : State :=
  let within := state.inside scope
  let contexts := (state.slots.compensation.runs.filter fun run => within.contains run.scope).flatMap
    fun run => run.running.keys
  contexts.foldl (fun current context => if current.stands context then current.leaveScope ctx.positionLe context
    else current) (state.dropRuns within)
```

**1a. Corpus, before and after** (`sweep.ts`, `sweep-1.out`).

The sweep ran every admitted corpus scenario under the kernel's order. Each `orderInvariant` scenario also ran under the schedule sweep's schedules: first, last, and seeds 1–3. The three extra models ran the same way.

| Measure | Count |
|---|---|
| Jobs | 2,320, of which 185 are `orderInvariant` |
| Runs | 3,245 |
| Committed results that differ | 12 |
| Runs that threw | 0 |

The repository's `orderInvariant` scenarios: 0 differences. The 12 differing runs:

| # | Run | Profile | First difference |
|---|---|---|---|
| 1 | `compensation-handler-failures/one-fails-caught` | `declarationDepthFirst/activityLocals` | `result/outcome` goes from `committed` to `semanticFailure`, code `queued-work-occurrence-gone` at command `s03-effect-business-failure-ServiceTask_Release1-1` |
| 2 | `compensation-handler-failures/late-failure-after-success` | `declarationDepthFirst/activityLocals` | the same: `committed` to `semanticFailure` |
| 3 | `transaction-cancel-mixed/refund-business-failure` | `declarationDepthFirst/activityLocals` | the same: `committed` to `semanticFailure` |
| 4 | `compensation-handler-failure-at-wait/error-caught-handler-fails-after-wait` | `declarationDepthFirst/activityLocals` | `hostViews/2/journal/5/ended/0`: `SubProcess_Undo` journalled `cancelled` at an earlier entry |
| 5 | `escalation-caught-handler-fails-after-wait` | `declarationDepthFirst/activityLocals` | the same kind: `EndEvent_UndoFailed` `cancelled` earlier |
| 6 | `extra/drop-root-error-cibseven220` | CIB variant of the model | `UserTask_UndoTask` journalled `cancelled` earlier |
| 7–12 | `extra/drop-root-error-oi` | `orderInvariant/outputSet`, all six schedules | `UserTask_UndoTask` journalled `cancelled` earlier (shown below) |

In the `orderInvariant` model the difference is the same under every schedule:

- **Before:** the `raise` entry (`hostViews/4/journal/3`) ends nothing. The interrupting `EventSubProcess_Root` `begin` entry (`j4`) cancels `UserTask_UndoTask`, `IntermediateThrow_FromEsp`, `EventSubProcess_Group` and `IntermediateThrow_All`.
- **After:** the `raise` entry cancels the first three. The `begin` entry cancels only `IntermediateThrow_All`.
- The outcome and the committed state's wait set are equal.

**What causes the three semantic failures.** The Error is raised inside the handler context that Cure B now leaves (an effect's business failure in `ServiceTask_Release1`'s context, caught outside the run's scope). The raise's own queued completion then names an occurrence that is gone.

This reaches a registered check: `~queued-work-occurrence-gone`, class S, "argued", in `INVARIANT-CHECK-REGISTER.md:98` (`Step.gone`), whose argument is that "a completion or cancellation runs while its occurrence stands". Under Cure B it fires on three admitted CIB-profile corpus scenarios.

**On the `orderInvariant` domain, the failure class was not reproduced.**

- All five models recompiled under `bpmn-2.0.2` are refused by admission (`job.asynchronous.effectHost`, `sweep-oi4.out`).
- I also built a model that raises inside the handler context, `oi5/raise-in-handler.bpmn`. Its handler Sub-Process has an Error End, and the Error is to be caught by a root interrupting Event Sub-Process. That Error ends the instance uncaught, before and after alike (`instance-not-running` at the last command, 0 differences). Under this profile a handler context's Error does not reach an outer catcher.
- So the class looks unreachable on the domain, but that is unproved, and the kernel code is shared by every profile.

**1b. Verdict: not neutral on observables.**

- **On the domain:** the history (journal) moves the cancellation of the handler work, and of the Compensation Event Sub-Process that holds it, from the interruption's entry (the interrupting Event Sub-Process's start) to the raise's entry (the catch decision).
- **On the CIB profile:** three committed runs become semantic failures.

The BPMN meaning at stake: what terminates the running compensation handler work, and when. Is it the interrupting event's interruption of its parent, which is when the catching Event Sub-Process starts? Or is it the catch decision? That also covers the relative order, in history, of the handler's cancellation and the interrupting start.

So the change needs a cold interpretation review and a CIB–BPMN relation-register entry before any code. The CIB side needs its own evidence row, since CIB orders these end events itself. The relevant BPMN 2.0.2 clauses are for that review to cite; I did not verify clause numbers here.

**1c. Lean change, measured in the scratch copy.** `Feature/Compensation.lean` takes the 6-line `dropWithin` above. `Laws/Compensation.dropWithin_spec` is restated to the new body and proved by `rfl`. Its old statement is false: "drops the runs … and changes nothing else". Each affected module was then built or elaborated, one at a time.

| Module | Errors | Broken theorems |
|---|---|---|
| `Feature.Compensation` | 0 (built) | — |
| `Laws.Compensation` | 0 after the restatement (built) | — |
| `Registry`, `Laws/Registry`, `Step/Stale` | 0 | — |
| `Proofs/Compensation/Hooks`, `Raise`, `Roots` | 0 | — |
| `Proofs/Compensation/Registered` | 7 | `GroupsHeld.dropWithin` (`:123`); `dropWithin_formed` (`:878`, plus a heartbeat timeout); `compensationKeeps_formed` (`:1105`, cascade); `raiseRegistered_of` (`:1495`, its `rfl` at `:1547`); `dropWithin_moves` (`:2741`) |
| `Proofs/Step/Contract` | 18 | `dropWithin_keeps` (`:325`); `dropWithin_steady` (`:364`); the `PropagationHooks` discharge `dropRuns := …` (`:564-567`) |

Two of the `Contract` breaks cannot be repaired by a proof:

- **`dropWithin_keeps`** has the conclusion "changes only the compensation slot", which is now false.
- **`dropWithin_steady` is false.** `Laws.State.Steady` requires `after.scopes = before.scopes` and `after.occurrences = before.occurrences`, and Cure B removes both.

So the law `Laws.Propagation.SearchHooks.dropRuns` (`Laws/Propagation.lean:56-58`), which demands `Steady state (hooks.dropRuns …)`, must be retyped to a weaker frame. Its 4 sites (`:362`, `:437`, `:530`, `:645`) chain that `Steady` through the raise's search: `steady.scopes` for the standing catcher, and `settled.steady` for the origin's settledness feeding `catchDecided_keeps`.

The origin's settledness after the drop is exactly what the CIB-profile failures break. It holds only if the raiser lies in no dropped context. That is a fact about Propagation's raise origins against Compensation's contexts: a premise on another feature, which is H8 under the hub-classes register.

Hub census, Cure B as applied (`census-cureb-1.out`), verbatim:

```
# types delta
type	strict_i_sites	strict_i_files	groups	new_files	gone_files	shape
Kernel.State	2325->2327 (+2)	196->196 (+0)	Feature/Compensation:15->16,Laws/Compensation:64->65			

hub-census: 1 types with new strict (i) consumers outside their owner family, 0 new obligation fields, 0 vacuity facts changed, 0 producers with changed fan-in, 0 State producers added, removed or reclassified, 0 types with a changed shape, 0 retyped record fields, 0 law theorems with changed premises
```

Hub census with the law retyped as landing needs it (`Steady` replaced by a weaker frame, named `SteadyOutside` as a placeholder; `census-cureb-2.out`), verbatim:

```
# types delta
type	strict_i_sites	strict_i_files	groups	new_files	gone_files	shape
Kernel.Laws.Propagation.SearchHooks	-	-				~field dropRuns
Kernel.State	2325->2327 (+2)	196->196 (+0)	Feature/Compensation:15->16,Laws/Compensation:64->65			

# obligations delta
record	change	new_fields	gone_fields	retyped_fields	enumerating_decls	new_enumerating	gone_enumerating
Laws.Propagation.SearchHooks	changed			dropRuns	4->4 (+0)		

hub-census: 1 types with new strict (i) consumers outside their owner family, 0 new obligation fields, 0 vacuity facts changed, 0 producers with changed fan-in, 0 State producers added, removed or reclassified, 1 types with a changed shape, 1 retyped record fields, 0 law theorems with changed premises
```

**Hub verdict for Cure B: a new hub (H8), so the run stops.** The tool counts one retyped field, which alone is a priced one-time fill. The check-first pass, which the hub census asks for, finds more:

- the design newly reaches a registered runtime check, `~queued-work-occurrence-gone`, and it fires on 3 admitted corpus scenarios;
- its unreachability on the domain would rest on a premise about Propagation's raise origins (`settled.steady` across the drop).

**1d. `orphan` turns false.** I elaborated the Drop witness against the scratch kernel, after building `Kernel.Feature.Compensation`, `Kernel.Laws.Compensation` and `Kernel.Run` in `k5b-cureb`, each as one target (`b-spike3.log`: 0 errors, exit 0).

- `K5bCtxEdge.Drop.cured : NestedKeyC p a3` and `cured_nests : NestsC p a3` hold.
- `contexts_gone`: at `a3` neither the context nor the run stands; at `a2` the context stood.
- `walk_keeps`: every closure state of the opened command keeps the edge.
- Axioms: the standard three plus `native_decide`.

### 2. The removal half, owner-local

**2a. The state-type change, exactly.** The run already names its thrower's element: `CompensationRun.trigger : OccurrenceName`, with `.element`, set where Compensation creates the run.

What `Begun` needs beyond that element is a checked reading of it, and an owner-set field can hold one. I measured that field as if landed (`thrower-asif.patch`):

```lean
structure CompensationRun where
  trigger : OccurrenceName
  thrower : Option ElementId := none   -- new
  scope : ScopeOccurrenceId
  ...
-- set in `Feature.Compensation.compensate`:
--   thrower := throwerOf ctx scope trigger state
--   (the trigger's element when the program reads it as `Compensates` and it lies in `scope`'s element; else none)
```

A landed field also needs `RunRecord.thrower` and the `toRun`/`toRecord` round trip (`State/Slots.lean:188-197`), because the run map stores `RunRecord`s under `RunKey {scope, trigger}`.

**2b. Writers, by write-site enumeration (C11), Lean.**

| Kind | Write sites |
|---|---|
| Creators | `Feature.Compensation.compensate` (`:386`, `startRun`); `beginHandler`'s group run (`:255`, `storeRun`, trigger inherited, scope = the group's context) |
| Run updates that keep the trigger | `advance` (`:331`); `ready` (`:425`); `marked` (`:207`); `State.unholdRun` (`Summarized.lean:147`); `State.Rename.renameRun` (`:80`, renames the trigger) |
| Removers | `eraseRun` (`Summarized.lean:142`); `dropRuns`/`Compensations.dropScopes` (`:151`, `Slots.lean:379`); `Compensations.moveRuns` (`Slots.lean:335`); `clearInside`'s compensation-slot clear |
| Map primitives | `Compensations.putRun`/`removeRun`/`unholdContext` (`Slots.lean:315-340`); `toRun`/`toRecord` |

**2c. `Begun` from the run's trigger, on both witnesses** (`CtxEdge.lean`; `e-16.log`: exit 0, no `sorry`). Axioms: the standard three plus `native_decide`.

- **C5** (`C5Field`):
  - `field`: the holding run's `trigger.element = IntermediateThrow_FromEsp`, whose parent is the holder's element.
  - `begun_of_field` and `begun_here` derive `Begun p region UserTask_UndoTask` from it.
- **Drop** (`DropBegun`, the static facts over the Drop program; `DropField`):
  - `field`: `run2.trigger.element = IntermediateThrow_FromEsp` at `a2`, the state before the raise.
  - `begun_here` holds.
- **Injected negative control** (`C5Field.control_injected`): the same run with its trigger renamed to `UserTask_Pause` names an element of which `¬ Compensates` holds. The `ExitCompensates` branch is refuted because the profile's `errorExitCompensation` is not `compensatesContained`. So that field supplies no thrower.

**Remaining premise: form 4, so item 2 stops.** The field makes the reading owner-set: `throwerOf` would be Compensation's own decision over the program. But the edge's `.context` case then needs the holding run's `thrower ≠ none` wherever the holder is a Compensation Event Sub-Process occurrence, and its preservation at `beginHandler` owes exactly that.

- **Why Compensation cannot prove it:** a run lands in an Event Sub-Process occurrence only because a `.compensate` signal named that scope, and Compensation copies `scope` and `trigger` from the signal.
- **The producers that decide it:** `Feature/Propagation/Throws.lean:48` (`ownScope` of the throw), `Feature/Propagation.lean:301`, and `State/Removal.lean:295`.
- **The two ways out are both hubs:**
  - a premise on those producers is form 4 (`compensate` fan-in: 14 fields, 11 records, 7 files);
  - a runtime refusal in `beginHandler` when `thrower = none` is a check whose unreachability rests on those producers, so H8.

**2d. As-if-landed census of the field** (`census-thrower.out`), verbatim:

```
# types delta
type	strict_i_sites	strict_i_files	groups	new_files	gone_files	shape
Kernel.CompensationRun	112->112 (+0)	16->16 (+0)				+field thrower
Kernel.Ctx	790->791 (+1)	115->115 (+0)	Feature/Compensation:14->15			
Kernel.OccurrenceName	8->9 (+1)	4->4 (+0)	Feature/Compensation:3->4			

hub-census: 2 types with new strict (i) consumers outside their owner family, 0 new obligation fields, 0 vacuity facts changed, 0 producers with changed fan-in, 0 State producers added, removed or reclassified, 1 types with a changed shape, 0 retyped record fields, 0 law theorems with changed premises
```

The field alone is census-clean: a defaulted new field, and the new consumers are Compensation's own. The form-4 finding is in the preservation premise above, which the tool does not see.

### Commits (resume 2)

See the table that follows, written once the commit was made.

| Commit | Content |
|---|---|
| `3b297472dc5bac6b568bf4352a0856c55d0f373a` | `DropBegun`, `C5Field` and `DropField` in `spikes/k5b-ctxedge/CtxEdge.lean`; the Cure B witness (`cured`, `walk_keeps`) is not committed and lives in `cureb-spike.patch`, since it elaborates only against the scratch kernel |
| Archive | `git -C ../../archive.git rev-parse refs/heads/spike/k5b-ctxedge` = `3b297472dc5bac6b568bf4352a0856c55d0f373a` |
| Uncommitted in `k5b-checker` | `scripts/pnpm.sh`, the capped copy from `cibprobe`, as instructed |
| Deleted after use | `k5b-cureb`, `kd-before`, `kd-after` |

## Resume 3: M2a (an IL-static edge) and M2b (the removal half), 2026-12-22

The run went from 10:01:19 to 10:15, inside the 60-minute budget, and it stopped on the M2b finding. Lean ran only through `./scripts/lake.sh env lean` on the spike file; the as-if-landed check elaborated `Kernel/Laws/State/Nested.lean` alone, and no olean was written. Node ran through the capped `scripts/pnpm.sh`. The logs are `e-17` to `e-22`, `e-m2a-nested.log`, `probe3-1.out`, `probe3-m2b.out` and `probe3-m2c.out`.

### M2a: the IL-static edge

**The case** (`K5bCtxEdge.Listed`) reads no run and no state beyond `child.element`, `holder.element` and their link:

```lean
| listed {id : ElementId} : child.element = some id → (program.element? id).isSome = true →
    listedB program holder.element id = true → EnteredUnderL program holder child
```

`listedB level h` is true when two things hold:

- `handles h`;
- some subject of `h` (an Activity naming `h` in `compensationHandlers`, or the parent Scope of a Compensation Event Sub-Process `h`) has its IL parent among `refLevels level`.

`refLevels` reads `Feature.Compensation.visibleScopes` statically:

- the process level sees itself;
- a handler element sees itself and its subjects, whose records `beginHandler` moves into its context;
- an Event Sub-Process or an Event sees itself and then continues outward;
- any other Scope sees itself.

`refLevels` does not read `compensationReferenceScope`. It takes the union of both readings, so it over-approximates. A landing that wants the profile's single reading would add that option read.

**Writers of the fields the case reads (C11).** `ScopeOccurrence` (`State/Occurrence.lean:84`) has no `parent` field: `child.parent` is derived from the id's segments.

| Write site | What it writes |
|---|---|
| `State.initial` (`State.lean:251`) | the root, with `element := none` |
| `State.enterScope` (`State.lean:786`) | an insert with `element := some element` |
| `State/Called.lean:29` | `calledInstance` only |
| `State/Removal.lean:152`, `:181` | erases only |
| `State/Rename.lean:272`, `:351` (`renameScopeOccurrence`, `renamedContent`) and `:447` (`renameTouched`'s `moveFound`) | the id, through `renameScope r`, which renames every segment by the same `r`; `element` is never written |

No writer changes `element` after entry, and none reparents a context. The `.listed` case reads elements only, so through renaming it needs only the parent-renaming fact that `orderJournal_nests` already uses for `.intro`.

**1. Witnesses**, all through the real `Step.step` and `Reaches` states:

| Theorem | What it proves |
|---|---|
| `c5`, `c5_all` | `NestedKeyL` at C5 `s1`–`s4` |
| `frame`, `frame1` | at Frame `s1`, `s2` (the CIB `activityLocals` witness) |
| `drop_a3`, `drop_rest` | at Drop `a3`, `s4`, `a1`, `a2`, `s5` |
| `drop_walk` | at every closure state of Drop's opened command |
| `c5_listed_only` | the C5 pair is placed by `.listed` alone; reason C refuses it |

**2. Injected negative control.** `control_injected : ¬ EnteredUnderL C5.p C5.holder injected`: a scope occurrence of the non-handler `UserTask_Pause` under the same holder is placed by neither case.

**3. Soundness and the counterexample search.**

- **`listed_sound`** (axioms `propext`, `Quot.sound`): a `.listed` pair's element is a handler with a subject whose IL parent is one of the holder's reference levels. That is, the case places only what the IL lists for that holder.
- **Corpus search** (`probe3.ts`, at every signal dispatch, micro-step and commit; `probe3-1.out`). It covered 1,957 admitted runs, 270,001 states and 2,191 pairs reason C does not place (approximated):

  | Profile | Accepted by `.listed`, held by a run | Accepted, no run holds | Rejected |
  |---|---|---|---|
  | `orderInvariant/outputSet` | 28 | 2 (the Drop model's orphans) | 0 |
  | `declarationDepthFirst/activityLocals` | 1,846 | 14 | 301 |

  The 301 rejected pairs are group contexts under throw frames, whose element is a Sub-Process, not a handler. They lie outside the domain.
- **Constructed `orderInvariant` model** `nested-esp` (M2b below): 11 pairs reason C does not place, all accepted (9 held, 2 after the drop).

**New fact the search found: reason C already fails at a committed state on the domain, beyond the C5 shape.** In `nested-esp`, the committed state `s3` holds a handler context (`UserTask_UndoTask`) under a non-Compensation Event Sub-Process occurrence (`EventSubProcess_E`). `NestedEsp.reasonC_fails : Check.nestsB p s3 = false ∧ Check.nestsB p a3 = false`.

The earlier `ContextHeld` edge would not place this pair either: its holder is not a Compensation Event Sub-Process. `.listed` places it (`NestedEsp.listed_holds`, at `s3`, `a3` and every closure state).

**4. As-if-landed census.** The `.listed` constructor and its static definitions went into `Kernel/Laws/State/Nested.lean`, then were reverted; the edit is saved as `m2a-asif.patch`. Output (`census-m2a.out`), verbatim:

```
# types delta
type	strict_i_sites	strict_i_files	groups	new_files	gone_files	shape
Kernel.Laws.State.EnteredUnder	-	-				+ctor listed
Kernel.Program	505->507 (+2)	78->78 (+0)	Laws/State:11->13			

hub-census: 1 types with new strict (i) consumers outside their owner family, 0 new obligation fields, 0 vacuity facts changed, 0 producers with changed fan-in, 0 State producers added, removed or reclassified, 1 types with a changed shape, 0 retyped record fields, 0 law theorems with changed premises
```

- The edited owner file elaborates alone with 0 errors (`e-m2a-nested.log`).
- The one consumer that must learn the new case is `Proofs/Concurrency/Removal.covered_child`, which matches `EnteredUnder`. Its `.listed` branch is the removal half, M2b.
- The `Kernel.Program` row counts the new IL reads in `Laws/State`.
- No hub from the shape.
- Not measured: preservation at the producer, `beginHandler`'s `enterScope`. It owes `listedB (run scope's element) h`. That should follow from Compensation's own retention and `visibleScopes` plus `Nests` itself, but it is unproved.

### M2b: the removal half

**What removes the Drop orphan.** After `a3`, the queued interruption is the root-level interrupting Error Event Sub-Process start. Its region is the process level, and `Removes.level` covers the orphaned context's element with no `begun` read: `K5bCtxEdge.DropRemoval.removes_undo : Removes Drop.p {source := StartEvent_Root, root := none, inclusive := false} UserTask_UndoTask`.

**Trigger kinds, each measured.** `M2b` in the probe records, at every `dropWithin`, each context a dropped run holds and whether a `Removes` case (`inside`, `level`) covers the interrupted scope's region.

| Trigger kind | Result | Evidence |
|---|---|---|
| Compensation throw, process-level interruption | covered (`level`) | Drop model; Lean `removes_undo`; probe: 2 of 2 on the domain |
| Caught Cancel | covered (`level`) | constructed `orderInvariant` model `m2b/drop-cancel.bpmn`; probe: 1 of 1. CIB corpus: 2 of 2 covered (`inside`) |
| Error exit | unreachable on the domain | the `orderInvariant` program with `errorExitCompensation := compensatesContained` is refused, `profile.errorExitCompensation.compensatesContained` |
| A group's nested run | unreachable on the domain | `m2b/drop-group.bpmn` (a Sub-Process without a handler compensated implicitly) is refused, `compensation.implicit`; with `implicitCompensation := everySubProcess` it is refused, `profile.branchSchedule.orderInvariant` (`Admission/Profile.lean:70`, `:110`) |
| **Compensation throw inside a non-Compensation Event Sub-Process, interrupted by an Event Sub-Process nested in it** | **not covered: the finding** | below |

**The finding: Compensation throw inside an interrupted Event Sub-Process.** Model: `m2c/nested-esp.bpmn`, fixture `fixtures/nested-esp-oi.*`, admitted with `orderInvariant`, `outputSet` and `completed`. Its flow:

1. `UserTask_Task` completes at the process level, with handler `UserTask_UndoTask`.
2. `UserTask_Fail`'s Error starts the interrupting Error Event Sub-Process `EventSubProcess_E`.
3. Inside E, a fork leads to the Compensation throw `IntermediateThrow_InE` and to `UserTask_Fail2`. The throw's run, in E's occurrence, begins the handler in a context under E's occurrence.
4. `UserTask_Fail2`'s Error is caught by `EventSubProcess_E2`, nested in E and interrupting E. Its decided catch drops the run while the context stands.

The interruption that then removes the context is E2's start. Its region is E's interior, `{root := EventSubProcess_E, inclusive := false}`.

Lean witness (`K5bCtxEdge.NestedEsp`). Axioms: the standard three plus `native_decide`.

| Theorem | What it proves |
|---|---|
| `admitted`, `scheduled` | the model is admitted on the domain |
| `ran1`–`ran3` | the prefix is `Step.step`'s own results |
| `opened`, `clockedOk`, `admitHead_ok` | the fourth input opens as `OpensAttempt` opens a command |
| `reaches` | the closure relation reaches `a3` in three `fire` units |
| `shape` | the third unit is the queued `.raise`; at `a2` a run held the context; at `a3` the context stands under E's occurrence and no run is left |
| **`not_removes : ¬ Removes p region UserTask_UndoTask`** | the handler is declared at the process level, outside E |
| `thrower_removed : Removes p region IntermediateThrow_InE` | the control: only `MayRemove.begun` through that thrower could cover the handler |

The probe agrees: the one `orderInvariant` drop in that model has `staticRemoves=NOT` (`probe3-m2c.out`).

**Consequence.** The hypothesis "an existing case that does not read `begun` covers every removal of a context no run holds" is false on the domain.

- **When it fails:** a Compensation throw in an Event Sub-Process sees records outward (`visibleScopes`), so its handler is declared outside the Event Sub-Process. An interruption of that Event Sub-Process from inside then removes the context only through `begun`, at a state where no run holds it.
- **What `begun` needs there:** a thrower, here `IntermediateThrow_InE`, which can no longer come from a run's `trigger`, because the run was dropped.
- **The alternatives, both priced earlier:** read the thrower from the program statically, or keep it after the drop. Either way, that a static thrower exists for every `.listed` pair at the holder's element is a fact about which throws produce a run in that scope occurrence: the `.compensate` producers' `ownScope`. That is form 4.

**Stopped there**, as instructed.

### Commits (resume 3)

See the table that follows, written once the commit was made.

| Commit | Content |
|---|---|
| `2aec08221e5f9ca2aa421d1f494537c1a2a2f3b5` | `K5bCtxEdge.Listed` (M2a), `NestedEsp` (the M2b finding), `DropRemoval`, and the `nested-esp-oi` fixture |
| Archive | `git -C ../../archive.git rev-parse refs/heads/spike/k5b-ctxedge` = `2aec08221e5f9ca2aa421d1f494537c1a2a2f3b5` |
| Uncommitted | `scripts/pnpm.sh`, the capped copy |
| Deleted after use | the scratch kernel copy `kdist` |
