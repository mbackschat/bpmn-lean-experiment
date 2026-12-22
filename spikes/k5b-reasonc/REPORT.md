# K5b reason C calibration: retype, application, stop

Clone `<session scratch>/a2/k5b-checker`, branch `spike/k5b-reasonc` from `spike/k5b-cself` (`54cdf04e82b0bf0dfb098df3b106456886f94dea`). Final commit `5a2d908bfebdb53002e29baee045e51c3da06c8d`, pushed to `../../archive.git`, ref verified with `git ls-remote`. Spike file: `spikes/k5b-reasonc/ReasonC.lean`; fixtures in `spikes/k5b-reasonc/fixtures/`. Logs: `<session scratch>/a2/review-c/reasonc/logs/`.

## Verdict: stop trigger 2 fired

**Reason C is false on a reachable state of an admitted program.** `reasonC_false_t2 : ¬ Nests pt t2` is a theorem (elaborated, rc 0), where `pt` is admitted (`pt_admitted : AdmissionRegistry.admit pt = none`) and `t2` is the committed state two registered `Step.step` calls reach (`t_ran1`, `t_ran2`), with `WellFormed pt t2` proved by `Proofs.Step.registered_stepKeeps` (`t2_formed`), so the state lies in the invariant's domain.

The program `r07timer` is R-07's program with one change: `K`'s Event Sub-Process start trigger, and its start Event `KS`'s, is a `PT1H` Timer instead of Compensation. `P`'s envelope still lists `K` in `compensationHandlers`. Run: start, then `complete T` (R-07's first two stimuli).

Mechanism, by locus:

1. Admission: `AdmissionRegistry.handlerPlacement` returns `none` for every Event Sub-Process (`if eventSubProcess then none`), and `handlerKind` refuses only a listed element that is neither Activity nor Scope. No rule requires a listed Event Sub-Process to be a Compensation one. `Admission.Flow.handlerReference` holds (`K`'s parent is `P`).
2. Compensation: `OC` compensates `P`; the record names `K` (`compensationHandlers.head?`). `K` stands no job (`standsHandler` reads a Compensation start), so `beginHandler` enters a context of `K` and queues `K`'s begin there with `.compensation`.
3. Placement: at `t2`, `K` is begun, `continuation.home?.isSome`, `body? = none`, in scope occurrence `[K, O]` whose `element = some K` (`kOcc_shape`). Only `self` can place it there. `handles pt K = false`, and the root's reading agrees: `(pt.element? K).any AdmissionRegistry.compensationHandler = false`. The checker's completeness (`placed_complete`) turns `PlacedIn` into `placedB = true`, which `native_decide` refutes.
4. `K` is the only unplaced work at `t2`; `t1` nests (`t_unplaced`).

`kOcc_shape` also proves `AdmissionRegistry.associated pt K = true`: the element is listed as a handler but is not a handler by `compensationHandler`.

The broken invariant: a work running with a `.compensation` continuation is a compensation handler (`compensationHandler`). Two writers can break it: Compensation's `beginHandler`, which begins whatever the subject lists, and admission, which lets a non-Compensation Event Sub-Process be listed.

### Options (root's decision)

- **A (recommended): admission refuses a listed Event Sub-Process whose start is not Compensation.** Extend `handlerPlacement`'s `eventSubProcess` branch, or `handlerKind`, with a stable refusal code. A register entry is needed in the same commit. Rationale: reason C's meaning (a handler's own-scope placement) is right; the defect is that admission accepts an IL in which a Timer Event Sub-Process runs as a compensation handler. That is a semantic anomaly beyond `Nests`: a handler begun without its start trigger. BPMN 2.0.2 makes a Compensation Event Sub-Process the only Event Sub-Process handler (§10.7.1, §13.5.5). The compiler only ever lists a Compensation one, so the refusal narrows no accepted model the compiler produces. Unmeasured: whether a project compiler or fixture lists any other kind (a census of `compensationHandlers` producers in `@bpmn-lean/bpmn-source` is needed first). After A, reason C's supplier for (d) Compensation still needs a slot invariant (see below).
- **B: widen reason C's handler reading to `associated` (listed by some envelope).** This would place `K` at `t2` (`associated pt K = true`, and `kContext.element = some K`). But it ties `LiesIn` to a whole-program scan, so placement becomes non-local, and it endorses the anomaly. Not recommended.

What would tip it to B: a CIB or compiler path that legitimately lists a non-Compensation Event Sub-Process as a handler. I found none, but I did not search for one: no CIB lane was run.

## Old and new types (as committed)

Old (`spike/k5b-cself` base): `LiesIn program holder id`, `self : holder.element = some id → LiesIn …`. `PlacedIn program holder id`; `PlacedAt program s scope id`; `ScopePlaced` placed occurrences, flows and occurs with no continuation.

New (`Kernel/Laws/State/Nested.lean`):

```lean
def loops (program : Program) (id : ElementId) : Bool :=
  ((program.element? id).bind (·.envelope?)).any (·.multiInstance.isSome)
def handles (program : Program) (id : ElementId) : Bool :=
  (program.element? id).any fun element => element.isCompensationActivity ||
    element.scope?.any fun (_, payload) => payload.kind.start?.any (·.trigger.isCompensation)
def selfReason (program : Program) (work : Continuation) (id : ElementId) : Bool :=
  (work.body?.isSome && loops program id) || handles program id
-- LiesIn program holder work id; self : holder.element = some id → selfReason program work id = true → …
-- PlacedIn program holder work id; PlacedAt program s work scope id
-- BeginPlaced reads request.continuation; ScopePlaced: occurrences at o.continuation, flows and occurs at .flow
```

`handles` is an IL-level mirror of `AdmissionRegistry.compensationHandler`, because Laws may not import `Kernel.AdmissionRegistry` (import layering guard). The bridging equality lemma was not proved, because the stop came first. On the counterexample both readings are proved false independently.

New helper lemmas: `selfReason_congr`, `LiesIn.rework`, `PlacedIn.rework` (change the continuation, keeping `body?.isSome`). `EnteredUnder.intro {id work}`. Writer lemmas: `Nests.put` takes `PlacedAt … o.continuation …`; `reserve_nests` places at `.flow`; `begin_nests` uses `begins.continued`. `Laws/Step/Nested.lean`: `origin_placed` uses `BeginOrigin`'s `flowed`; `compact_nests` carries the commit's rekeyed continuation via `rework`, using `commitRekey` preserving `body?.isSome`. The `import all Kernel.State` was added to `Nested.lean`.

## Retype elaboration (measured)

- `Kernel.Laws.State.Nested` and all 27 kernel importers were built one at a time through `scripts/lake.sh build`: all green (logs `importers-p1..p5.log`, `m-*.log`). Porting edits were needed in `Laws/Step/Nested.lean` and in `Proofs/Concurrency/{Removal,EqualToken,EqualCatch,EqualBeside,EqualKind}.lean`; the others built unchanged.
- 14 non-user spikes were elaborated one at a time: all green (`spikes-batch1.log`, `sp-*.log`).
- **Not ported (stop fired first):** the 9 user spikes `k5b-cself/CSelf`, `k5b-d2/D2Start`, `k5b-f2/F2Nested`, `k5b-notself/NotSelf`, `k5b-q4/{Q4Pair,ScopesNested,MultiInstanceNested}`, `k5b-hubs/NestedEnter`, `k5b-layers/EndInstance`. They do not elaborate on this branch as committed. On reading, `MultiInstanceNested.instance_placed` needs a `selfReason` supply (via `loops`), and CSelf's `.old` maps need a `selfReason` premise.

## Fills (a)–(d)

None were proved; the stop came first. The following is from reading only, so none of it is established:

- (a) Flow `leave`: `HookContract.outflow` has no `continuation = .flow` premise. `continueAfter` dispatches `outflow` only on `.flow`, so Step can supply it, but `continueAfter_ok` loses the fact, so the lemma needs a conjunct. The `named` complete-signal branch of `LeavesFrom` has no placement fact; this gap predates the retype.
- (b) Subscriptions `jobBegin`/`jobRelease`/`jobHandler`: not examined.
- (c) `openBegun` premise: there is no placement premise on `HookContract.openBegun`. Adding one threads a premise through `afterEntry_keeps`/`BehavesAt.reads`/`EqualFrame`, so the Contract cone (139 modules) must be rebuilt.
- (d) Multi-Instance `loops`: `BeginsQueued.looped` (`∀ run, ∃ loop, LoopOf program run.element loop`) plus `targets`/`continued` (request or occurrence `.multiInstance run.occurrence` → element = `run.element`) appear to supply it from MI's own invariant.
- (d) Compensation: there is no flat slot invariant that a retained or pending record's handler is listed by its subject. `placement_from` holds only at retention. After option A, `handles` still needs a C1-like Compensation-owned slot invariant: a record's handler is `compensationHandler`. That is new invariant work, unpriced. The counterexample shows that, without A, no such invariant can hold.

## Applications (measured)

`r07_admitted` and `r07_nests : Nests pr r1 ∧ Nests pr r2 ∧ Nests pr r3 ∧ Nests pr r4` are proved by the sound checker on R-07's real run. This includes the handler job's `.flow` reservation in `K`'s context. `mibw`, `espw`, `f2w`, `XB` via `boundary_placedC`, and the controls (`moved`, `.flow` token in instance scope, refused `mihb`, handler-element token in a non-handler context) were **not run**. Their fixtures are copied but unused.

The checker `K5bReasonC.Check` is sound (`nests_of`) and complete for `LiesIn`/`PlacedIn` (`lies_complete`, `placed_complete`) against the retyped kernel types.

## Census on the actual retype delta

`node scripts/hub-census.ts --base 54cdf04e82b0bf0dfb098df3b106456886f94dea` returned rc 0 (`logs/census.log`):

> 0 types with new strict (i) consumers outside their owner family, 0 new obligation fields, 0 vacuity facts changed, 0 producers with changed fan-in, 0 State producers added, removed or reclassified, 9 types with a changed shape, 3 retyped record fields, 5 law theorems with changed premises

Changed premises: `PlacedIn.congr` (+work), `reserve_nests`, `signal_nests`, `Removal.covered_placed` (+work), and `Removal.removes_of_run` (+work). Callers are all within the Nested/Removal/Equal family. Manual supply check: every changed premise is supplied inside the same family (`compact_nests`, `bodyPhases_nested`, `Removal`/`Equal` internals); no other feature supplies one. **This covers the retype only.** The fills (a)–(d), which would add the new premises whose supplier decides hub-freedom, were not built. So hub-freedom of reason C is **not established**, and the counterexample makes the current reason C unsound anyway.

## Axioms

`r07_nests`, `reasonC_false_t2`, `kOcc_shape`, `t2_formed`: `propext`, `Classical.choice`, `Quot.sound`, plus `native_decide` axioms only (`rc-6.log`).

## Times (wall clock, 2026-12-22 CET)

- Start: 05:37:38.
- Retype of `Nested` and ports through all 27 kernel importers: 05:47:19.
- 14 spikes: 05:48:39.
- Supplier reading, then checker plus the probe that found the counterexample: 05:52:36–05:54:57.
- Census, commit, push: 05:55:36.
- Total ≈ 18 min, well under the 3 h line.

## Re-estimates

All are unmeasured. The boundary-placement row and Q4 cannot be re-estimated until reason C is repaired. Under option A, the costliest open item is the Compensation slot invariant (handler of every retained or pending record is `compensationHandler`). It crosses Compensation's retain and pending writers, so it is likely more than one agent-day and should be calibrated first. Next comes (c)'s Contract-cone premise threading.
