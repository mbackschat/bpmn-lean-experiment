# K5b reprice Q3: calibration of `HookSound` generic over the offer fold and listener list

Calibration spike for reprice item Q3 (KD2′ `HookSound` generic over the actual offer fold and the selected listener list, D8), on branch `spike/k5b-q3` from `spike/k5b-compact` `0188eb5c1b46e3c3c1f8aefa06c73db86b6e7229`. Final commit `996d0b01662041495ce4e933511ef33fb3925537`, pushed to the scratch archive (`archive.git` ref `spike/k5b-q3` verified at that SHA). Nothing was pushed to origin. No Laws or Proofs module was edited; only `spikes/k5b-q3/Arrival.lean` (483 lines) and `spikes/k5b-q3/Offer.lean` (800 lines) were added.

## Outcome in one paragraph

The arrival unit restates generically over its listener list and both offer folds with no `Unoffered` or `Unlistened` premise. Each hook it runs is a premise in its own owner's vocabulary. For the registered `written` hook (`Feature.Subscriptions.offerWrites`), the local and failure halves are filled in either retrigger mode and checked to plug into the generic `conclude` as its `ofWritten` clause. They rest on `Declared` (from `evaluate_reads`) plus two stated Subscriptions-owned premises. Neither of those halves needed a foreign premise. The `sound` half did. I stopped measuring there, under the brief's foreign-premise trigger. In K5b's domain, `.edge` is the only retrigger mode. There, the `sound` half of `written`, `evaluateTaken` and `evaluateBegun` needs a new unit-boundary invariant over Conditional items' `lastValue` (named `EdgeRecorded` below). No law states it, and supplying it touches Subscriptions, Data, Step and Work (census below). My judgment: it is not a hub if Data gates unoffered writes on the profile. It is a costly item, and it is disclosed for the owner.

## Statements

### Old (lineage `spike/k5b-compact`)

- `EqualThrow.tokenUnit_throw … (unoffered : Unoffered Registry.hooks ctx) (silent : Unlistened ctx) … : lift (tokenUnit Registry.hooks ctx u (.flow f σ source)) s = (throwRun …).mapError …`. It is an equation lemma that only holds when the offer is the identity.
- `EqualThrow.throw_local … (unoffered) (silent : Unlistened ctx) : LocalAt (Resting ctx.program) (lift (tokenUnit …)) ⟨ThrowsReads …, Owns u⟩ s`.
- `EqualUnit.conclude_local (uncancelled : ∀ occurrence s, hooks.cancelled ctx occurrence s = .ok s) (unended : ∀ s, processEnd hooks ctx s = .ok s) (ofWritten : ∀ writes, Local Any (lift (hooks.written ctx writes)) (W writes)) …`. `microStep_local` likewise takes `Local Any` stages.
- `EqualWrite.Unoffered hooks ctx := ∀ writes t, hooks.written ctx writes t = .ok t`. `EqualTask.Unlistened` is the listener analogue.

### New (spike, all elaborated, no `sorry`)

- `Arrival.Clause Inv step F`: `local_ : Local Inv step F` (both halves) and `keeps : ∀ s t a, Inv s → step s = .ok (t, a) → Inv t` (K5a `HookContract`'s field for that hook).
- `Arrival.takeFlow_local (take : Clause Inv (hooks.take ctx flow scope source) T) (evaluated : ∀ writes, Clause Inv (hooks.evaluateTaken ctx scope writes) (E writes)) : Local Inv (takeFlow hooks ctx flow scope source) (takeCells …)`.
- `Arrival.conclude_local' (cancelled : ∀ o, Clause Inv (lift (hooks.cancelled ctx o)) (K o)) (ended : Clause Inv (lift (processEnd hooks ctx)) P) (journalled : ∀ s, Inv s → Inv (journalDraft …)) (ofWritten : ∀ writes, Clause Inv (lift (hooks.written ctx writes)) (W writes)) (ofReleases …) (ofGroups …) : Local Inv (lift (conclude hooks ctx unit cause element owner)) (concludeCells' …)`.
- `Arrival.microStep_local' (opened) (ofBody : Clause Inv (lift body) B) (ofAbsorb : ∀ before, Clause …) (ofConclude : Local Inv (lift (conclude …)) C) : Local Inv (lift (microStep …)) (unitCells …)`.
- `Arrival.arrivalUnit_local (unmarked : Unmarked ctx.program) (target : ctx.program.target? flow = some element) (taken) (opened) (marked) (take : Clause …) (evaluated : ∀ writes, Clause …) (ofTarget : Clause Inv (lift (arriveTarget hooks ctx flow scope element)) B) (ofAbsorb : ∀ before, Clause …) (ofConclude : Local Inv (lift (conclude hooks ctx unit (.arrive flow) (ctx.program.target? flow) scope)) C) : Local Inv (lift (tokenUnit hooks ctx unit (.flow flow scope source))) (arrivalCells …)`.
- `Offer.offerWrites_Local (declared : Declared ctx) (contests : ContestsSeen ctx R) (keeps : StepKeeps program (fun _ => false) ctx) (writes) : Local (WellFormed program) (lift (offerWrites ctx writes)) fun s => withScans (foldCells (fun _ => false) ctx R writes [] s)`. It is built from `offerWrites_local : LocalAt …` and `offerWrites_fails : FailsAt …` (the draft `HookWitness`'s `localAt`/`failsAt`) through `Local.of_at`.
- `Offer.written_clause`: the same, over `Registry.hooks.written` (via `Laws.Registry.hooks_written`), with its `keeps` field derived from `StepKeeps` (`offerFold_keeps`).
- `Joined.conclude_registered`: `conclude_local'` instantiated with `Inv := WellFormed program`, `hooks := Registry.hooks` and `ofWritten := written_clause …`. The two spike files are not importable by each other, so this was elaborated in the scratch concatenation `<session scratch>/a2/review-c/q3/probe/Joined.lean` (exit 0).

The stage lemmas `conclude_local`/`microStep_local` had to be restated once, with the stage hypotheses threaded by `Inv` instead of `Local Any` (Finding 1). This is a one-time Step-statement change, not a per-unit one.

## Premises and their owners

| Premise | Where | Owner | Status |
|---|---|---|---|
| `take : Clause Inv (hooks.take …)` | arrival | Listeners | Not filled. Its `sound` half is vacuous today because admission refuses every execution listener (`Admission/Listeners.lean` `siteRefusal`). A generic `runAt` fill over the listener list is unmeasured. |
| `evaluated : Clause Inv (hooks.evaluateTaken …)` | arrival | Subscriptions | Not filled. It is `offerBeside` plus a withdrawal-region read, so the same fold applies. |
| `cancelled`, `ended` (processEnd) | conclude | Listeners | Not filled. |
| `ofWritten` | conclude | Subscriptions | Filled (`written_clause`), given the next three premises. |
| `Declared ctx` | written | Data (`Laws.Data.evaluate_reads`, via `Laws.Hooks.Declared`) | Existing. |
| `ContestsSeen ctx R`: `resolveContests` reads `R earlier fired t` | written | Subscriptions + State (`withdrawFrom` uses `withdrawOccurrence`, `disarm`, `withdrawHost`, `withdrawInside`) | Stated, not filled. `withdrawnBy` scans `itemsInOrder` over the whole item map, so `R` is wide whenever a fired item withdraws (a precision cost, not a hub). |
| `StepKeeps`: one write's offer keeps `WellFormed` | written | Subscriptions | Stated. It is the inner step of `Laws.Subscriptions.offerBeside_keeps`, which states it only for the whole fold (mechanical extraction). |
| `journalled`, `taken`, `opened`, `marked` | Step | Step / K5a | Invariant preservation of plain state edits. |
| `ofReleases`, `ofGroups` | conclude | Step | Read lemmas, existing in kind. |
| `ofTarget` (begin), `ofAbsorb` | arrival | Step | Separate units, not restated. |
| `unmarked : Unmarked ctx.program` | arrival | Admission | Existing. |

## `#print axioms`

Every key theorem depends only on `[propext, Classical.choice, Quot.sound]`; `mergeSort_congr` depends on `[propext, Quot.sound]`. None uses `sorryAx`. Checked theorems: `takeFlow_local`, `conclude_local'`, `arrivalUnit_local`, `predicateHolds_reads`, `depth_seen`, `writeCandidates_seen`, `evaluateItem_local`, `mergeSort_congr`, `offerStep_local`, `offerWrites_local`, `offerWrites_fails`, `offerWrites_Local`, `written_clause` and `conclude_registered`. Log: `<session scratch>/a2/review-c/q3/axioms.log`.

## Measured time

These are wall-clock readings at tool calls (`<session scratch>/a2/review-c/q3/timing.log`). They advance little while text is composed: a 150-line block was written and elaborated within 3 minutes. So they are comparable with the draft's T4c floor (3.7 min), which was measured the same way, but not with calendar effort. The elaboration-round count is given as a second measure. One `Offer.lean` elaboration takes about 10 s.

| Piece | Clock | Rounds |
|---|---|---|
| Reading and orientation | 19:10:25–19:15:49 (5.4 min) | — |
| Take stage generic over listeners and `evaluateTaken` (`takeFlow_local`, `takeFlow_keeps`) | 1.0 min | 1 |
| Generic `conclude` (`conclude_local'`) | 1.5 min | 1 |
| Arrival unit composition (`microStep_local'`, `arrivalUnit_local`) | 1.0 min | 1 |
| **Arrival unit, whole restatement** | **3.75 min** | **3** |
| `written`: predicate, home scope, depth, candidates | 4.2 min (incl. reading `Conditions.lean`) | 4 |
| `written`: `evaluateItem_local`, both modes | 2.6 min | 4 |
| `written`: `merge`/`mergeSort` congruence (a gap in core; needs `import all Init.Data.List.Sort.Basic`) | 2.1 min | 6 |
| `written`: chain, ordering, one write's step | 2.9 min | 2 |
| `written`: fold, equation with `offerBeside`, `LocalAt` | 1.1 min | 1 |
| `written`: failure half and `Local.of_at` | 1.1 min | 1 |
| `written`: `keeps`, Clause bridge, joined check | 1.4 min | 3 |
| **`written` clause, `localAt` + `failsAt` + `keeps` (no `told`/`tells`/`sound`)** | **15.4 min** | **~21** |

`told`, `tells` and `sound` were not measured: the stop trigger was reached at `sound`.

## Does `evaluate_reads` suffice?

- **Local and failure halves: yes.** `Laws.Hooks.Declared` (built from `evaluate_reads`) gives `predicateHolds_reads`. The read set is `EvalAt (homeScope s item) (expressionReads condition)`, which includes `.clock` because `Declared` says nothing about `nowMs`. `Feature.Data` never reads `nowMs`, so a Data-owned lemma would drop the clock read (worth about 0.25 h). Without it, every clock-advancing unit conflicts with every offer.
- **`sound` half: no.**
  - Under `eachWrite`, it is not needed: `passes` gives `MayMakeTrue`'s filter conjunct.
  - Under `.edge`, `MayMakeTrue` (`Laws/Flow/Walk.lean:480`) requires `(expressionReads condition).meets written`. Yet the offer evaluates and rekinds every item in the write's subtree, because admission refuses filters under `.edge`.
  - A rekind changes the item, and a firing happens, only when the value differs from `lastValue`. So `sound` needs: at unit start, every open edge item's `lastValue` equals its predicate's current value (`EdgeRecorded`). The unit's own pending writes are exactly the names `WritesAt` already accounts for.
  - The `written` footprint must also be refined to write the item only when the value differs. That refinement is local and cheap.
  - No law states `lastValue` consistency (no `lastValue` occurs in `Kernel/Laws` or `Kernel/Proofs`).
- **The edge mode is the K5b case.** `Admission/Profile.lean` `orderClasses` lists `conditionalRetrigger == .eachWrite` and `technicalFailure == .incident` as `unclaimed`, so `orderInvariant` refuses both. K5b's domain is therefore always `.edge` with `hostFailure`.

## Hub judgment: census of who would supply `EdgeRecorded`

The stop trigger asks whether the unit needs a fact about another feature's Conditional subscriptions or listeners. The arrival unit's local and failure halves needed none. The `sound` half of the three Conditional offer clauses does: it needs `EdgeRecorded`, whose preservation reads beyond Subscriptions.

| Fact `EdgeRecorded` needs preserved | Supplier | Recurring obligation on other features? |
|---|---|---|
| Every binding change is logged in `s.writes` | Data, the sole caller of `setVariable` (guard 17, `Kernel/State.lean:19`) | No: single funnel. |
| A binding change goes unlogged only through `setUnoffered`, when `Writer.offered = false`, which Work sets only on the `technicalFailure` incident path (`Kernel/Feature/Work.lean:662`), outside K5b's domain | Work + Admission/Profile | Today yes, as stated. The fact is keyed on producers of `.write` signals (Subscriptions, Work, Work/Call, MultiInstance, Propagation, Delivery) proving `offered = true` under `hostFailure`. This is avoidable: Data would honour `offered = false` only under `technicalFailure = .incident` (a one-line executable change in Data, no behaviour change, since Work sets it only there), and the fact becomes Data-local. |
| Every logged write is offered before the unit ends | Step (`conclude` offers `s.writes` unless `draft.offered`; begin offers through `evaluateBegun`/`evaluateTaken`) | No. |
| Every edge item armed in a unit is evaluated in that unit | Subscriptions (arming hooks) + Step (begin runs `evaluateBegun` after `openBegun`) | No, as long as every Conditional arming stays in Subscriptions. Unverified for every arming path (catch, boundary, Event Sub-Process start, root). |
| Removing a scope occurrence on an item's visible chain removes the item | Scopes/State removal regions | Unverified (boundary items, whose home is the host's owner scope, are the case to check). |
| The predicate ignores the clock | Data (evaluator) | No. |

**Verdict: not a hub, provided Data gates unoffered writes on the profile.** With that gate, every supplier is one owner: Subscriptions, Data, Step and Scopes/State, each once. New features write variables only through Data (guard 17) and arm Conditional items only through Subscriptions, so there is no recurring obligation. Without the gate, it is census form 4, a fact keyed on producers of write signals, and that stops the design.

`EdgeRecorded` cannot be a per-hook `inv` conjunct: the unit's own writes break it mid-unit. It must be either a unit-boundary invariant in K5b's `Keeping` (preserved per unit kind) or a weaker per-op form ("a stale item reads a name pending in `s.writes`"). The weaker form fits K5a's generic `Ops` pattern, but it changes the `StateOps.unoffered` field (it needs the profile hypothesis) and adds one obligation to every State op that touches variables, items or the scope tree. I believe it is true in K5b's domain (I found no in-domain path that leaves an item stale), but that rests on code reading, not proof.

Two alternatives:

- **A. Keep `MayMakeTrue` precise and prove `EdgeRecorded`** (Data gate plus a unit-boundary invariant). Owners: Subscriptions, Data and Step once each. Estimated 8–24 h, unmeasured. It is costly (over one agent-day, and the proof crosses features), so it is a disclosure item for the owner.
- **B. Coarsen `MayMakeTrue` under `.edge` to the `eachWrite` form** (filters only), so that every evaluated item is in the account. This is a local change in Laws.Flow and its mirror in admission (`Admission/Flow/Closure.lean:454`), about 2–4 h, and needs no invariant. Admission would then refuse more programs (Conditional items beside concurrent writers in the same subtree), which is a product-scope choice for the owner.

**Recommendation: A, with B as the fallback.** A keeps admission precision for the standards profile, which is K5b's whole domain. Its suppliers are one owner each once Data gates the flag. As the costliest new proof, calibrate it first: preserve `EdgeRecorded` across the arrival unit, using the clauses filled here. What would tip the choice to B: the arming-path or removal-region checks turning up a path that needs a fact from a feature other than Subscriptions, or a calibration above 1 h for one unit.

## Q3 re-estimate from the measured rate

| Component | Scaling | Estimate |
|---|---|---|
| `localAt` + `failsAt` + `keeps`, heavy clauses (`written`, `evaluateTaken`, `evaluateBegun`, `take`, `listen`/`processListen`, `cancelled`) | 6 × 15–30 min (`written` measured at 15.4 min including a one-time 2.1 min core gap; `evaluateTaken`/`evaluateBegun` reuse the fold) | 1.5–3.0 h |
| `localAt` + `failsAt` + `keeps`, the other 36 clauses | 36 × 3.7–7 min (T4c floor up to twice it) | 2.2–4.2 h |
| `told` + `tells` + `sound`, 42 clauses, excluding `EdgeRecorded` | 1.5 × the two rows above (unmeasured; by analogy, `told` maps cells to `Read`/`Wrote` mechanically and `sound` reads Laws.Flow accounts) | 5.6–10.8 h, **unmeasured** |
| D8 sites: 36 lineage files carrying `Unoffered` | The stage restatement is done once (measured 3.75 min with the arrival composition). Each file replaces an `Unoffered` equation lemma (`tokenUnit_throw`-style) by a stage composition: 36 × 2–10 min. | 1.2–6.0 h |
| `ContestsSeen` fill (simulated `withdrawFrom` over four State ops) | — | 1–3 h, **unmeasured** |
| `StepKeeps` extraction; the Data lemma that drops the clock read | — | 0.5 h |
| **Q3 without `EdgeRecorded`** | Sum of the rows above | **≈ 12–27 h** (draft: 9–31 h) |
| `EdgeRecorded` (new; option A) | — | 8–24 h, **unmeasured**, costly-item disclosure |
| **Q3 with option A** | — | **≈ 20–51 h** |
| Q3 with option B instead | `EdgeRecorded` replaced by the 2–4 h coarsening | ≈ 14–31 h plus the owner's admission-scope decision |

The measured parts sit at or below the draft's per-clause rate. The new risk is `EdgeRecorded`, which the draft did not price.

## Other findings

1. **The stage statements were the obstacle, not the units.** `EqualUnit.conclude_local`/`microStep_local` take `Local Any` stages. The registered offer cannot meet that, because it reads the item index through `offered_eq`, which needs `WellFormed`. Threading `Inv` through once (`conclude_local'`, `microStep_local'`) fixes it for every unit, with preservation coming from K5a `HookContract` fields.
2. **`Local` has no scan relaxation; `LocalAt` does.** A writer of a scan cell must also read it to be `Local`. `withScans` plus `Local.of_at` convert per-state `LocalAt` and `FailsAt` into `Local` generically, so no per-stage scan work is needed.
3. **The offer's reads depend on the state.** They are composed through `after f G s` (the later footprint read off the run) and `LocalAt.bind'`/`FailsAt.bind'`. Clause `Told` over these intermediate-state footprints needs transfer back to start-state `Read`; that is not measured.
4. **`take`'s `sound` half is vacuous** only because admission refuses listeners. Laws.Flow has no account of listener writes, so admitting a listener later needs one (already known; restated as evidence).
5. No code smell was found in the files read. The wide item read in `withdrawnBy` (`itemsInOrder` over all items) is a precision cost for K5b's conflict relation, not a defect.

## Evidence paths

- Spike files: `<session scratch>/a2/k5b-checker/spikes/k5b-q3/Arrival.lean`, `<session scratch>/a2/k5b-checker/spikes/k5b-q3/Offer.lean`.
- Joined bridge probe: `<session scratch>/a2/review-c/q3/probe/Joined.lean`. It is the concatenation of both files with `Joined.conclude_registered` and `#print axioms` appended. Rebuild with `nice -n 10 timeout 1200 ./scripts/lake.sh env lean <path>` from the clone.
- Elaboration logs: `<session scratch>/a2/review-c/q3/elab*.log`, `joined1.log`, `axioms.log`; timing: `timing.log` (same folder).
