# K5b Q4 calibration: one co-offered pair, and the `ScopesOps` `NestedInv` fill

Spike branch `spike/k5b-q4` at `ba25efbf8fc75a49ce4d9923b870dbd6cbec735b`, forked from `spike/k5b-compact` (`0188eb5c1b46e3c3c1f8aefa06c73db86b6e7229`). It is pushed to `archive.git`, and the ref was verified equal. Files: `spikes/k5b-q4/Q4Pair.lean`, `spikes/k5b-q4/ScopesNested.lean`, `spikes/k5b-q4/fixtures/q4w.{program,scenario}.json`. Scratch work (logs, mutants, generator, census output) is in `review-c/q4/`.

## 1. Verdict

- **Step 1 is green at one pair.**
  - The admitted witness `q4w` gives a concrete Lean application of the chain: admission's `Apart`, then the ghost's parting, then `Concurrent`, then `Bridge.apart'_of_concurrent`, then `Apart'`. It applies to the run-time effects of a Terminate End token (a removal) and a co-offered Timer catch token, at a reachable state.
  - Three injected negative controls fail to elaborate, and three proved refutations hold.
  - No premise is another feature's producer fact.
  - Measured time is 9.5 min, against a 2 h stop line.
- **Step 2 fills all 14 fields, but finds that the record cannot be filled as it is stated.** `Laws.Scopes.ScopesOps program (Laws.Step.NestedInv program)` is refuted at the witness: `scopesOps_nested_false : NestedInv ctx.program a3 → ¬ ScopesOps ctx.program (NestedInv ctx.program)`.
  - **Cause:** the `begin` field's premise `Laws.Flow.BeginAnchored` places a begin by process. DC17's `Nests` needs placement by IL level.
  - **Fill:** 12 fields fill from the record's own premises. `enter` needs the two known extra premises (`known`, `occursIssued`). `begin` needs a new `BeginPlaced` premise.
  - **Supply:** Scopes' own callers can supply `BeginPlaced` (proved generically: `entered_placed`).
  - Measured time is 4.2 min for 14 fields plus the caller lemma, and 1.4 min for the refutation.
- **Hub judgment: no hub found in what was measured.** The `begin` finding is a premise change (a shape delta) on ~8 fields in 4 records. Each is supplied, as far as checked, by its own feature's callers. Only Scopes' supply is proved; the others are unverified (section 8).
- **Q4 re-estimate: about 17–46 h, from 16–45.5 h.**
  - The mechanical `NestedInv` fills come down, scaled from the measured rate.
  - A new `BeginAnchored`-gap item goes up, unmeasured.
  - Every other sub-item stays unmeasured (section 9).

## 2. Witness and admission verdict

- **Model `q4w`.** Start `S`; User Task `A`, with the none-task compensation handler `H`; Parallel Gateway `F`, which forks into three branches:
  - Sub-Process `SP` (start `SPS` → Terminate End `ST`; then `SP` → `E2`);
  - Timer catch `C1` (`PT1H`) → `E1`;
  - compensation throw `CT` (compensate all) → `E3`.
- **Options:** profile `bpmn-2.0.2`, `branchSchedule orderInvariant`, `abnormalScopeEnd completesNormally`, `interruptedScopeEnd terminated`. The scenario is a start, then `done A`.
- **Admission:**
  - Lean: `AdmissionRegistry.admit ctx.program = none` (`admitted`, `native_decide`), and `branchSchedule = orderInvariant` (`scheduled`).
  - TS: `admitAll` reports no refusal.
- **What the closure of `done A` holds** (traced in `review-c/q4/Explore.lean`):
  - the removal: `ST`'s token `k5`, whose run terminates `SP`;
  - a regrouped signal: `compensationReady input/r0.0.t2.t0`, a group root;
  - its queued descendant: token `f8`.
- **The measured pair:**
  - `x = token k5` (`input/t0.s0.t0.t0`, into `ST`, inside `SP`'s scope occurrence σ);
  - `y = token k3` (into `C1`, at the root);
  - both enabled together at `a3`, under the draining signal unit `ks`.
- **Not measured: a pair through the regrouped lineage.**
  - The pair `ST` token vs `f8` token would read `gathered`'s `rerooted` branch.
  - It needs a run-time effect for a token into a plain End. Only four effects exist (`catchEffect`, `fireEffect`, `throwEffect`, `terminateEffect`), so that effect is Q2/Q3 work.

## 3. Statements proved (`Q4Pair.lean`, namespace `K5bQ4`)

| Theorem | Statement | Role |
|---|---|---|
| `started` | `StartHolds ctx cover rule start` | the global closure-start invariant (the only active item at the start is the split's token) |
| `derived` | `∃ log3, Derived Registry.hooks ctx rule none (RunLog.record {} (.ofRoot .input)) start g0 d3 log3 a3 g3` | the reachable state `a3` and its derived lineages, three real `fire` steps |
| `lineage_k5`, `lineage_k3` | `g3 (.token k5) l ↔ l = [bSP]`, `g3 (.token k3) l ↔ l = [bC1]` | the ghost (`Equal.gathered` over `splitFan F`) at `a3` |
| `walked_st`, `walked_c1` | `Laws.Flow.Walked` of `ST` in `SP`'s branch, and of `C1` in `C1`'s branch | the walk through `SP`'s entry (`Entering.child`) and `SPS`'s blind onward step |
| `sound5`, `sound3` | `Bridge.Sound … (bSP.against bC1) (terminateEffect …)`, and the same for `catchEffect` against `bC1.against bSP` | covers |
| `parting` | `Parting ctx.program (cover a3) g3 (.token k5) (.token k3)` | `Holds.parted`'s content at the pair |
| `unordered_pair` | `Unordered`'s body at `(d3, a3, g3, k5, k3)`, for all `lx ly a b` | `Unordered` at the pair |
| `exposed5`, `exposed3` | `Bridge.ExposedApart`, both directions | `ExposedPairs`' body at the pair |
| `apart` | `Laws.Flow.Apart ctx.program`, from `apart_of_admit admitted (grounded_of_admit admitted headed) scheduled` | admission's `Apart` |
| **`apart'_pair`** | `Bridge.Apart' (effectOf a3 (.token k5)) (effectOf a3 (.token k3))` | **the diamond's premise at the pair** |
| `begin_gap`, **`scopesOps_nested_false`** | `NestedInv ctx.program a3 → ¬ ScopesOps ctx.program (NestedInv ctx.program)` | step 2's finding |

What the one-pair cut instantiates, stated at its real strength:
- `StartHolds` is instantiated globally.
- `Steps`, `Unordered` and `ExposedPairs` are instantiated only at the pair and at `a3`. Their universal forms over every derived state, which `Paired.apart'_enabled` consumes, remain Q4's general proofs.
- The pair's parting is computed from the lineage the derivation gives (`g3`), not taken through `holds_derived`.

## 4. Premises and their owners

| Premise | Supplied by | Owner |
|---|---|---|
| `admitted`, `scheduled` | `native_decide` on the witness | admission (`Laws.AdmissionRegistry`) |
| `ScopesHeaded` (`headed`) | a 3-line case split, for every program | IL / admission |
| `Laws.Flow.Apart` | `apart_of_admit`, `grounded_of_admit` | admission |
| `Forks`, `SplitClosing … none`, `resolved` for `F` | `native_decide` IL facts | Flow (IL, `Laws.Flow`) |
| `Concurrent` | `FanOut.pairs` of `splitFan`, via `Parting.paired` | Flow, K5b lane (`Paired`) |
| `Derived` and the `fire` steps | `native_decide` runs of `Concurrency.fire` | Step |
| the ghost rule `gathered` | `EqualGroups` | K5b lane |
| `Walked` | IL facts, `Laws.Flow.Walked` constructors | Flow (IL walk) |
| terminate `Sound`, including `Removal.Anchors .root` | re-proof of `terminate_sound`'s fields | K5b lane (`EqualTerminate`, `Removal`) and IL |
| catch `Sound` | `Equal.catch_sound` | K5b lane (`EqualCatch`) |
| `ExposedApart` | `Laws.State.Within.parentless`, and σ ≠ root at `a3` | Laws.State |
| `Together` (enabledness) | `native_decide` on `fire … = some` | Step |

Disclosed shortcuts:
- **`WellFormed` at `a3`.** `terminate_sound` needs `WellFormed program s` only for `scopesKeyed`. The spike reads the one fact concretely instead (`a3.scopeMap[σ]? = some entry ∧ entry.id = σ`). The general route has `WellFormed` from the existing `Proofs.Step.reaches_wellFormed` / `Concurrency.opensAttempt_settles` (owner Proofs.Step). That plumbing is not measured.
- **`effectOf` is a spike-local map** from items to effects (terminate, catch, otherwise none). The general per-kind map with its covers is Q2/Q3's.

## 5. Negative controls

Injected mutants are full copies of `Q4Pair.lean` with one statement changed, in `review-c/q4/neg/`. Each must fail, and each fails (exit 1):

| Mutant | Change | Error |
|---|---|---|
| N1 | `sound3` claimed against `SP`'s branch account | `Type mismatch` at `catch_sound` (its `Walked` is of `C1`'s branch); `parting` fails downstream |
| N2 | `lineage_k3 : … ↔ l = [bSP]` | `Type mismatch` at the lineage step; `parting` and the `Unordered` use fail downstream |
| N3 | `together` claimed at `a1` with no draining unit | `Application type mismatch` at the enabledness facts and downstream |

Proved refutations (in the file):
- **`control_ordered`.** `¬ Unordered Registry.hooks ctx (degenerate ctx.program) … start`, through `degenerate_refutes` at the same reachable pair. `Unordered` therefore reads the real lineages, not a vacuous form.
- **`control_reaches`.** The terminate effect's removal contains `⟨σ, SPS⟩` and excludes `⟨root, C1⟩`. The removal is not empty, and `exposed5` rests on `C1` lying at the root.
- **`control_apart`.** `¬ Together … none a1 (.token k5) (.token k3)`: the pair is not co-offered before `SP`'s entry.

## 6. `#print axioms`

- `apart'_pair`: `[propext, Classical.choice, Quot.sound]` plus 27 `K5bQ4.*._native.native_decide.ax_*` axioms. They come from `admitted`, `scheduled`, `opened`, `ran1..3`, `enabled3/5`, `f_facts`, the lineage lemmas, `sp_el`, `st_el`, `c1_el`, `tok3`, `tok5`.
- `started`, `unordered_pair`, `exposed5`, `control_ordered`, `control_reaches`, `control_apart` and `scopesOps_nested_false`: the same three axioms plus `native_decide` axioms only.
- There is no `sorryAx` in any log (`e16.log`, `s5.log`). In this toolchain, `native_decide` shows as per-use `._native.native_decide.ax_*` axioms; that is the B8Square precedent.

## 7. Measured times (wall clock, this agent; the date command's readings)

| Piece | From | To | Minutes |
|---|---|---|---|
| reading and orientation | 20:23:04 | 20:28:44 | 5.7 |
| witness generation, three refusal repairs, olean refresh, trace | 20:28:44 | 20:32:46 | 4.0 |
| **one-pair evidence to `apart'_pair`** (`StartHolds`, `Derived`, ghost lineages, `Walked`, covers, parting, `Unordered`, exposure, `Apart`) | 20:32:46 | 20:39:39 | 6.9 |
| refutations and `#print axioms` green | 20:39:39 | 20:42:13 | 2.6 |
| injected mutants N1–N3, all failing | 20:42:13 | 20:42:54 | 0.7 |
| **`ScopesOps`: 12 fields** | 20:42:54 | 20:45:19 | 2.4 |
| `enter`, `begin` (with premise), `entered_placed` | 20:45:19 | 20:47:04 | 1.8 |
| `begin_gap`, `scopesOps_nested_false` | 20:47:04 | 20:48:28 | 1.4 |
| commit, census, archive | 20:48:28 | 20:50:24 | 2.0 |

- The one-pair evidence clock (stop line 2 h) read **9.5 min** to green with refutations, and 10.1 min with the mutants.
- Each Lean elaboration of `Q4Pair.lean` took about 10–50 s. There were 16 runs of `Q4Pair.lean` and 5 of `ScopesNested.lean`, including the failing ones.

## 8. `ScopesOps` fill for `NestedInv` (`ScopesNested.lean`)

| Field | Filled from | Extra premise | Supplier of the extra premise |
|---|---|---|---|
| `hold` | WF fill; `Nests.same rfl rfl rfl rfl` | none | – |
| `cancel` | WF fill; `signal_nests` | none | – |
| `owner` | WF fill | none | – |
| `complete` | WF fill; `signal_nests` | none | – |
| `disarm` | WF fill; `Nests.shrink` with `disarm_def`, `disarm_occurrences` | none | – |
| `clear` | WF fill; `Nests.shrink` with `clearInside_shrinks'` (a 6-line local lemma from `clearInside_shrinks`, `clearInside_occurrences`, `allQueuedTokens_clearInside`, `allSignals_clearInside`) | none | – |
| `clearFired` | same as `clear` | none | – |
| `recordWrites` | WF fill; `Nests.same` via `recordWrites_eq` | none | – |
| `enter` | WF fill; `enterScope_nests` | `known`, `occursIssued` | `known`: Scopes' own lookup. `occursIssued`: the producers of `Signal.occur`, 11 fields in 10 records (hubs report; recommended as a `QueueSound` clause) |
| `begin` | WF fill; `signal_nests` | **`BeginPlaced program state request`** | Scopes' callers: `entered_placed` proves it from `Laws.Scopes.entered_anchored`'s premises plus `IdsUnique` (admission) |
| `endInstance` | WF fill; `signal_nests` | none | – |
| `handling` | WF fill; `Nests.same` | none | – |
| `interrupt` | WF fill; `Nests.same` | none | – |
| `signalScopes` | WF fill | none | – |

Fill rate:
- 12 of 14 fields fill from the record's premises (86%). The other 2 need premises the record lacks.
- The measured rate is 4.2 min for 14 fields plus the caller lemma, about **18 s per field**. The hubs report's prior was 1.5–6 min per field.
- These fields are thin wrappers over the `WellFormed` fill and the `Laws.State.Nested` writer laws. Heavier records will cost more (section 9 uses 1–5×).

**The `begin` finding.**
- *Counterexample.* At `a3`, a begin of `E2` (the target of `SP`'s outflow `f6`) in `SP`'s scope occurrence σ meets every premise of `ScopesOps.begin`. `BeginAnchored` anchors it at `SP` by `Linked`'s flow case, with `AnchoredBy`'s entry case. Yet `E2`'s work does not lie in σ: `ilParent E2 = none`, and σ's element is `SP`.
- *Consequence.* The field's conclusion `Nests` (through `ScopePlaced.queued`) is false there. If `NestedInv` holds at the reachable `a3`, as K5b's invariant claims, then no `ScopesOps` for `NestedInv` exists. The field's premise must change, not only be filled.
- *Root cause.* `BeginAnchored` and `Anchored` are the coarse, per-process placement the Former placement lane uses (`Proofs.Former.PlacedLane`, `definitionAt`). `Nests` is IL-level. The anchor sources also read Multi-Instance runs, compensation records, called roots and held raises, none of which `Nests` records.

Census (by `grep`) of Ops fields whose only anchor premise is coarse and whose effect `Nests` reads:
- `ScopesOps.begin` (proved false);
- `MultiInstanceOps.enter`, `.begin`, `.defer` (and possibly `.stage`);
- `PropagationOps.begin`, `.occur` (and possibly `.rollBack`);
- `RunsOps.occur` (`ResumedBy`).

That is about 8 fields in 4 records. The `subscribe*` fields carry `Anchored` too, but they arm items `Nests` does not read, so `Nests.same` fills them.

The supplier of a replacement premise is, as far as read, the record's own feature:
- **Scopes:** proved (2 call sites, `entered_placed`).
- **Multi-Instance:** instance scopes and begins are its own (`.self`). Unverified.
- **Propagation:** a boundary lies at its host's level. Unverified.
- **Compensation `RunsOps.occur`:** the resume of a stored run. This overlaps C1's compensation-context case. Unverified.

## 9. Q4 re-estimate

Prior: 16–45.5 h, the sum of unmeasured priors (reprice draft, row Q4).

| Sub-item | Prior (h) | Now (h) | Status |
|---|---|---|---|
| ghost: `Steps`/`Kept`, `StartHolds`, `Unordered`, `ExposedPairs` in general | 4–8 | 4–8 | **unmeasured** as general proofs. Measured: the pair instance composes in 9.5 min with no missing lemma, for split siblings of the catch and terminate kinds. That is evidence of fit, not a rate for the universal proofs. |
| `Kept` | 1–2 | 1–2 | unmeasured |
| `EnabledUnrun` | 1.5–4 | 1.5–4 | unmeasured |
| trigger-less readiness | 0.5–2 | 0.5–2 | unmeasured; the regrouped-lineage pair was not exercised (no plain-End effect) |
| `NestedKey`, other scope-opening kinds | 1–1.5 | 1–1.5 | unmeasured (the hubs ratio on `enter`) |
| `NestedInv` fills, mechanical (172 fields) | 1–8 | 0.9–4.3 | **measured-scaled**: 18 s per field measured on 12 `ScopesOps` fields; ×1–5 for heavier records; 172 × 18 s = 0.86 h |
| **new:** the `BeginAnchored` gap (~8 fields' premise change, caller lemmas, census rerun) | – | 1–4 | **unmeasured** except Scopes' (1 field and 1 caller lemma in about 2 min). Placeholder: 8 fields × (field change plus caller lemma at 5–30 min), plus the shape-delta census |
| `occursIssued` | 1–2 | 1–2 | unmeasured |
| C1 | 4–8 | 4–8 | unmeasured; may absorb `RunsOps.occur`'s gap |
| `CalledOnce` | 1–6 | 1–6 | unmeasured |
| removal bridges, T56 widening | 1–4 | 1–4 | unmeasured |
| **Total** | **16–45.5** | **≈17–46** | the measured share is the mechanical fill only (≤ 4.3 h of the high end) |

Scaling rule used: the only measured rate (18 s per `ScopesOps` field) multiplies the hubs report's field count. It is ratioed 1–5× because Subscriptions (38), Work (29) and Runs (23) have heavier fields than Scopes' wrappers.

The measurement does not move the Q4 total materially. It moves risk:
- the mechanical fills are cheap;
- the `NestedInv` route has a shape defect (`BeginAnchored` too coarse) that the prior did not price and that must be decided before the fills.

## 10. Hub judgment

- **One-pair evidence: no hub.** Every premise is owned by admission, IL/Flow, Step, Laws.State or K5b's own lane (section 4). None is a fact about another feature's producers.
- **`ScopesOps` fill: two premises the record lacks.**
  - **`occursIssued`** is the known cross-producer fact. It is already priced in the hubs report as a `QueueSound` clause filled at its 11 producer fields (a priced fill, not a hub). If it were made a premise on other features' callers, it would be form 2.
  - **`BeginPlaced` on `begin`** is supplied locally by Scopes (proved). For the other ~7 fields, owner-local supply is unverified. A field whose caller lives in another feature would make it form 4. Before adopting, the root should run a caller census of those fields (`git grep` of `ops.<field>` per record).
- **Census run.** `node scripts/hub-census.ts --base 0188eb5c1…` reports every count 0 (`review-c/q4/census-delta.txt`). The spike adds files only under `spikes/`. A design that changes `ScopesOps.begin` and the MI, Propagation and Runs fields would show 4 records' premise deltas, and the census must be rerun on it.

## 11. Decision for the root

**Recommendation:** fix the `NestedInv` route's `begin`-class premise before pricing or starting the fills. Add an IL-level placement premise (`BeginPlaced`, or `PlacedAt` for `enter`/`occur`) beside the coarse anchor on the ~8 census fields, each supplied by its own feature's callers. Do not refine `Laws.Flow.Anchored` itself.

**Rationale:**
- The refutation shows the record is false as stated, so no fill rate matters until it changes.
- Adding a premise leaves the `WellFormed`, Cancellation and Former fills untouched: they ignore the premise.
- Refining `Anchored` would change a type that the Former placement lane and `FrameAlongside` consume across every feature.
- Scopes' supply is proved, in about 2 min.

**What would tip it:** if the caller census finds one of those fields called from another feature's hook, that field's premise is form 4. Then `Nests` should instead gain clauses that place Multi-Instance runs, compensation records and raises at IL level. Their preservation would sit at the producer fields, like route (B) for `RootAlone`, at a priced one-time fill.

## 12. Unverified, collected

- That `NestedInv ctx.program a3` holds. The refutation is conditional on it. If it fails, K5b's invariant itself is broken at a reachable state, which is worse.
- Owner-local supply for the MI, Propagation and Runs gap fields.
- `entered_placed`'s `reserved` half: that a reservation a Scopes begin names is of the begun element. It was taken as a hypothesis and not discharged at `behaveSubProcess_keeps`' inner reservation.
- `WellFormed` at `a3` through `reaches_wellFormed`. It was not plumbed.
- The 1–5× ratio for heavier Ops records.

## 13. Follow-up for the root: `NestedInv` at `a3` and the caller census

Commit `8913f5a0ef82abc29bf13f3edfa488901cce2817` on `spike/k5b-q4`, pushed to `archive.git`; the archive ref was verified equal. Files changed: `Q4Pair.lean` and `ScopesNested.lean`; new file: `spikes/k5b-q4/MultiInstanceNested.lean`. No Kernel module was edited.

### 13.1 `NestedInv` holds at `a3`, so the refutation is unconditional (2.6 min, 20:52:53–20:55:29)

- **The opening is restated in pieces** that `Proofs.Concurrency.OpensAttempt` names:
  - the start stimulus commits `B` (`Committed.start`);
  - `B.status = .running`;
  - the command's transition is `command Registry.hooks ctx data` (`RunsTransition`'s first disjunct);
  - `advanceClock` on cleared `B` gives `C`;
  - the microstep from `C` gives `start`.

  `ctx` is now `inputCtx … (some B) i1`, the context `Step.step` uses. (Under `orderInvariant`, `withTakeOrder` ignores `before`, so the earlier `none` context was the same `Ctx`.) Every earlier theorem re-elaborated unchanged on it.
- **`formed_start`.** `WellFormed P start ∧ Between start` follows from `Concurrency.opensAttempt_settles`, instantiated with the registered lane exactly as `Proofs.Step.registered_unrefused` instantiates it:
  - `registered_contract registeredOps_wellFormed`, `phases`, `complete_keeps`, `registered_framing`;
  - `committed_atRest`, `initial_wellFormed`, `initial_between`.
- **`formed_a3`.** `Proofs.Step.reaches_wellFormed` along `derived`'s `Reaches`. This is a generic theorem, not `native_decide`.
- **`nests_a3`.** `Nests ctx.program a3 := NestsCheck.nests_of (by native_decide)`.
  - `NestsCheck.nestsB` is a Bool restatement of `NestedKey ∧ ScopePlaced`: each of the clauses `root`, `occurrences`, `flows`, `queued` and `occurs` over the state's finite lists.
  - It is proved sound for every program and state (`nests_of : nestsB program s = true → Nests program s`). It is not an equivalence: `liesB` decides `LiesIn`'s `root`, `top`, `inside` and `self` cases and never `called`, so it can only under-approve. The witness has no called instance.
  - Discrimination control N4: the same checker on `a3` with the misplaced begin of `E2` queued in `SP`'s scope occurrence is rejected ("`native_decide` evaluated that the proposition … is false").
- **`nestedInv_a3`**: `NestedInv ctx.program a3`. K5b's invariant holds at this reachable admitted state.
- **`scopesOps_nested_none`**: `¬ Laws.Scopes.ScopesOps ctx.program (Laws.Step.NestedInv ctx.program)`, with no hypothesis.
- **Axioms.** `propext`, `Classical.choice`, `Quot.sound` and `native_decide` axioms only. The latter come from `parsedOk`, `stimulusOk`, `bOk`, `bRunning`, `clockOk`, `startOk`, `ran1..3`, `running0..2`, `f_facts`, `nests_a3`, `sp_entry` and `flow_facts`. There is no `sorryAx`.
- **Controls N1–N3 were re-run on the current file**, and all fail as before.

### 13.2 Caller census of the gap fields (2.1 min reading, 20:55:34–20:57:41)

"Fills" construct the record and consume the premise. "Appliers" apply the field and must supply the premise. Sources: `git grep` of the field applications and record constructions, and the theorem enclosing each hit.

| Field | Fills | Appliers (file: theorem) | Applier's feature | Can the applier supply IL-level placement from its own feature's facts? |
|---|---|---|---|---|
| `ScopesOps.begin` | `Proofs/Step/Scopes.lean: scopesOps`; `Proofs/Cancellation/Registered.lean: scopesOps_alongside` | `Laws/Scopes.lean: implicitBegins_keeps` (240), `behaveSubProcess_keeps` (526) | Scopes | **Element half: yes, proved** (`entered_placed`, needs `IdsUnique` from admission). **Reservation half:** at the implicit site, yes, proved (`entered_placed_bare`). At the triggered-start site, **no**: it needs `InnerOfStart` (13.4), which only Subscriptions produces. |
| `MultiInstanceOps.begin` | `Proofs/Step.lean: multiInstanceOps` (344); `Cancellation/Registered.lean: multiInstanceOps_alongside`; `Proofs/MultiInstance/Formed.lean` (807) | `Laws/MultiInstance.lean: queueInstances_keeps` (451), reached from `MultiInstance.lean` (939) | Multi-Instance | **Yes, proved** (`entering_placed` from `Entering`, Multi-Instance's own record; `LiesIn.self`) |
| `MultiInstanceOps.defer` | same | `queueInstances_keeps` (460) | Multi-Instance | **Yes, proved** (same lemma) |
| `MultiInstanceOps.enter` (`Anchored` for `enterScope_nests`' `placed`) | same | `Laws/MultiInstance.lean: enterInstance_entering` (567); `Proofs/MultiInstance/Hooks.lean: enterBody_enters` (123) | Multi-Instance | likely, through `Entering.anchored` ("a body's element lies in its scope occurrence, held or entered for it"); **unverified** |
| `PropagationOps.begin` | `Proofs/Step.lean: propagationOps` (495); `Cancellation/Registered.lean: propagationOps_alongside` | `Laws/Propagation.lean: searchScopes_keeps` (660, 662), reached from `Proofs/Step/Contract.lean` (600) | Propagation (Contract only composes it) | likely: a caught Event Sub-Process declared in its scope (`childrenOf`, `LiesIn.inside`); **unverified** |
| `PropagationOps.occur` | same | `Laws/Propagation/Rules.lean: boundaryFire_keeps` (398), reached from `Propagation.lean` (448, 455, 478) and `Contract.lean` (594) | Propagation | host boundary: from `Nests.occurrences` of the host plus the boundary's IL level (`IdsUnique.boundaries`), likely; **unverified**. **Risk:** `LiesIn` has no case for a boundary at a called process's top level, because `.called` requires `program.element? id = some _`. Such a boundary's `occur` may be unplaceable, a `LiesIn` gap like C1. Not probed. |
| `RunsOps.occur` (`ResumedBy`) | `Proofs/Step.lean: runsOps` (603); `Cancellation/Registered.lean: runsOps_alongside` | `Laws/Compensation.lean: runs_keep` (1518, 1523), reached from `Compensation.lean` (1463), `Contract.lean` (409) and `Proofs/Compensation/Readiness.lean` | Compensation | the resume's placement comes from the stored run, Compensation's own producer. **Unverified**; overlaps C1. |

Further fields found with coarse anchors, outside the root's list:
- `WorkOps.begin` (`CalledAnchor`): its applier is in `Work.lean` (947), Work's own. Placement would go through `LiesIn.called`.
- `RunsOps.enter` (`RecordAnchor`): handler contexts, which is C1.
- `SubscriptionsOps.subscribe*` (`Anchored`): this matters only if `openSubscription` reserves occurrences that `Nests` reads. Unverified.

Every applier lies in the owning feature's Laws module. `Proofs/Step/Contract.lean` only composes the features' own keep theorems. No applier of a gap field is in another feature.

### 13.3 Second measured point (Multi-Instance, 20:57:41–20:57:58, one `env lean` run, green first try)

`MultiInstanceNested.lean` contains:
- `begin` and `defer` for `NestedInv`: the `WellFormed` fill plus `signal_nests`/`deferBegins_nests`, with `BeginPlaced` beside `BeginAnchored`;
- `instance_placed`: a bare begin in a scope occurrence entered for its element lies there (`LiesIn.self`); the reservation half is vacuous, since `names request = []`;
- `entering_placed`: the supply at `queueInstances_keeps`' requests, read off `Entering`.

Both measured points are cheap: Scopes took about 1.8 min for the field and its caller lemma; Multi-Instance took under 1 min for 2 fields and 2 supplier lemmas. Each needed only facts the applier already holds.

### 13.4 The `reserved` hypothesis

- **At `implicitBegins_keeps`: discharged** (`entered_placed_bare`; its begins have `reserved = none`).
- **At `behaveSubProcess_keeps`: restated exactly** as `InnerOfStart state entry.inner start`, i.e. `∀ occurrence ∈ state.occurrences, inner = some occurrence.id → occurrence.element = start`, where `start = innerStart? ctx header.id payload` (`entered_placed_inner`). Where it would come from:
  - `entry.inner` is the `inner` of the Event Sub-Process's begin request (`Step.Begin`: `ScopeEntry.inner := request.inner`).
  - Only `Feature.Subscriptions.fireEventStart` sets it, to `some item.id.occurrence`, the start subscription's reservation. (`Compensation.lean:114`'s `inner` is a local list, not a request field.)
  - So the fact is Subscriptions' producer fact (the reservation is of the subscribing start), together with an admission fact (an Event Sub-Process has one start with a subscription, so `innerStart?`'s `find?` names it).
  - Scopes holds neither, and neither does `WellFormed`: `InnerPlaced` records the reservation's scope, not its element.

### 13.5 Updated hub judgment and recommendation

**Hub judgment:**
- The element half of `BeginPlaced`/`PlacedAt` is owner-local wherever it was proved (Scopes, Multi-Instance) or read (Multi-Instance `enter`, Propagation, Compensation, Work). No applier is in another feature.
- **One premise is another feature's producer fact:** `InnerOfStart` at Scopes' triggered-start site, produced only by Subscriptions. As a premise demanded of Scopes' callers, it is census form 4, **a hub**.
- It does not need to be one if it is carried as a state clause instead. The clause, owned by K5b's `Nests` beside `ScopePlaced.queued`, would say: a queued begin's `inner` reservation is of its element's inner start.
  - It is filled at the field that queues the Event Sub-Process's begin. That field is Subscriptions' own, and its own facts give it.
  - Step's begin phase reads it when it pops the request and hands `entry.inner` to the behave hook.
  - This is the same route as `occursIssued`'s `QueueSound` clause: a priced one-time fill, not a hub. It is a shape delta on `ScopePlaced` and a premise delta on `ScopesOps.begin`, and the census must be rerun on that design.

**Recommendation:**
- Adopt `BeginPlaced` (or `PlacedAt` for `enter`/`occur`) as an added premise on the gap fields.
- Discharge `InnerOfStart` through a `Nests` clause on queued begins' `inner`, not as a premise on Scopes.
- Before adopting, probe one witness: a boundary on an activity at a called process's top level, which fires an `occur`. If `Nests` fails there, `LiesIn` needs a boundary case under `.called`. That is a type change in K5b's lane only (consumers per HUBS: `EqualBeside`, `Removal`, `EqualComposed`), and should be decided together with C1.
- **What would tip it the other way:** if the Subscriptions field that queues the Event Sub-Process begin cannot name the reservation's element from its own premises, the clause's fill itself needs a fact from elsewhere. Then the route becomes form 4 too, and the only clean option left is to have `behaveSubProcess` begin the start without carrying the reservation's identity across. That would be a kernel change and needs an owner decision.

**Gap item re-estimate:** about 1.5–6 h, previously 1–4 h, unmeasured except the two measured points.
- 4 remaining mechanical gap fields (Multi-Instance `enter`, Propagation `begin` and `occur`, Work `begin`) at 5–20 min each: 0.3–1.3 h.
- The `InnerOfStart` clause: 1–2 h, priced as `occursIssued`; unmeasured.
- A possible `LiesIn` boundary-under-`called` case: 0–3 h; unverified whether it is needed.
- `RunsOps.occur` and `RunsOps.enter` inside C1's 4–8 h.

**Q4 total: about 17–48 h.**
