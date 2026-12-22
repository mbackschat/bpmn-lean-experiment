# K5b reason C fills: calibration report (2026-12-22)

Clone `scratchpad/a2/k5b-checker`, branch `spike/k5b-cfills`, base `0df2561fba429e2ef635498530679daed5008a70`. Logs are under `review-c/cfills/logs/`, scratch scripts under `review-c/cfills/scripts/`, and the design patch is `review-c/cfills/design-d.patch`. All times are wall clock CET. The work started at 07:17:26 and the last Lean run ended at 07:55:31, about 38 min of the 3 h line. No kernel module was edited. Six spike files changed, and none of them has an importer.

## Summary

- **No form-4 hub was found.** The fill (d) invariant has only owner, State and admission suppliers. Census output is quoted verbatim below.
- **No counterexample was found on a reachable admitted run.** Two `HookContract` fields are false as typed for `NestedInv` on a reachable admitted state with a call Step never makes: `openBegun` (fill c) and `outflow` (fill a). Each needs a premise that Step's dispatch can supply, or an equivalent check in the hook. These are contract-shape findings, not kernel defects: the registered step with Step's own flag keeps `Nests` there (`control_unset`).
- **Every K5b route here touches hub paths.** `Kernel/Laws/State/*` is a hub path (`scripts/kernel-rebuild-model.ts` `hubPaths`), so any `WellFormed` or `Nests` change is a `kernel-shape` commit. That includes fill (d)'s `WellFormed` clause and the existing reason C retype itself.
- **Program-fact channel (reasoned, partly evidenced).** `NestedInv`'s contract needs a channel for admission facts. Reason C's `pt` counterexample shows `Nests` breaks on a non-admitted program, so no field set can hold for every program. Fills (c) and (d) both need such facts. I found no channel in `Kernel/Laws/Step/Nested.lean`. This is open and may be settled elsewhere.

## Step 1: control (verdict: done)

Time: 07:20:32–07:21:10.

1. I rebuilt `Kernel.AdmissionRegistry`, then its kernel importers `Kernel.Laws.AdmissionRegistry` and `Kernel.Run`, one target per call, all rc 0, each about 1–2 s (`b-admreg.log`, `b-Kernel.Laws.AdmissionRegistry.log`, `b-Kernel.Run.log`).
2. `spikes/k5b-reasonc/ReasonC.lean` as committed fails only at `pt_admitted`, because `native_decide` finds `admit pt = none` false (`s1-reasonc-asis.log`, about 3 s).
3. Ported to `pt_refused : AdmissionRegistry.admit pt = some "compensation.handlerEventSubProcessStart"`, it elaborates with rc 0 in about 1.5 s (`s1-reasonc-ported.log`). `r07_nests` still holds.
4. Axioms of `pt_refused` and `r07_admitted`: `propext`, `Classical.choice`, `Quot.sound`, plus `native_decide` axioms only.
5. The other importers of `Kernel.AdmissionRegistry`:
   - `Kernel.lean` is the full library and was not built, as prohibited.
   - `spikes/k5b-g1/G1.lean` elaborates with rc 0 in 38 s (`s1-g1.log`, 07:54:53–07:55:31).

Commit: `7207ddbb5`.

## Step 2: fill (d), the Compensation slot invariant (verdict: proved through every writer; integration measured by census, not built)

Time: 07:22–07:39:58. File `spikes/k5b-cfills/Listed.lean`, 1,000 lines. Commits `e2dc91485`, `b457027d0`, `796cb8caf`.

### Invariant

- `ListedBy program subject handler`: a named handler is listed in the `compensationHandlers` of its subject's own envelope.
- `RecordListed`: the record's own pair and every kept child's pair are `ListedBy`.
- `HandlersListed program c`: every record held in `retained`, a run's `pending` or a run's `running` is `RecordListed`.
- It holds for every program. Admission turns it into `handles`:
  - `ListedHandle program`: every listed handler `handles`.
  - `listedHandle_of_admit (admit = none)` proves it. This is the bridge from the new `handlerPlacement` check to `handles`, through `references_of_admit`, `element_of_admit` and the helpers `placement_of_activity`, `placement_of_scope`, `associated_of_listed` and `trigger_compensation`.
- Consumers:
  - `handles_of_held` and `handles_of_kept` give `handles program h` for a held record's or child's handler.
  - `begin_placed_of_handles` and `job_placed_of_handles` give exactly the `BeginPlaced` and `PlacedAt .flow` that `RunsOps.begin` and `stand` need for `Nests`.
  - `handles_checks`: a handler that `handles` passes `beginHandler`'s two checks. With the invariant, the register rows `compensation-handler-missing` and `compensation-handler-not-activity` (INVARIANT-CHECK-REGISTER.md:179-180, class O) become provable.

### Writers (C11)

The writers were enumerated from the write sites (`grep "compensation := "` over `Kernel/State`, `Kernel/Step` and `Kernel/Feature`):

- **State primitives:** `listed_retain`, `listed_putRun`, `listed_removeRun`, `listed_unholdContext`, `listed_dropScopes`, `listed_dropRetainedIn` (Removal.lean:196, Slots.lean:544), `listed_storeRun`, `listed_startRun`, `listed_eraseRun`, `listed_unholdRun`, `listed_dropRuns`, `listed_clearInside`, `listed_leaveScope`.
- **Hooks:** `listed_completed` (via `Laws.Compensation.placement_from`) and `runs_listed`. `runs_listed` is the fuel induction over `advance`, `release` and `beginHandler`, including `enterScope`, `retain` of the begun children, `openHandlerJob` and the signals. The remaining hook lemmas are `listed_compensate`, `listed_handlerCompleted`, `listed_handlerEnded`, `listed_dropWithin` and `listed_ready`.
- **Commit:** `listed_renameSlots`. It covers `renameSlotsAt` (its compensation is `(renameSlots r slots).compensation`) and `renameState`'s `renamedContent` (Rename.lean:369). Commit.lean:341 writes only marks.
- **Unverified:** that `recountIndexes` and `renameIndexes` leave the records alone. The grep shows no `slots` or `compensation` write in them.

### Application (C9) and axioms

- `r07_listed` decides `HandlersListed` at R-07's four real `Step.step Registry.hooks` states.
- `r07_held` shows the run is not vacuous: `r2` and `r3` hold `P`'s record with handler `K`, and it is running at `r2`.
- `r2_handles` derives `handles pr K` through `listedHandle_of_admit r07_admitted` and the invariant, not by deciding it.
- `r2_steps_formed` gives `WellFormed` at `r2` from the registered proofs.
- Axioms (`s2-listed-12.log`, `-17.log`, `-19.log`): every general theorem depends only on `[propext, Classical.choice, Quot.sound]`; `handles_checks` depends on `[propext]` only. The applications add `native_decide` axioms only.

### Negative controls (all fail as required)

- `control_bogus`: a record of `T` naming `T` is injected; both `¬ HandlersListed` and the checker return false.
- `control_crossed`: `K` is named under the wrong subject `T`; the invariant fails, because it reads the subject's own list.
- `control_T`: `handles pr T = false`.
- `control_pt`: the refused timer program `pt` lists `K` while `handles pt K = false`, so `¬ ListedHandle pt`. The bridge's conclusion is false without the new admission check.

### Hub census

Spike delta, `node scripts/hub-census.ts --base 0df2561fb…` (`census-spike.log`, 30.6 s):

> hub-census: 0 types with new strict (i) consumers outside their owner family, 0 new obligation fields, 0 vacuity facts changed, 0 producers with changed fan-in, 0 State producers added, removed or reclassified, 0 types with a changed shape, 0 retyped record fields, 0 law theorems with changed premises

The integration design was tested as a text-only scratch edit (`scripts/design-edit.py`):

- The script declared four files, `Kernel/Laws/State/Invariant.lean`, `Kernel/Laws/State/Frames.lean`, `Kernel/Laws/Compensation/Rules.lean` and `Kernel/Laws/Compensation/Runs.lean`, with a limit of +40 lines.
- The applied edit was +25/−4, and the patch is saved as `design-d.patch`.
- The census ran on the edit, which I then reverted with `git checkout --`. Nothing was built or committed.

The design census output (`census-design-d.log`), verbatim:

> types delta: `Kernel.Laws.Compensation.CompensationOps` 4->4 (+0) `+field listed;~field store`; `Kernel.Laws.Compensation.RunsOps` 5->5 (+0) `+field listed;~field store,begin,stand`; `Kernel.Laws.State.Narrows` `+field listed`; `Kernel.Laws.State.WellFormed` 405->405 (+0) `+field listed`; `Kernel.Program` 505->506 (+1), Laws/State:11->12. obligations delta: CompensationOps changed, new `listed`, retyped `store`, enumerating decls 2->2; RunsOps changed, new `listed`, retyped `store,begin,stand`, 2->2. Summary: 1 types with new strict (i) consumers outside their owner family, 2 new obligation fields, 0 vacuity facts changed, 0 producers with changed fan-in, 0 State producers added, removed or reclassified, 4 types with a changed shape, 4 retyped record fields, 0 law theorems with changed premises

### Premises and their classification

| Premise | Supplier | Class |
| --- | --- | --- |
| P1: `RunsOps.begin` and `stand` premise `∃ subject, ListedBy program subject (some handler)` | Compensation's own law (`runs_keep` and `beginHandler_spec`, as `runs_listed` measures) | owner, not a hub |
| P2: `RunsOps.listed` and `CompensationOps.listed` fields | the new `WellFormed` clause, 2 fills each (`Proofs/Step.lean:575,614`, `Cancellation/Registered.lean` alongside) | per-record field the records already carry, priced |
| P3: `store` premise `HandlersListed program compensation` | Compensation's callers, from the writer lemmas above | owner |
| P4: `WellFormed.listed` with a `Narrows` frame default `by exact fun _ => id` | State; about 8 explicit `WellFormed` constructions in 7 files (CompactedKeys, Sample, Keeps, Issuer, Initial, Frames, Enter) | frame default per mutator, priced; a `kernel-shape` hub-path edit |
| P5: `ListedHandle program` | admission (`listedHandle_of_admit`) | admission; needs the program-fact channel |

`Kernel.Program` +1 is `ListedBy` reading `program.elements` and envelopes, which is IL data: ordinary, not form 4.

### Cheaper alternative (D2', not built)

Strengthen `beginHandler`'s existing runtime check from "Activity or Scope" to "compensation handler":

- This touches `Feature/Compensation.lean` and its TypeScript pair, which are not hub paths.
- `beginHandler_spec` then supplies `handles` to `begin` and `stand` directly. No `WellFormed` clause is needed, and Runs.lean has a 56-module cone instead of Invariant.lean's 222.
- The invariant proved here becomes the check-first argument that the check never fires.

### Unmeasured estimates

- Landing D1 (the `WellFormed` route): about 2–5 h of agent time, including the root's 222-module cone. Spike rate: the full writer set and application took about 18 min for about 1,000 lines.
- D2': about 1–2 h plus the TypeScript pair.

## Step 3: fill (c), the `openBegun` placement premise (verdict: the field is false as typed; a premise is unavoidable; slice measured)

Time: 07:40–07:45:31. File `spikes/k5b-cfills/OpenBegun.lean`. Commit `d805f5019`.

### Counterexample to the field: `field_false`

- Program and stimuli: admitted `mibw` (`spikes/k5b-notself/fixtures/mibw.program.json`), started with `items = ["a","b"]`.
- State: `s`, the committed start state.
- Every premise of `HookContract.openBegun` holds:
  - `NestedInv p s`, from `registered_startIs` plus the checker;
  - `inst` is a begun instance of the looping `X`, continuing by `.multiInstance`;
  - its scope stands, and `opened = none`.
- `Registry.hooks.openBegun ctx inst true none s = .ok after`, and `¬ Nests p after`: `XB`'s reservation stands in `X`'s instance scope occurrence.
- Step never makes this call (`step_flag`: `opensBoundaries` is false for `X`). With Step's flag, `Nests` is kept (`control_unset`).
- Axioms: `propext`, `Classical.choice`, `Quot.sound`, plus `native_decide` axioms (`s3-open-6.log`).

So no route leaves both `HookContract` and the hook unchanged.

### Route R1: a `HookContract.openBegun` premise

- Premise: `boundaries = true →` the host's element does not loop, or the host is the body.
- Supplier: Step's own dispatch, at `Laws/Step/Begin.lean:266`, `Laws/Step/Keeps.lean:205` and `Proofs/Concurrency/EqualFrame.lean:45`. The fills at `Proofs/Step/Contract.lean:776` ignore it.
- Cost: 4 files edited, and `Laws.Step.Contract`'s cone is 138 modules (`scripts/rdeps.py`).
- Red flag: it changes a hook contract.
- The body case also needs "a body occurrence's continuation has no `body?`", an invariant I left unverified (true at `s`).

### Route R2: a check in `Feature.Subscriptions.openHost` (no `HookContract` or hub-path change)

- The check: open no boundaries for a host with `host.continuation.body?.isSome`.
- Behavior is neutral on every Step call, because instances get `opensBoundaries = false`. This is reasoned and unverified; the TypeScript kernel probe should confirm it.
- Cost: Lean cone 47 modules, plus the TypeScript pair.

### Slice, measured

- `boundary_lies` and `boundary_placed` restate CSelf's `boundary_placedC` against the kernel's reason C, with premise `selfReason program o.continuation o.element = false`.
- `unreasoned_of`: no instance continuation and `handles = false` give that premise.
- `openSubscription_nests`: one subscription keeps `Nests`, for any site role and `released`.
- Application (C9): `xb_placed` places `XB` at the body's scope on the real state, with no `notSelf` premise.
- All axioms are the standard three.

### Premises the full fill still needs

| Premise | Supplier |
| --- | --- |
| the R1 or R2 fact | Step or the hook |
| `handles h → boundaries = []` | admission, `compensation.handlerBoundary` |
| `one`, `unique`, `bound` (canonical identifiers) | admission, `canonical_of_admit` |

None of these is form 4.

### Unmeasured

- The `foldlM` composition with `WellFormed` carried per step, gateway arms, and `openStarts` (Event Sub-Process starts via `PlacedIn.below`).
- Estimate: about 1.5–4 h plus the chosen route's cone.

## Step 4a: fill (a), Flow `outflow` (verdict: the field is false as typed; a premise is unavoidable)

Time: 07:46–07:48:05. Same file. Commit `31361b801`.

### Counterexample: `outflow_field_false`

- Same state `s`.
- `inst` leaves by `.outgoing`.
- `LeavesFrom (NestedInv p)` holds with `held = s`.
- The registered `outflow` returns `.ok leftOut`, and `¬ Nests p leftOut`: a token for `X`'s successor stands in `X`'s instance scope occurrence.
- Step dispatches `outflow` only on a `.flow` continuation (`continueAfter`).

### Routes

- **R1:** premise `occurrence.continuation = .flow` on `HookContract.outflow`, plus a conjunct on `continueAfter_ok` (`Laws/Step.lean:1014`, cone 101) and its use at `Laws/Step/Keeps.lean:74`.
- **R2:** a guard in `Feature.Flow.outflow` (cone 46, plus the TypeScript pair).

### Further premises (unverified)

- **IL level:** a flow's target shares its source's `ilParent`. This is likely admission's `ReferencesPlaced`.
- **Handler outflow:** a compensation handler continuing by `.flow` lists no outgoing flows.
- **Pre-existing gap, the hub risk of this fill:** `LeavesFrom`'s named-complete branch (Sources.lean:80) gives flows without `Lists`.
  - Closing it with a `Nests` clause on queued `complete` signals would key on four producer families: Flow.lean:37, Subscriptions.lean:486, Compensation.lean:307 and Scopes.lean:116. That is potential form 4.
  - Making the named branch carry `Lists` instead is Flow-owned (Sources.lean, cone 146). Its producers must then prove `Lists`: `fireJob` already checks `outgoing?`, while the others are unverified.
  - Calibrate this first.

Estimate (unmeasured): 2–5 h.

## Step 4b: fill (b), Subscriptions `jobBegin`, `jobRelease` and `jobHandler` (verdict: `jobRelease` proved; the other two proved under one named premise)

Time: 07:48–07:51:56. File `spikes/k5b-cfills/Jobs.lean`. Commit `71e6d8f63`.

### Proved

- `jobRelease_nests` comes from `WellFormed` (`owned.itemOccurrences`, `distinct.occurrencesKeyed.eq_of_id`) and `Nests` alone. No new premise.
- `jobBegin_nests` and `jobHandler_nests` hold given `unbodied`: the anchor's continuation has no `body?`. They work by `PlacedIn.rework` from the anchor's placement.
- Application: `r2_jobHandler` on R-07's real `r2`, with `hJob_unbodied` decided there; the anchor is `.flow`.
- Control: `control_unplaced` uses `mibw`'s instance. It lies in its own scope by its body continuation, and read by `.flow` it lies nowhere, so the premise is necessary.
- All axioms are the standard three, plus `native_decide` in the applications.

### The missing fact

`WellFormed.sited` does not give `unbodied`. `JobPhase.Stands` (`Kernel/State/Wait.lean:273-282`) fixes `intoBody` for `.staged` (true) and `.counted` (true), but leaves `.before` and `.handler` free. Their openers, `openSubscription` through `Flow.openJob` and `openHandlerJob`, both reserve with `.flow`.

- Supply: add `intoBody = false` to the `.before` and `.handler` cases. This is a hub-path edit (`Kernel/State`, kernel-shape).
- Its opener obligations already exist per opener in `ItemsSited`, so they are priced and not a hub.
- `jobOccur` was not examined.

Estimate (unmeasured): 1–3 h.

## Step 5: the 9 user spikes (verdict: 2 ported and timed; 3 already green)

As-is sweep, one file at a time, 07:52:00–07:52:30 (`s5-asis-*.log`):

| Spike | As-is result |
| --- | --- |
| `k5b-d2/D2Start` | rc 0 |
| `k5b-q4/ScopesNested` | rc 0 |
| `k5b-hubs/NestedEnter` | rc 0 |
| `k5b-cself/CSelf` | 7 errors |
| `k5b-f2/F2Nested` | 37 errors |
| `k5b-notself/NotSelf` | 21 errors |
| `k5b-q4/Q4Pair` | 8 errors |
| `k5b-q4/MultiInstanceNested` | 1 error |
| `k5b-layers/EndInstance` | 2 errors |

The three green spikes have no `sorry`.

### Ported

- **`NotSelf`**, the checker-retype class, 07:52:40–07:53:46, about 1 min, final elaboration 3 s. Commit `7c0a2ac96`.
  - I swapped in reason C's checker with `not_lies`, gave `boundary_lies` and `boundary_placed` a work argument, and used `placed_complete` in the refutations.
  - **The finding changed:** the separating countermodel `moved` is no longer a `Nests` state (`moved_not_nests`). Under reason C, `Nests` itself gives `notSelf` for a body, which the spike had refuted under the old `self`.
- **`MultiInstanceNested`**, the reason-supply class, 07:53:53–07:54:34, about 40 s, 3 s. Commit `fa6f10c18`.
  - `instance_placed` now needs `bodied` and `looped`.
  - `Entering` supplies the continuation but not `loops`, so `entering_placed` takes `looped` per request as a premise. This is the Multi-Instance-owned supply gap the reason C report named; I did not establish it.

### Extrapolation (unmeasured)

- `F2Nested` and `Q4Pair` follow the same checker class as `NotSelf`: about 2–10 min each.
- `EndInstance`'s line 320 needs one work argument (`PlacedIn ctx.program entry d`) plus its cascade: about 5 min.
- `CSelf`'s `.old` maps need a `selfReason` premise: about 10–20 min.
- Risk: as with `NotSelf`, a port can change a spike's conclusion. Each port needs its findings re-read, not only a green build.

## Edited modules and importers built

Edited (spikes only, none imported by anything):

- `spikes/k5b-reasonc/ReasonC.lean`
- `spikes/k5b-cfills/Listed.lean` (new)
- `spikes/k5b-cfills/OpenBegun.lean` (new)
- `spikes/k5b-cfills/Jobs.lean` (new)
- `spikes/k5b-notself/NotSelf.lean`
- `spikes/k5b-q4/MultiInstanceNested.lean`

Each was elaborated alone through `./scripts/lake.sh env lean` under `nice -n 10 timeout`.

Kernel targets built:

- `Kernel.AdmissionRegistry`, then its importers `Kernel.Laws.AdmissionRegistry` and `Kernel.Run`, to bring the base fix up to date.
- `spikes/k5b-g1/G1.lean` elaborated.
- `Kernel.lean`, the full library, was not built.

No `lake` or `lean` was invoked directly, and there was no full-library build.

## Unverified premises

1. `recountIndexes` and `renameIndexes` leave compensation records alone.
2. A body occurrence's continuation has no `body?` (R1 of fill c).
3. R2's behavior neutrality, to be confirmed with the TypeScript kernel probe.
4. A flow's target shares its source's `ilParent` on admitted programs.
5. A `.flow` handler has no outgoing flows.
6. Who builds `LeavesFrom`'s named branch, and whether those flows satisfy `Lists`.
7. The C5 concern, not probed: in a Compensation Event Sub-Process that compensates the enclosing Sub-Process's records, the handler context's `NestedKey` versus `RunsOps.enter`'s `RecordAnchor`.
8. Whether a program-fact channel for `NestedInv` already exists elsewhere in the K5b design.

## Docs the brief cited that do not exist

The README "Checkpoint (2026-12-22)", the "Q4 row" and countermeasure C12 exist neither on the spike branch nor at main `b899a2e47`. I used C5, C9 and C11 from `docs/kernel/k5b/REVIEW-MISSES-LEDGER.md`.

## Final state

Branch `spike/k5b-cfills` on the archive at `fa6f10c188df293f306df1e907adcffaf7023f04` (verified by `git -C ../../archive.git rev-parse`).
