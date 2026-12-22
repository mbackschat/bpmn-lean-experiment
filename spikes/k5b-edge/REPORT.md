# K5b option A calibration: the Data gate, `EdgeRecorded` and the arrival unit

Spike branch `spike/k5b-edge`, based on `spike/k5b-q3` (996d0b01662041495ce4e933511ef33fb3925537). Final commit 7d9f5ddd9d632d1e088eb4f60b48d12681b1ba77, pushed to the scratch archive (`archive.git`), ref verified equal. Spike file: `spikes/k5b-edge/Edge.lean` (namespace `K5bEdge`). Evidence lives in `review-c/edge/`: the timing log, elaboration logs, `axioms.log`, `census.log` and the probes in `probe/`.

## Verdict

- **Gate.** Done. Behaviour-neutral by its single producer. Every importer elaborates.
- **`EdgeRecorded`.** Stated. Its closing law (an offer of the pending writes restores the records) is proved.
- **Arrival unit.** The arrival unit (`tokenUnit … (.flow …)` through `takeFlow`) is proved to keep `EdgeRecorded`, with premises listed by owner. It took **7.2 min** of wall clock (measured), far under the 1 h trigger.
- **Q3 point 1 is false as stated.** The claim was that every Conditional item armed in a unit is evaluated in that unit. A begin whose outer dispatch fires an item that interrupts it returns before the first evaluation, so the items it armed cross the unit boundary unevaluated (`lastValue = none`).
  - By reading the code and probing it, I found **no observable order dependence**. The interrupting firing runs in the next signal batch, which runs whole, in fixed order, before any schedule choice. Under `orderInvariant`, the only begins that carry outward writes leave no sibling batch.
  - So `EdgeRecorded` must be restated at **choice points**, not unit boundaries. Items doomed by a queued withdrawal need accounting.
  - This is a design change. It is not a counterexample to `sound`.
- **Q3 point 2 (scope removal).** The visible-chain half is proved for `ClearsInside`. What remains is stated precisely below.
- **No stop trigger fired.**
  - The arrival unit needed no fact about another feature's behaviour.
  - The gate is neutral.
  - The hub census tool finds no hub.
  - The hand check finds H7 (shared-invariant preservation burden) and H16 (schedule-bound proof) exposure, which the root must judge. See the hub judgment below.
- **Re-estimate of option A: 14–33 h (2–4 agent-days).** About 2 h of it is at the measured rate. The rest is unmeasured and dominated by the choice-point restatement, the begin and behaviour fills, removal completeness and integration.
- **Option B, measured.** Coarsening admission's `mayMakeTrue` changes the verdict of **0 of 1,232** corpus programs (121 of them under `edge` + `orderInvariant`). It newly refuses one admitted fixed witness, the schedule oracle's F2 control `conditionalsInLine(false)`.
- **Recommendation: B.** See the last section.

## 1. The Data gate

Change in `Kernel/Feature/Data.lean`, the only executable edit:

```lean
def offers (ctx : Ctx) (writer : Writer) : Bool :=
  writer.offered || ctx.program.options.technicalFailure != .incident
...
    .ok (noted.setVariableAs (offers ctx writer) target name value)
```

The edit was followed through every dependent:

- `Kernel/Laws/Data.lean`: six uses of `writer.offered` became `Feature.Data.offers ctx writer`, in `write_ok`, `write_noted`, `writeOutputs_keeps`, `writeOutputs_induction` and `write_outward`.
- `Kernel/Proofs/Former.lean:227`: the same substitution.
- `Kernel/Proofs/Concurrency/EqualNames.lean:166`: the simp set gains `Feature.Data.offers, plain.offered, Bool.true_or`.

No TypeScript was edited. The TypeScript pair would change at landing, never in the spike.

**Neutrality argument (by reading, re-checked at the end).**

- The only producer of `offered := false` is `Kernel/Feature/Work.lean:663`, the outward `.write` of a worker failure report. A second producer would be `localWrites … false` at `:666`, which reaches `Writer.offered` through its `offered` parameter.
- Both sit inside the `| .incident =>` arm of `.technicalFailure message (some worker)` (`Work.lean:647–666`). Under `.hostFailure` that arm is `unsupported`.
- Every other `Writer` uses the default `offered := true`. `Writer` has no JSON codec. `Run/Fixture.lean`'s `transientHooks` changes only `transients`.
- The TypeScript mirror has the one producer at `packages/kernel/src/feature/work.ts:880`, in the same arm.
- So on every program, admitted or not, `offers ctx writer = writer.offered`. The edit is behaviour-neutral.

**Lemmas** (`Edge.lean:52`, `:62`):

- `Gate.offers_of_orderInvariant`: under an admitted profile with `branchSchedule = .orderInvariant`, `offers ctx writer = true`. It goes through `Laws.Admission.Profile.standards_of_options`, since `technicalFailure == .incident` is unclaimed in `orderClasses`.
- `Gate.write_logged`: a successful offered `Data.write` is `setVariable` (logged) on `holdTransient` or `recordWrite`.

**Builds**, each run alone, each exiting 0:

| Target | Time |
|---|---|
| `Kernel.Feature.Data` | 2 s |
| `Kernel.Laws.Data` | 1 s |
| `Kernel.Proofs.Former` | 1 s |
| `Kernel.Proofs.Concurrency.EqualNames` | 7 s |
| `Registry` | 1 s |
| `EqualTerminate` | 17 s |
| `EqualThrow` | 0 s |
| `EqualFire` | 3 s |
| `EqualWriter` | 0 s |
| `EqualTask` | 1 s |
| `Proofs.State` | 0 s |
| `Proofs.Step.Contract` | 0 s |
| `EqualSettled` | 0 s |
| `EqualWrite` | 1 s |
| `Proofs.Step` | 0 s |

Spike importers, through `env lean`, each exiting 0:

| File | Time |
|---|---|
| `k5b-q3/Arrival` | 1 s |
| `k5b-q3/Offer` | 4 s |
| `k5b-layers/EndingTerminate` | 1 s |
| `k5b-statesquare/SharedSquare` | 4 s |
| `k5b-induction3/EstablishKinds` | 10 s |

The Data cascade took about 40 s in total.

## 2. The statements

```lean
def Recorded (ctx) (s) (item) : Prop := ∀ detail trigger,
  item.kind.view.conditional = some detail → itemCondition? ctx item = some trigger →
  ∃ value, predicateHolds ctx s (homeScope s item) trigger.condition = .ok value ∧ detail.lastValue = some value
def EdgeRecorded (ctx) (s) : Prop := ∀ (key : ItemKey) item, s.openItems[key]? = some item → Recorded ctx s item
-- mid-unit form: every item is recorded or reached by a pending (logged, not yet offered) write
def Covered ctx skip writes s item := Recorded ctx s item ∨ (skip item = false ∧ ∃ w ∈ writes, s.inSubtree w.scope (homeScope s item) = true)
def Pending ctx program s := WellFormed program s ∧ ∀ k item, s.openItems[k]? = some item → Covered ctx (fun _ => false) (s.writes.drop s.draft.offered) s item
def KeepsPending ctx program f := ∀ s t, Pending ctx program s → f s = .ok t → Pending ctx program t
```

`Base` is a frame on scopes, owners, variables and the clock. `Kept` is `Base` plus item shapes, writes and the offered count.

## 3. Theorems, premises and owners

**Closing law.** `offerBeside_closes` (`Edge.lean:433`) states: under `.edge`, `SubscriptionsOps … WellFormed`, `unfiltered` and every item `Covered` by `writes`, `offerBeside skip ctx writes s = .ok (t, _)` gives `Kept s t ∧ EdgeRecorded ctx t`. It is built from:

- `evaluateItem_done`, `chain_done` and `writeStep_done`;
- `offerBeside_fold`, an unfold-rfl onto a verbatim copy of the fold body;
- `fold_done`, which uses `Laws.Subscriptions.offerBeside_keeps` on each prefix for `WellFormed`.

**Arrival unit.** `arrivalUnit_keeps` (`Edge.lean:601`) states: from `WellFormed s` and `EdgeRecorded s`, `tokenUnit hooks ctx unit (.flow flow scope source) s = .ok t` gives `EdgeRecorded ctx t`. The stages it composes are:

- `takeToken` and opening;
- `takeFlow`, through `takeFlow_keeps` with the registered `evaluateTaken`;
- the deferred body: `arriveTarget`, then `absorb`;
- `conclude`, through `conclude_records`: the cancelled fold, `processEnd`, `journalDraft` (`writes := []`), the registered `written` offering the pre-journal pending writes (`written_closes`), `queueReleases`, groups and `queueBatch`;
- the reporting reset.

**Registered corollary.** `arrivalUnit_registered` (`:672`) is the corollary for `Registry.hooks`. It fills `written`, `evaluateTaken` and `take`, the last through `take_keeps` (`:657`) on a flow with no take listener.

| Premise | Content | Owner |
|---|---|---|
| `edge` | `conditionalRetrigger = .edge` | Profile |
| `ops` | `SubscriptionsOps program (WellFormed program)` | Subscriptions/State (K5a); also a premise in `Proofs/Cancellation/Registered.lean:599` |
| `unfiltered` | every Conditional's filters pass every write | Admission (`event.condition.filter`, `Admission/Subscriptions.lean:43`) |
| `silent` (registered form) | the flow has no take listener | Admission/Listeners (`siteRefusal`) |
| `taken`, `opened`, `marked`, `journalled` | plain edits keep `WellFormed` | Step/State (K5a) |
| `ofTarget` | the target's begin or job keeps `Pending`, for every element kind | Step (begin stages) + Subscriptions (arming, evaluation) + Data (entry writes) + Scopes (entry) + each behaviour's owner |
| `ofAbsorb` | the absorbed completion keeps `Pending` | Step + the completing feature |
| `cancelled` | `hooks.cancelled` keeps `Pending` | Listeners (`cancelledEnds`, including `calledEnds`) |
| `ended` | `processEnd` keeps `Pending` | Step/Listeners (`processListen`) |

**Calibration lemmas** (proved; they discharge parts of `ofTarget`, `ofAbsorb` and the removal point):

- `visible_setVariable_far` (`:732`): a logged write at `target` leaves `visible x` unchanged when `inSubtree target x = false`. It walks the same parent chain as `climbsTo`, through `Laws.State.visible_go` and the new `climbsTo_mono`/`climbsTo_false`. This is the Data-local fact: every item a write may change lies in its subtree, which the logged event covers.
- `clears_visible` (`:786`): under `ClearsInside before after scope keep`, with `ScopesKeyed` on both sides, `visible home` is unchanged when no scope occurrence `home` lies `Within` is `StrictlyWithin scope`. Q3 point 2's visible half.
- `evaluateItems_done` (`:865`, with `evaluateItems_fold`): a begin's first evaluation (`evaluateItems`) records every item it is given and keeps every record. Stage 4b, on the path that was not interrupted.

## 4. Q3 point 1: "every Conditional item armed in a unit is evaluated in that unit"

**False at unit granularity (code reading, exact locus).**

- `Step/Begin.lean` `afterEntry`: `openStage` arms first, unevaluated (`openBegun`: `openHost`, `openStarts`). Then `evaluateBegun` runs.
- `Feature/Subscriptions/Conditions.lean:380–388` `evaluateBegun`: it first offers the unoffered writes to every item the begin did not open. That is a caught raise's carried writes, an Event Sub-Process start's values, and entry or listener writes. If such a firing `interrupts` the host, it returns `(state, true)` before `evaluateItems`. `afterEntry` then returns `.ok marked`.
- The armed items, the host's boundaries and the opened scope's Event Sub-Process starts, keep `lastValue = none` past the unit. The firing only queues `Signal.fire` (`fireAll`).

**Why no order dependence was found.**

- `Step/Order.lean` `enabledUnits` and FLOW-SEMANTICS-SPEC: signals drain before any token or idle check, and a batch runs whole in breadth order with no choice inside it (CIB-LIM-0061). So the interrupting item's occur, which withdraws the region and with it every armed item, runs in the next batch, before any choice point.
- Choices exist only between batches. Under `orderInvariant` with the standards options, the begins that carry outward writes into the outer dispatch are:
  - a Message Event Sub-Process start's Data Output, through a `deliver` input, one begin and no sibling batch;
  - a raise's carried writes, which reach only an interrupting Event Sub-Process (refused under standards) or a boundary's occur, which opens nothing.
  - Start listeners are refused.
- No sibling batch can therefore offer a write to the unevaluated items before the withdrawal.

**Probe.** `probe/unevaluated.ts`, `probe/orders.ts` and `probe/model.ts` exercise the TypeScript kernel with the schedule oracle's `everyOrder`. The model:

- P has an interrupting Conditional boundary B on `x`, and inside it a Message Event Sub-Process M whose start writes root `x`.
- Inside M sits a nested Conditional Event Sub-Process N.
- A root User Task `Hold` has a non-interrupting C on `x`, whose path writes root `z`. N reads `x`; z is written beside it.

Results:

- 20 orders, tier `none`.
- Every order runs B's occur before the writer's tokens: `M,C,B,ZW…` or `M,B,C,ZW…`.
- Admission refuses the model anyway (`flow.concurrentWrite` at P, Hold, M and N; `flow.concurrentInterference` at MS).

So the probe reaches the unevaluated state but finds no observable effect. It is not a proof of absence.

**Consequence for A.**

- `EdgeRecorded` cannot be a unit-boundary invariant. Restate it at choice points: states with no queued signal, where tokens and idle checks are chosen.
- Add a doomed-items accounting through the signal cascade. An unevaluated item lies in the withdrawal region of a fire signal queued by its own begin's offer. The batch runs whole. No signal of the batch, nor of any batch a choice may put first, offers a write to it before the withdrawal.
- That last clause is a Step-schedule fact (signals first, batches whole) plus a reachability fact about which begins carry outward writes (Profile/Admission). It is an H16 exposure: a widening of CIB-LIM-0061 or an admitted outward-writing begin inside a multi-signal batch reopens it.
- The arrival unit itself is unaffected: a flow-target begin carries nothing, and its entry writes land in the new frame. Its theorem holds as proved. The per-unit `EdgeRecorded` premise then becomes `EdgeRecorded` at the choice point the token unit starts from.

**Coverage on the path that was not interrupted.** This is still to prove, and it is precisely stated. The items `openBegun` arms are exactly those `evaluateBegun` evaluates:

- `openHost` boundaries ⊆ `State.attachedItems host.id` when `boundaries`. Index coherence, DC21.
- `openStarts scope` ⊆ `standingStarts ctx state scope`, found through the `elements` index, `passive` and the scope.
- The host's own items (a catch, Event-Based arms) are evaluated by their behaviour.
- Root starts are evaluated by `evaluateRoot`; Multi-Instance instance scopes by their own begins.

Owners: Subscriptions and State indices. `evaluateItems_done` closes the rest.

## 5. Q3 point 2: "removing a scope on an item's visible chain removes the item"

**Proved.** `clears_visible`: for any `ClearsInside` transition, an item whose home's `Within`-chain avoids the cleared interior sees the same variables. The cleared scope's own frame is kept (`variablesOwn`, `scopeStays`).

**Remaining**, stated per stage as part of `KeepsPending`:

- **R1 (survivors' chains avoid the interior).** For an item surviving `clearInside`, either `¬ Within before item.scope scope` and its home's chain avoids the strict interior, or it is a kept item (`item.id.occurrence ∈ keep`). This needs `homeScope` placement, home `Within` `item.scope` or the item occurrence's own scope, plus WF acyclicity. Owner: Subscriptions/State.
- **R2 (kept items).** Kept items keep their frames. `ClearsInside` lacks a field saying that scope occurrences owned by `keep` stay with their variables (`scopesInside` and `variablesInside` give only existence). It needs a new `clearInside` law, or a proof that the kept owners' frames are created after the clearing (the interrupting Event Sub-Process's begin). Owner: State/Scopes.
- **R3 (`homeScope` and `inSubtree` unchanged for survivors).** The owners index and the `Above` cells through `Equal.inSubtree_seen`. Owner: State.
- **R4 (the other removal operations).** `leaveScope` (via `leaveScope_eq` = clear + erase scope), `closeOwnItems`, `withdrawHost`/arms withdrawal, `endInstance`, and `Rename` at commit (`Recorded` under renaming). Owner: State/Scopes/Step.

**Non-Data variable producers.** Found while reading for the removal point; each needs a State-level fact:

- `MultiInstance.behaveBody` `bindLocals` counters (`MultiInstance.lean:313`). Excluded under `orderInvariant`: `multiInstanceCounters == .cibLocals` needs `declarationDepthFirst` (`orderClasses`), so the counters are empty.
- `Work.enterLocal` `bindLocals` (`:85`): instance-frame inputs at a fresh scope, before anything is armed in it.
- `State.dropTransients` at commit (`State.lean:571`). It changes `visible` with no logged write. Transients come only from host input codecs (`Run/Population.lean`, `Run/Fixture.lean`). **Unverified** whether any `orderInvariant` input can carry them.

## 6. `#print axioms` (`review-c/edge/axioms.log`)

All 17 checked theorems depend only on `[propext, Classical.choice, Quot.sound]`:

- `Gate`: `offers_of_orderInvariant`, `write_logged`;
- `Edge`: `evaluateItem_done`, `chain_done`, `writeStep_done`, `fold_done`, `offerBeside_closes`;
- `Edge`: `takeFlow_keeps`, `written_closes`, `conclude_records`, `arrivalUnit_keeps`, `take_keeps`, `arrivalUnit_registered`;
- `Edge`: `climbsTo_false`, `visible_setVariable_far`, `clears_visible`, `evaluateItems_done`.

I also checked that the `env lean` elaboration really checks this file: a deliberate `1 = 2` fails it.

## 7. Measured times (wall clock, `review-c/edge/timing.log`)

| Item | Time | Rounds |
|---|---|---|
| Data edit to all importers green | 19:45:03 → 19:47:01, 2 min | 1 |
| Arrival-unit preservation, design to `arrivalUnit_keeps` | 19:52:14 → 19:59:27, **7.2 min** | 9 (elab4 to elab11) |
| — of which `offerBeside_closes` | about 5 min | — |
| Take fill and registered corollary | about 1.2 min | 2 |
| `visible_setVariable_far` (Data-local) | 1.4 min | 2 |
| `clears_visible` (removal, visible half) | 1.5 min | 1, first try |
| `evaluateItems_done` | about 1.5 min | 1, first try |
| Finding 1 probe | 8 min | — |
| Option B probes | 2 min | — |

The whole spike ran 19:43 to 20:20.

As in Q3, these clocks measure lemmas whose cross-stage premises are hooks. They understate the stage fills and the redesign.

## 8. Re-estimate: option A against option B

**Option A**, scaling over all units:

| Component | Count | Cost | Basis |
|---|---|---|---|
| Unit compositions | about 15 kinds: tokens `flow` (done), `begin`, `deferred`; 10 `Signal` kinds; idle check; join round; finish | about 7 min each, so **about 1.75 h** | measured rate, extrapolated |
| Choice-point restatement and doomed-items accounting through a signal cascade (Finding 1); new design touching Step.settle's batch structure | — | **3–8 h** | unmeasured |
| Begin fills: arming ⊆ evaluated coverage through State indices, plus entry-write locality | — | **1–2 h** | unmeasured |
| Behaviour fills per element kind, each through `visible_setVariable_far`, `clears_visible` and logged-write coverage | about 20 kinds × 10–20 min | **3–7 h** | unmeasured; the rate of the calibration lemmas (1–2 min) suggests the low end for purely mechanical fills |
| Absorb, cancelled, processEnd and listener fills | — | **1.5–4 h** | unmeasured |
| Removal completeness R1–R4 | — | **2–5 h** | unmeasured |
| Non-Data producers (counters exclusion, fresh frames, transients reachability, renaming) | — | **1–3 h** | unmeasured |
| Wiring `EdgeRecorded` into `HookSound.sound` and the settle-agreement induction | — | **2–4 h** | unmeasured |
| **Total** | — | **about 14–33 h (2–4 agent-days)** | about 2 h at the measured rate; the rest unmeasured |

This raises Q3's unmeasured 8–24 h. Finding 1's restatement and the non-Data producers are new.

**Option B** (coarsen `MayMakeTrue` under `.edge`, and its admission mirror `mayMakeTrue`). The root's estimate is 2–4 h; I did not measure it. Its admission effect I did measure (`probe/optionB*.ts`), on a copy of the built kernel whose `mayMakeTrue` drops the `meets` clause:

- **Corpus** (`scenarios/`, every discovered scenario's program, deduplicated): **0 of 1,232** change verdict, 121 of them under `edge` + `orderInvariant`. By reading: no standards-profile scenario or `model-corpus` entry has a Conditional event beside an in-model writer. The CIB profiles run `declarationDepthFirst`.
- **No corpus program is newly refused, so there is no corpus example.** The concrete admitted program B newly refuses is the schedule oracle's F2 control `conditionalsInLine(false)` (`packages/kernel/test/a5-pairing-witnesses.ts:38`, pinned at `packages/differential/test/schedule-oracle.test.ts:55`):
  - a sequential `C1 (isPresent(a)) → W1 (writes outcome) → C2 (isPresent(b)) → W2 (writes outcome)`;
  - admitted today and race-free in every order;
  - refused with `flow.concurrentWrite` under B.
  - B would flip that fixed row, which needs an allowlist entry in `schedule-oracle-gate.ts`, and change the FLOW-SEMANTICS-SPEC restriction text.
- **Unchanged** among the 25 witness rows checked: every other A5 and join-round control, including `openedBesideWriter(…, "other")` and `hostsBesideWriter("other")`, whose admission does not run through `mayMakeTrue`.
- **Evidence limit.** I coarsened only the mirror function. If the law's other `MayMakeTrue` users (`Walk.lean:713`, `:822`, `Concurrent.lean:93`) force further admission coarsening for completeness, B refuses more than this probe shows.

## 9. Hub judgment

**Census tool** (`node scripts/hub-census.ts --base 996d0b0…`, `census.log`):

- `Kernel.Ctx` gains 1 strict site in `Feature/Data` (5 to 6). This is not a new consumer file.
- `Kernel.Writer` keeps 12 sites; they redistribute between Data and Laws/Data.
- 0 new obligation fields, 0 vacuity facts changed, 0 producer fan-in changes, 0 State producers changed, 0 shapes, 0 law theorems with changed premises.

**Hand check against the hub classes** (the tool does not see these):

- **H7 (invariant-preservation burden).** `EdgeRecorded` is a Subscriptions-specific clause that every mutator of variables, scopes or items must preserve. The burden lands on State producers, Subscriptions openers and Step's stage order. Some State producers need facts that only a profile exclusion or a feature's call pattern supplies: counters through `orderClasses`; transients, unverified.
  - It is not a premise on another feature's behaviour for the arrival unit. The stop trigger did not fire.
  - It is a recurring obligation on any later change that adds a variable, scope or item producer.
- **H16 (schedule-bound proof).** The resolution of Finding 1 rests on the signals-first, whole-batch schedule (CIB-LIM-0061) and on no admitted outward-writing begin sharing a cascade with another batch.
- **H18 (producer fan-in).** Each Conditional opener needs "evaluated in this unit, or doomed in this cascade". Today these are Subscriptions-owned openers.

**Judgment.** No hub by the census forms. By hand, A introduces an H7-class shared invariant with H16 coupling. Per the hub census rule (`docs/kernel/ARCHITECTURE-SPEC.md#hub-census`), the root must decide whether H7 here is a stopping finding (a recurring obligation on later producers) or a priced one-time fill over State producers.

## Recommendation

**B.** I double-checked the premises of this recommendation:

- B's soundness obligation needs no `lastValue` accuracy, because any write may make any Conditional true.
- Its measured footprint is zero corpus programs.
- Its one fixed-witness over-refusal is a model nobody ships.
- A costs 2–4 agent-days, mostly unmeasured, and carries an H7/H16 exposure.

What would tip it to A: a corpus or Product 2 model of the `conditionalsInLine(false)` shape, a Conditional catch downstream of a writer of an unrelated name, that must stay admitted. Or a hosted B run whose law-side coarsening (the evidence limit above) refuses materially more than this probe shows.

**Costly items to disclose:**

- A's estimate of 2–4 agent-days, unmeasured except the compositions.
- A's choice-point restatement, which crosses Step, Subscriptions and Scopes.
- The `dropTransients` reachability under `orderInvariant`, unverified.
