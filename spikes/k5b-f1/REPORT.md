# K5b F1: stale-item counterexample search, choice-point accuracy and the BC square (calibration, 2026-12-22)

Branch `spike/k5b-f1` in the scratch clone `a2/k5b-checker`, from `spike/k5b-q3` (996d0b01662041495ce4e933511ef33fb3925537); nothing cherry-picked from the Q4/Q9/checkpoint lineage. The executable kernel is unchanged: `packages/kernel/src`, `Kernel/Feature`, `Step`, `State`, `Admission` and `bpmn-source` have an empty diff between 996d0b01 and the parent `tracks-c` head b899a2e4, so the TypeScript probes and the Lean spike measure the same kernel. Spike commit: see the final line.

## Verdict

- **Outcome (a), a reachable stale or null item with two admitted concurrent offerers: none found.** Every harmful finding (`rise`, or a `nullFalse`) on an admitted model sat at a pick with exactly one enabled unit, a queued `fire` signal, and inside the region that fire withdraws (F8's doomed items).
- **Outcome (b), a P6 violation: none found.** No admitted model with a Conditional item checked at a pick showed a race tier other than `none`. The only non-`none` tiers were 4 `listOrder` shapes with Signal throws and no Conditional item (the known #216 hazard).
- **The weak invariant W (accuracy at a choice point, only for items two enabled units both offer) closes the admitted BC pair's offer square** under a gated item write. The square is (i) proved generally with W as a premise; (ii) W is established on the reached BC witness as a C9 application of a general closing law, and shown preserved through Pack's real unit.
- **W does not close every admitted co-offered pair.** Two admitted shapes have a co-offerer that genuinely changes the predicate value: a root non-interrupting Conditional Event Sub-Process beside a writer of its name, and a Sub-Process whose own content writes the name its Conditional boundary reads, beside a sibling writer. In both, the non-changing co-offerer's evaluation reads the binding the other writes, so no frame square holds (`espOverlap`). Every order still agrees (oracle tier `none`). These pairs need a commutation law, which is what I recommend over a stronger admission conflict.
- **Stop trigger reached for the general invariant proof.** Preserving W, or its inductive form, across units needs producer facts owned by Step, Data and State (census below). Per the brief, I stopped there; only the Subscriptions-owned closing law is proved generally.
- **Correction to Q3.** `EdgeRecorded` as Q3 states it ("every item accurate") is false on reachable admitted states: 8 admitted F8 models leave a doomed item that would `rise`, at a unit boundary (one enabled unit, queued fire). The inductive form must exempt items a queued fire withdraws.

## Part 1: the search

### Harness

- The clone's own compiled kernel is in `f1/current` and `f1/reader` (`tsc`, exit 0), loaded through hooks in `f1/setup.mjs`.
- **Accuracy monitor** (`choiceTap`, injected after `const firing = round.length > 0;` in `step.js`). At every non-round settle pick under `.edge`, it evaluates every open Conditional item off the record and classifies it:
  - `rise`: an evaluation now would fire;
  - `fall`: the record says `true`, the predicate says false;
  - `nullFalse`: the record is `null`, the predicate is false.
  Each finding records the enabled-unit count, the queued signals, and `doomed` (a queued `fire` withdraws the item or its region contains the item's scope).
- **Changed-at-concurrency tally** (`evalTap`, injected before the edge `rekindItem` in `evaluateItem`). It flags an evaluation that flips `lastValue === true` on an item that was open at the latest pick with more than one enabled unit. It over-approximates "a co-offerer changes the value", because it does not check that the other unit offers the item.

### Controls (C9: a control that fails on a stale monitor)

| Control | Expected | Result |
|---|---|---|
| Reviewer overlap pair, untouched | no harmful finding | none in 2,000 orders (truncated), admitted |
| Same pair, BC's record injected stale at the two-idle pick | `rise` at a choice; oracle disagreement | 1,670 injections; `rise` at 3 options (`token`, `idle`, `idle`); oracle tier `journal`, witness `[0,0,0,0,0,0,0,0,0]` vs `[0,0,0,0,1,1,0]` |
| F8 armed `z` | `nullFalse`, doomed | `nullFalse` on NS, doomed, queued `[fire]`, 1 option |
| F8 armed `always` | `rise`, doomed | `rise` on NS, doomed, 1 option |
| Changed tally on `espNoHold` (Pack writes `x`, root ESP Z on `x`) | flagged | `ZS false→true` at 2 options |
| Changed tally on the BC pair | not flagged | none |

### Models tried

Bounds: `checkModel` adaptive commands for shapes and routes; `everyOrder` with the scenario's own stimuli (cap 5,040) for the corpus. Only admitted models run.

| Set | Models | Admitted | Monitored (items checked) | Orders | Truncated | Non-`none` tier | Findings |
|---|---|---|---|---|---|---|---|
| Corpus, `orderInvariant` scenarios | 183 | 147 | 11 | 4,555 | 0 | 0 | 0 (91,778 picks, 270,259 checks); changed tally 0 |
| Shapes seed 1 (all four families) | 140 | 74 | 19 | 86,734 | 7 | 0 | 0 |
| Shapes seeds 2–51, plus 52 partly | 7,100 | 4,165 | 1,107 | 5,529,876 | 341 | 4 × `listOrder`, none with a Conditional checked (#216) | 0 (78.9 M picks, 2.30 M checks) |
| Shapes seeds 53–61 (with the changed tally) | 1,260 | 722 | 206 | 891,443 | 58 | 3 × `listOrder`, none with a Conditional checked (#216) | 0 (13.0 M picks, 354,507 checks); changed tally 3 candidates, all tier `none` |
| Routes F8 (7 sites × M/N interrupting × N on {`z`, `always`, `x`} × 8 option vectors) | 672 | 16 | 16 | 2,032 | 0 | 0 | 16, all doomed at 1 option: 8 `rise`, 8 `nullFalse` |
| Routes F8, `esp` and `besideU` rebuilt (the first run's ends had duplicate ids, `il.reference`) | 192 | 0 | — | — | — | — | refused: `concurrentWrite` 30, `concurrentInterference` 30, `orderInvariant` 60, `terminated` 72 |
| Routes LF (Sub-Process with or without a local `x` × interrupting or not × inner {user, writer of `x`, none} × sibling {`y`, `x`, none} × 8 vectors) | 288 | 72 | 72 | 40,796 | 8 | 0 | 0; changed tally 12 (all `lf:*:writer:*`) |
| Routes RV (`sharedstd`, `calledstd` × 8 vectors) | 16 | 8 | 8 | 80,008 | 4 | 0 | 0 |
| Fixtures `pair` / `changed` / `espNoHold` (start without and with `x`) | 3 | 2 (`changed` refused `flow.concurrentWrite`) | 2 | 630, 3,000+ (truncated), 630 | — | 0 | — |

- **Shapes run cut short.** The run over seeds 2–61 hit its own 2,400 s timeout (exit 124) inside seed 52. Seeds 53–61 were run separately with both monitors.
- **Option vectors.** Of the 8-vector grid, the ones that run under `orderInvariant` are `completed × {completesNormally, withoutOutflow} × dropped`. `terminated` is admitted only where no interrupt path exists. `overtakenFiring = refused` is refused (`profile.branchSchedule.orderInvariant`).
- **Admitted F8 models.** The 16 are `f8:ii:{z,always}:{nested,hold,beside,root}:{ccd,cwd}`. Every F8 model with a concurrent writer of a name N or B reads is refused.

### Routes not reached by a test, and why (by reading)

- **`dropTransients`.** It is the identity on admitted runs: `admitHead` refuses inputs with transient marks (`Step/Inputs.lean:97`), and population publications refuse them too.
- **Rearm.** A non-interrupting firing keeps the item at `lastValue` true; the only arming site sets `null` and is followed by the begin's evaluation, except the F8 doom.
- **Restore** (compensation `restoredIn?`) affects naming only.
- **Unlogged writers.** MI counters are excluded under `orderInvariant`. MI instance frames hold no Conditional items. `installLocals` is a logged, offered Data write.
- **Filters.** `variableName` and `variableEvents` are refused under `.edge` (`event.condition.filter`), so every write in scope is offered to every Conditional item.

### What the evidence supports

**Inductive form (Acc†).** At every settle pick under `.edge` and `orderInvariant`, every open Conditional item is `Unchanged` (its record equals the value its predicate reads now), or lies in the withdrawal region of a queued `fire` signal. In every observed case, a doomed item stood at a pick with one enabled unit.

**Choice-point form W.** At a pick with two or more enabled units, every item two of them can both offer is `Unchanged`. W follows from Acc† and from Step's "signals first" (a doomed item is withdrawn before any unit that could offer it runs).

The strong form ("every item `Unchanged` at every pick") is false: there are 8 admitted F8 `rise` findings.

## Part 2

Lean:
- elaborated as one joined module (`spikes/k5b-f1/join.sh`, then `./scripts/lake.sh env lean`);
- final round 27.7 s wall; 14 rounds in total;
- no `sorry`.

General theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. Witness theorems add only `native_decide` auxiliary axioms (5–11 each).

### The gate

`Offer.lean` is Q3's offer footprint with one change. `EvalWrites` charges `.item key` and its scans only when `¬ Unchanged ctx item trigger s`, where:

```lean
def Unchanged (ctx : Ctx) (item : OpenItem) (trigger : ConditionTrigger) (s : State) : Prop :=
  ∀ stored, s.openItems[item.id]? = some stored → ∃ detail v, item.kind.view.conditional = some detail ∧
    predicateHolds ctx s (homeScope s item) trigger.condition = .ok v ∧ stored.kind = recorded detail v
```

`evaluateItem_local` stays proved for the gated footprint from any state. The new `by_cases unchanged` branch uses `rekind_fixed`: rekinding to the stored kind is the identity on `openItems`.

### (i) The conditional square

- **`single_writes`.** A single-candidate offer whose evaluation is `Unchanged` writes only `.running`.
- **`offers_apart` (general).** For two single-candidate offers whose candidates are `Unchanged` at their pre-offer states, the two offer footprints are apart on every cell except `.running`, in both directions. Premise: W.
- **`apart`, on the reviewer's pair** (Pack writes `y`, Track writes `z`, BC reads `x`). The review's `overlap` reversed. It is `offers_apart` applied to `singleX`/`singleY` and `accurateX`/`accurateY`.
- **Measured.** About 19 min wall for the gate, the pair and their controls (01:20–01:27 writing, 01:33–01:37 elaboration fixes), plus 2 min for the general `offers_apart`.
- **Does W suffice for the BC square?** Yes, for its offer footprints. Two premises carry it: W at both pre-offer states, and admission's `flow.concurrentWrite`, which refuses Pack writing `x` (`changedRefused`).
- **What is not proved.** I did not lift this to the registered unit-level square (`EqualRuns.concurrent_runs_commute`). That still needs `Told` for these footprints: `Read` has no constructor for an evaluation's `.item key` read, and `Wrote` has none for a non-taking evaluation's write.

### (ii) The invariant, established on the witness

| Theorem | What it establishes | How |
|---|---|---|
| `evaluateItem_records` (general, Subscriptions) | After an edge evaluation, the item is `Unchanged` at the state it leaves | Its only foreign premise is `Declared` (Data's existing evaluator frame law); 8 min |
| `declaredOf`, `ctxOf_declared`, `go_fields`, `reached_declared` | `Declared` for every reached registered context, discharged from `Laws.Data.evaluate_reads` and `construct_reads` | 4 min |
| `accurateR` | W at the reached choice point (two idle checks enabled): BC records what `x` reads | C9 application, `native_decide` on the registered run |
| `recordedAfterPackEval` | Pack's offer evaluates BC, and BC is recorded at the state that evaluation leaves | `evaluateItem_records` applied with `Declared` discharged |
| `preservedByPack` | BC is still `Unchanged` after Pack's whole registered unit (`runEnabled`), whose write `y` is offered to BC; Track's offer from there is `Unchanged` | `native_decide` |
| `espStale`, `espRecorded`, `espFires`, `espPreservedByPack` | Through a unit that changes the value: Pack's offer of `x` finds Z stale against the new value, fires, and records it; Z is `Unchanged` after Pack's whole unit | `evaluateItem_records` plus `native_decide`; 2 min |
| `trackIdentityBoth` | The commutation core: Track's offer writes only `.running` both before and after Pack's unit | `single_writes` twice; 1 min |

### Controls (each fails as required)

| Control | Theorem | What fails |
|---|---|---|
| Value genuinely changed, BC pair (Pack writes `x`) | `changedRefused`, `changesX`, `changedOverlap` | Admission refuses it. The gate does not hide it: Pack's offer writes BC, which Track's reads, so the separation premise is false |
| Value genuinely changed, admitted (`espNoHold`) | `espAdmitted`, `espGate`, `espOverlap` | W holds; the frame square still fails (Pack writes Z's entry, Track reads it) |
| Invariant fails (BC injected stale, `x` set): two possible firing issuers | `reachedAccurate`, `staleBoth`, `firesBoth`, `staleOverlap` | Both offers fire BC, both write BC, and the square does not go through. In TypeScript the same injection gives oracle tier `journal` |
| Mutant gate ("recorded at all") that suppresses an actual firing | `mutantGate`, `mutantFires`, `mutantUnsound` | The mutant footprint's `LocalAt` is false at the stale state |

### Repair: a commutation law, not a stronger admission conflict

**Recommendation: a Subscriptions-owned commutation law.**
- *Statement:* a co-offerer whose evaluation is `Unchanged` at its pre-offer states in both orders is the identity on items, so the pair commutes whatever the other offer does to the item.
- *Measured instance:* on `espNoHold` it is `trackIdentityBoth`.
- *Premises and owners:*
  - W at both states: Acc†, see the census;
  - the other unit writes nothing that the evaluation reads after its offer: Step's `conclude`;
  - the non-changing unit does not write the read name: admission `flow.concurrentWrite`, which already holds.

**Alternative: a stronger admission conflict.** It would refuse a branch writing a name read by a Conditional item that a concurrent branch's write is offered to.
- Measured losses:
  - the 4 admitted `lf:-n:writer:y:*` vectors;
  - `espNoHold`;
  - none in the corpus (changed tally 0);
  - 3 candidate models in seeds 53–61 (`shapes:57`, `shapes:60`, `shapes:61`, each a `true→false` fall, all tier `none`; candidates only, since the tally does not check that the other unit offers the item); the changed tally did not run on seeds 1–52.
- Plausible models lost:
  - a Sub-Process with a Conditional boundary on a variable its own content sets, beside any concurrent branch that writes anything in scope;
  - a non-interrupting Conditional Event Sub-Process on a variable one branch sets while another branch writes anything.
- Both are ordinary patterns, and their orders agree.

**What would tip the choice to admission:** the commutation law's integration into the unit square costing more than 1 agent-day measured.

### Producer census for Acc† (the general proof of (ii)), with the cost row

| Fact | Owner | Status | Estimate |
|---|---|---|---|
| One evaluation records its item (`evaluateItem_records`) | Subscriptions | **proved** | 8 min measured |
| Offer coverage: every offered write reaches every item whose predicate resolves to the written binding (filters refused under `.edge`) | Subscriptions (+ Admission/Subscriptions' existing refusal) | open | 2–4 h, unmeasured |
| `conclude` offers every write of the unit after its body; no variable write after the last offer | Step (Q3's D8 stage restatement) | open | 1–3 h beyond Q3's D8 row, unmeasured |
| Every registered variable write is logged (the funnel, guard 17); unlogged writers touch only fresh frames (`enterScope`, `bindLocals`, `enterCalled`) or the refused incident path | Data + State | open; census form 4 unless Data gates it (as Q3) | 2–5 h, unmeasured |
| Arming evaluates in the same unit (`evaluateBegun`, `evaluateRoot`), except F8's early return, which leaves a queued interrupting fire | Subscriptions | open | 1–2 h, unmeasured |
| A doomed item is withdrawn before any unit that can offer it runs (signals first; the fire's withdrawal region contains it) | Step + Subscriptions | open, new | 2–4 h, unmeasured |
| Removal R1–R4 and rename at commit keep the records true | State/Scopes | open | 1–3 h, unmeasured |
| `dropTransients` is the identity on admitted inputs; the predicate ignores the clock | Step/Inputs; Data | open (Q3's 0.5 h row covers the clock) | 0.5 h |
| **Acc† in total** | — | only the first fact measured | **≈ 10–22 h**, inside Q3's 8–24 h for `EdgeRecorded` |

Restricting the invariant to co-offered items (W) does not shrink the inductive proof. It is needed because the strong form is false (the F8 `rise` findings), and its cost is the "doomed" row.

### Hub judgment

- **Census tool.** `node scripts/hub-census.ts --base 996d0b01…` reports 0 on every count: the spike adds nothing under `Kernel/`.
- **By hand:**
  - Each fact above has one owner, supplied once.
  - The doomed row adds one Step fact that Q3 did not have.
  - The funnel row is census form 4 (keyed on producers of variable writes) unless Data gates unoffered writes under the profile, as Q3 already required.
  - The commutation law is Subscriptions-owned; its premises are the rows above plus admission's existing `concurrentWrite`.
- **Verdict: not a hub, with the Data gate; a hub without it.** This is unchanged from Q3, plus one new Step obligation (doomed items).

### Q3 re-estimate

| Item | Effect |
|---|---|
| Q3 without `EdgeRecorded` | 12–27 h, unchanged |
| `EdgeRecorded` → Acc† | 10–22 h; the statement must change (the strong form is false); only the closing law is measured |
| `Told`: `Read` for `.item key`, `Wrote` for a non-taking evaluation's write, and new `told_apart` cases | 1–3 h, unmeasured |
| Commutation law and its unit-square integration, for admitted changing co-offerers that the frame route cannot cover | 4–9 h, unmeasured |
| **Q3 with option A, revised** | **≈ 27–61 h** (was 20–51 h); costly item, owner disclosure |

Budget decision left open, as asked.

## Times

| Phase | Start | Notes |
|---|---|---|
| Orientation | 01:08 | |
| Monitor and controls | 01:11–01:12:39 | |
| Corpus | 01:12, 18 s | |
| Shapes seed 1 | 01:13, 33 s | |
| Shapes seeds 2–52 | 01:14–01:54 | 2,400 s timeout |
| Routes | 01:56:50, about 2 min | |
| Routes2 | 01:59 | |
| Corpus with changed tally | 02:02, 21 s | |
| Seeds 53–61 | 02:02 | 451 s |
| Part 2 Lean | 01:20–02:01 | about 41 min measured, far under the 2.5 h cap |

**Process note.** 14 short Lean elaborations (10–28 s each) ran while the node shapes sweep was running, which bends "one heavy job at a time".

## Files

- Spike: `spikes/k5b-f1/` (Offer.lean, Square.lean, join.sh, fixtures/{pair,changed,espNoHold}.json, probes/*.mjs).
- Evidence: `review-c/f1/` (corpus.jsonl, corpus2.jsonl, shapes-1.jsonl, shapes-2-61.jsonl, shapes-53-61.jsonl, routes.jsonl, routes2.jsonl, elab1–14.log, timing.log).

Spike commit: `a3a0c64d205569f65e675ee474836a764e4ec4b3` on `spike/k5b-f1`, pushed to the scratch `archive.git` (ref verified equal); not pushed to origin.
