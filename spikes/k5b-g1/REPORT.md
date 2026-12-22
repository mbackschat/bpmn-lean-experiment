# K5b G1: the B8 state square applied at the reached pair

Commit `fd5e1cfbf5886224586115ff19b7f78b1a24897e` on `spike/k5b-g1` (from `spike/k5b-f2` `a88d8c9dd715d038ee3d43c82f19b8eb3d33f348`), pushed to the scratch archive `archive.git` and the ref verified there; not pushed to origin. One file: `spikes/k5b-g1/G1.lean` (3,529 lines, 3,163 nonblank), which is `spikes/k5b-statesquare/SharedSquare.lean` verbatim (verified by diff) with a widened import block and G1's sections appended. The copy exists because spike files are no Lake target, so one spike cannot import another under `lake env lean`.

Verdict: **G1 is closed at the strength below.** `handler_ready_commute` is applied at the reached B8 pair, joined to `stateSquare_of_units` and to the real `Step.step` opening, with every premise discharged at that state, no `sorry` (no `sorryAx` in any axiom list) and no conditional theorem counted. The square is **true** at the pair. No stop trigger fired: 38 min measured against the 3 h bound, no census form 4 supplier, no FALSE square.

## The application's statement

`K5bG1.Applied.g1_applied` (G1.lean:3472):

```lean
theorem g1_applied :
    run Registry.hooks ctx (sigAct c1 kx) c1 = some a ∧ run Registry.hooks ctx (sigAct c1 ky) a = some a' ∧
    run Registry.hooks ctx (sigAct c1 ky) c1 = some b ∧ run Registry.hooks ctx (sigAct c1 kx) b = some b' ∧
    a'.state = b'.state ∧ a'.state.journal.Perm b'.state.journal ∧ a'.state.intents.Perm b'.state.intents
```

The two orders:
- `kx` is `(R 0).signalUnit 0`, the handler `begin` of HX1.
- `ky` is `R 1`, the `compensationReady` of the root context.
- X then Y is `a`, `a'`; Y then X is `b`, `b'`.

Each order runs through the closure graph's `run`, which is `Step.runEnabled Registry.hooks (body ctx c)` on the queued signal. `a`, `a'`, `b` and `b'` are the actual results (`Option.get` of native-checked `isSome`), not hypotheses.

The conclusion is literal `State` equality. Journal and intents therefore agree as lists, so also as multisets (`SameCommit`'s form). There is no renaming and no `Alike`.

How the reached state ties to the real opening:
- `Reach.step_real` (G1.lean:3119) proves three things: the scenario `b8-waitZ-YZW-plain`'s last input is `.command data`; the real `Step.step` fold over the earlier inputs yields `before`; and `Step.step Registry.hooks program (some before) (.command data)` equals `boundIdentities … =<< orderJournal … start (settleFrom Registry.hooks ctx … (.ofRoot .input) start s0)`. It uses `Opening.step_opens` (G1.lean:2596), proved by unfolding `onRunning` with `admitHead` validation and continuation selection. No prefix is copied.
- `c0` is the closure graph's node at `s0`, the state `settleFrom` starts from. `c1` is `c0` after the first ready unit `R 0`, run by the same `run`.
- `c0_holds` and `c1_holds` give `WellFormed ∧ Between` from `Reached.prefix_atRest` / `Reached.opened_holds` over the real prefix fold.

What `g1_applied` does **not** claim:
- It is the state square of the closure graph (`StateSquare`). It is not lifted through `conclude`, `orderJournal` and `boundIdentities` to a committed `Step.step` result, and not to `SchedulesAgree` over every schedule.
- The readings rest on `native_decide`, so on the compiler: 128 native axioms in `g1_applied`.

## Each premise, how it is discharged, and its owner

"General" means a lemma proved for every state (or every program) under its stated hypotheses. "Reading" means a `native_decide` fact at the concrete state or program. The owner is the module whose contract the fact belongs to.

| Premise of `handler_ready_commute` | Discharge | Owner |
|---|---|---|
| `unmarked` | `Laws.AdmissionRegistry.unmarked_of_admit` from an admission reading | AdmissionRegistry (program level) |
| `unoffered` | `unoffered_of`, from `ProgramFacts.conditionless` (general) plus element and boundary readings | Step offer / IL (program level) |
| `silent` | `unlistened_of`, from `executionless` and `takeless` (general) plus readings | Listener hooks (program level) |
| `schedule` (`orderInvariant`) | Reading | Program options |
| `unseededX`, `unseededY` | `UnitKey.root` comparison | Step keys |
| `Absorbs ctx kx` | `unfold offerFiring; rw [schedule, issuing]; rfl`. This is general under `orderInvariant` (it uses only the hypothesis `issuing`). | Step offer |
| `plain`, `continued`, `typed`, `handled`, `activity`, `unstood`, `childless`, `contexts` | Readings of the witness's begin request, handler record and program | Compensation (handler) |
| `xs : XRun … c1.state`, `atU : XRun … uY` | `Reach.xrun_of` (G1.lean:3227), which is general: from `Rested`, the record's absence, `Emptied`, and the idle, least-holder, running-contains and tidy readings, bridged through `begun_stands` and `begun_lone` | Compensation begin / leave |
| — `XHolds.emptied` at `wOf c1.state` and at `wOf uY` | `Empty.cleared_of` (G1.lean:3007, general: `clearInside le X w = w` from 17 Bool readings) and `Empty.unretained_of` (G1.lean:3063, general), plus readings for `uncalled` and `ownerless` | State.Removal (`clearInside`) and the Compensation retained index |
| `Rested` at `c1`, `tX`, `uY` and at both orders' ends (`rest_c1`, `rest_t`, `atU.rest`, `endsY`, `endsX`) | `Rest.unit_rested` (general). It needs `WellFormed ∧ Between` carried by `fireStep_carries`, `Unmarked`, `Unoffered` and the queued entry. | Step micro-step / Proofs.Concurrency.Equal |
| — `Rested.running` | `Rest.conclude_running` (G1.lean:2819, general): under `Unoffered`, `conclude`'s output has `runningOf = (.ofRoot .seed, 0, [], [], [], [], {})`. Also `Rest.microStep_running` under `Unmarked`. | Step.conclude |
| — `Compact` | `Kernel.Proofs.Concurrency.Equal.WellFormed.compact` | Proofs.Concurrency |
| `freshX`, `standsX`, `freshY`, `standsY`, `found` | Readings | State |
| `qX`, `qY` | Readings (`RunSquare.Quiet`, `ReadyQ` fields) | Compensation run |
| `qX'`, `qY'` (the remaining frames: each quiet condition survives the other's transformer) | `xq_ready apartXY freshRun qY.pending keyed qX` and `readyq_x qY` (general, from SharedSquare), with `apartXY`, `freshRun` and `keyed` as readings | Compensation run |
| `ranX`, `ranY` | `Witness.after_ok` from native `isOk` readings | Step.runEnabled |
| `apart`, `apart'` (footprints) | `K5bStateSquare.Pair.footprints_apart` (general), applied with the six premises below | Proofs.Concurrency.Equal |
| — `Unrelated kx ky` | `Reach.unrelated`, by `UnitKey.root` comparison | Step keys |
| — `notY` | `child_inj`, `Issue.fresh.inj`, and `request.scope = root.child HX1 (fresh (R 0) 0)` | State keys |
| — `contexts` (`enteredX`), `free` (`freeY`) | Readings after unfolding `entered` / `ownerIn` | State |
| — chain freshness `chainX` (G1.lean:3340) and `chainY` (G1.lean:3356) | General lemmas `seg_ext`, `above_root`, `above_child`, `root_not_child`, `placed_of`, `owns_scope`, `leave_scope`, `leave_calls` and `enter_scope`. The only readings are that every ancestor on the chain (root, X) is ownerless at the three states. | Proofs.Concurrency.Equal (`Placed`, `Owns`) |
| `stateSquare_of_units`' `invariant`, `sx`, `sy` | `schedule`, plus `sigAct` unfolded at the queued entries | Closure graph |

No premise needs another feature's producer fact at this state (census form 4: none). Every reading is about the reached state or the admitted program. Every general lemma lies inside one of three contracts: Step, State.Removal, or Compensation.

## Controls and how each fails

All are proved in `K5bG1.Applied` (G1.lean:3490–3515).

| Control | Kind | Statement | Why it fails |
|---|---|---|---|
| `reversed_differs` | Reversed order | `a.state ≠ b.state` | After one step, the two orders differ (scope map 1 vs 3 entries). The square's equality is therefore not two runs that did nothing apart; it closes only after both units. |
| `wrong_state` | Wrong pair (one micro-step early) | `∀ e, sigAct c0 kx ≠ .unit e` | At `c0` X is not queued, so `sx` fails and no square forms. |
| `swapped_roles` | Wrong pair (roles swapped) | `∀ r, c1.state.queuedSignals[ky]? ≠ some (.begin r)` | Y's signal is no `begin`, so the X role's premises cannot be met with the pair swapped. |
| `emptied_root_fails` | Mutated premise (context) | `¬ Emptied C.positionLe State.root (wOf c1.state)` | Clearing the root changes the scope map's size, so `XHolds.emptied` is false for the wrong context. |
| `chain_base_fails` | Mutated premise (chain base) | `¬ ∀ c, Placed (wOf c1.state) request.scope c → ¬ Owns kx c ∧ ¬ LeaveCells request.scope (wOf c1.state) c` | With X itself as the base, X's own `.scope` cell is placed and left. The chain premise is not vacuous. |

A finite search found no wrong pair whose two orders both run yet end apart. At `c0` and at `c1` there are two queued keys each; both orders of the one pair run; the final fingerprints agree. So the controls are premise and order controls, not a counter-square.

## `#print axioms`

| Theorem | Axioms |
|---|---|
| `g1_applied` | `propext`, `Classical.choice`, `Quot.sound` + 128 `native_decide` axioms (Reach 73, Apply0 24, Apply 12, Witness 9, Opening 6, Applied 4); list in `<session scratch>/a2/review-c/g1/axioms-g1_applied.txt` |
| `g1_square` | The same standard three + 124 `native_decide` axioms |
| `Empty.cleared_of`, `Rest.conclude_running` | Only `propext`, `Classical.choice`, `Quot.sound` (general, no reading) |
| `Reach.step_real` | Standard three + 7 `native_decide` (parsing, `before`, `data`, `start`, `s0`, admitted, running) |
| Controls | Standard three + 6–9 `native_decide` each |

No `sorryAx` anywhere. Full log: `<session scratch>/a2/review-c/g1/g1-33.log`.

## Times (measured, wall clock; timelog `<session scratch>/a2/review-c/g1/timelog.txt`)

Start 02:59:43; committed 03:37. **Total 38 min (0.63 h).** A whole-file elaboration takes 23–29 s.

| Phase | Ends | Minutes |
|---|---|---|
| Harness (copy, import block, base elaborates) | 03:02:56 | 3.2 |
| Skeleton: `step_opens`, witness, readings | 03:12:59 | 10.1 |
| Readings and program premises | 03:14:58 | 2.0 |
| Rest lemmas (`conclude_running`, `unit_holds`, `unit_rested`) | 03:17:47 | 2.8 |
| Real opening, `c0`/`c1` at rest | 03:19:46 | 2.0 |
| Four states at rest, runs, queue entries | 03:21:07 | 1.4 |
| `XRun` from readings (emptied open) | 03:22:58 | 1.9 |
| `clearInside` identity (`cleared_of`, general) | 03:27:42 | 4.7 |
| Emptied at both states | 03:28:30 | 0.8 |
| Chain freshness and `footprints_apart`; `g1_square` sorry-free | 03:31:53 | 3.4 |
| `g1_applied`, 5 controls, axioms | 03:35:16 | 3.4 |
| Cleanup, header, commit, archive push | ≈03:37 | ≈2 |

## Re-estimates

### Measured and unmeasured

**Measured:**
- The whole concrete application (0.63 h).
- Four general lemmas:
  - `conclude_running` and `unit_rested`: about 2.8 min together;
  - `cleared_of`: 4.7 min;
  - the chain-structure lemmas: about 3.4 min with their use.
- The concrete discharge rate: about 35 premises plus sub-premises in about 15 min, roughly 0.5–1 min each by reading.

**Unmeasured:**
- Turning each state reading into a general lemma over every reachable admitted state (the readings behind `Emptied`, the chain's ownerless ancestors, `XRun`'s idle, least-holder and tidy facts, and `qX`/`qY`).
- The origin/freshness invariant those general lemmas rest on (U1, already open in PLAN's K5b row).
- Non-plain handlers.

**G1:** the prior was 1.5–5 h (unmeasured). **Measured: 0.63 h, done.** That is 0.13–0.42 of the prior.

**Q8, plain-handler general premises.** The prior was 1–3.5 h (unmeasured). Item by item:

| Item | State now | Estimate |
|---|---|---|
| `Rested.running`'s `conclude` output lemma | General, done (`conclude_running`) | 0 |
| State frames at the five states | General, done (`unit_rested` carries `WellFormed ∧ Between` from `Reached`'s `c1_holds`); only the queued-entry facts are left | ≤ 0.1 h |
| `Absorbs` | Already general under `orderInvariant` | 0 |
| `XHolds.emptied` | `cleared_of` and `unretained_of` are general. The 17 + 3 readings are each a fact that nothing stands at or below a freshly begun X except X itself. | 20 lemmas × 1–3 min (the K5B-STATESQUARE rate, which held here: 2.8–4.7 min for heavier general lemmas) = 0.35–1.0 h, plus the freshness base (below) |
| Chain freshness | The concrete proof used depth 1 and ownerless ancestors. The general proof needs induction over ancestors, including `Placed.owner`/`home` cells of owned ancestors, and `¬ Owns ky` of their records, which is again freshness. | 6–10 lemmas × 3–5 min = 0.3–0.8 h |
| `qX`/`qY`, `XRun`'s idle, least-holder and tidy facts | General forms of the readings | 8–12 lemmas × 1–3 min = 0.15–0.6 h |

**Q8 plain, re-estimated: 0.8–2.5 h raw**, down from 1–3.5 h. It is **conditional on the U1 freshness invariant**, whose cost is unmeasured and already listed as open K5b work. If U1 does not cover "no cell keyed below a unit's fresh issue", that invariant is an extra cost of over one agent-day, crossing features, and would need disclosure. Non-plain handlers stay at 2–8 h, unmeasured.

The scaling: concrete premise discharge ran at about 0.5–1 min per premise, and general lemmas at 1–5 min each (median about 3). Q8's general work is about 35–45 lemmas at that rate, plus the freshness base.

## Hub judgment

**No hub.** G1 extends no state, IL, wire or law type, adds no hook, and does not change what state may hold at a commit. Every addition is a spike-local theorem.

Three general lemmas would belong to existing module contracts if promoted:
- `cleared_of` to `Laws.State.Removal`;
- `unretained_of` to the Compensation retained-index laws;
- `conclude_running` to `Laws.Step`.

Each is an addition, not a type extension.

## Noted smells

- `G1.lean` is over the 1,200-nonblank-line ceiling because it is a verbatim copy of SharedSquare (itself over the ceiling). It is spike-only and never lands on a mainline.
- The copied SharedSquare region carries 98 pre-existing unused-simp-argument warnings. They were left untouched to keep the copy verbatim. G1's own sections have none.
- `DeriveProbe.lean` was deleted and never committed. The `#eval` probe section was removed before the commit.
