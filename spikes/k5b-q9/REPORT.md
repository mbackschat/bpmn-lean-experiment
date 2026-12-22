# K5b Q9 calibration: Propagation's cancel-catch `clearInside` against a queued `write`

Spike branch `spike/k5b-q9` at `985abdb088e1a93e57b4dd4b46a61218d82759e6`, forked from `spike/k5b-q4` (`8913f5a0ef82abc29bf13f3edfa488901cce2817`). It is pushed to `archive.git`, and the archive ref reads the same SHA. Files: `spikes/k5b-q9/Q9Square.lean`, `spikes/k5b-q9/fixtures/q9w.{program,scenario}.json` (admitted witness) and `spikes/k5b-q9/fixtures/q9c.{program,scenario}.json` (the refused model used for the control). Scratch (generator, explorers, mutants, logs, counts, census) is in `review-c/q9/`.

## 1. Verdict

- **The square's gate half is green and general.** A write's gate reads only whether its target stands (`write_gate`). `clearInside ρ` keeps standing exactly what stood outside `ρ`'s strict interior (`stands_clearInside`). So where the remover's run clears as `clearInside` does (`Clears`) and the write's target lies outside the interior (`Outside`, the exclusion), the write's gate after the remover equals its gate before (`write_gate_kept`). The co-offered route from `Bridge.Apart'` to `Outside` is a 6-line lemma (`outside_of_apart'`). Measured: about 5.5 min of square work, against the 2 h stop line.
- **On admitted programs the measured pair has no cross-batch instance.** At the Cancel catch's run, the remover is the only enabled unit (`forced`) and the only queued signal (`alone`), on the reachable state of the admitted witness. Two mechanisms produce this:
  - Admission refuses a Cancel End beside concurrent work in its Transaction (`flow.concurrentInterference`; the model `q9c` is refused, `refused`).
  - The Cancel raise is always the tail of a token unit's batch `[complete CE, raise cancel]` (`Feature.Propagation.arriveThrow`). A token runs only with an empty signal queue, so when the raise is enabled its batch is draining and the only other pending batch is the one `complete CE`'s unit queued.
- **Stop trigger 2 fired: the exclusion's general supplier needs other features' producer facts.** For this remover, `Outside` does not come from `Apart'` (no admitted co-offer exists) but from batch provenance. Proving it generally needs: "an End Event's completion, with no flows and no outputs, queues no group root and no write". That is a premise on the producing hook fields of Subscriptions, Flow, Listeners, Compensation and Data (census form 4). See section 7 for the census and a recommendation. The design was stopped there. Nothing past the square core and its witness application was built.
- **The exclusion is not false on any admitted witness found.** On `q9w` the interior is already empty when the remover runs, and no write is pending. The failure mode exists only on an injected state of a refused model (section 5).

## 2. Witness and admission verdict

- **`q9w` (admitted).** Start `S` → Transaction `TX` (method `compensate`, Cancel boundary `BX` → `EX`) → `E`. Inside `TX`: `TS` → Sub-Process `SP` (`SPS` → User Task `U` → `SPE`) → Cancel End `CE`. Profile `bpmn-2.0.2`, `orderInvariant`. Stimuli: start, then `completeUserTask U`.
  - Lean: `AdmissionRegistry.admit ctx.program = none` (`admitted`, `native_decide`), `branchSchedule = orderInvariant` (`scheduled`).
  - TS: `admitAll` reports no refusal.
- **The closure of `completeUserTask U`, as traced** (`review-c/q9/logs/x1.log`):
  1. token `input/t0` into `SPE`;
  2. `SP`'s idle check;
  3. token `kT = idle/t0` into `CE`, which queues `[idle/s0.t0: complete, idle/s1.t0: raise(cancel)]`;
  4. `complete CE` (`kc`), which leaves state `a`;
  5. the remover `kx = idle/s1.t0`, which runs `a → b` with `ρ = TX`'s scope occurrence; `b` queues `compensate ρ`.
- **What the remover meets at `a`:** the queued signals are exactly `[kx]`, the scopes are `[root, TX]` (`SP` completed before `CE`'s token), and the offered units (`enabledUnits ++ rootFirst`, draining `kT`'s batch) are exactly one.
- **`q9c` (refused, control only).** As `q9w`, but `TS` forks at Parallel `F` into `SP` and `CE`, after a User Task `A`. `admit = some "flow.concurrentInterference"` (`refused`). Driven `SP`'s branch first (`drive`, the relation's `fire` at each step), it reaches `a'`: `SP` stands with `U` waiting, the Cancel raise `kx'` is enabled, and it is again forced (offered set of length 1, `review-c/q9/logs/i1.log`).

## 3. Statements proved (`Q9Square.lean`, namespace `K5bQ9`)

| Theorem | Statement | Role |
|---|---|---|
| `write_gate` | for every state, `stale s (write τ …) = false` and `gone s (write τ …) = if s.stands τ then none else some "queued-work-scope-gone"` | gate algebra, general |
| `stands_clearInside` | `(s.clearInside le ρ keep).stands τ = (s.stands τ && !State.below ρ.segments τ.segments)` | the remover's State footprint, general |
| `clears_clearInside` | `Clears s (s.clearInside le ρ keep) ρ τ` | the same, as the square's premise |
| **`write_gate_kept`** | `Clears a b ρ τ → Outside ρ τ →` `stale` and `gone` of the write are equal at `b` and `a` | **the square's gate half**, general |
| `outside_of_apart'` | `Apart' ex ey → ex.removes (interior of ρ) → ey.places ⟨τ, e⟩ → Outside ρ τ` | the co-offered route to the exclusion; **unexercised** (no admitted co-offer) |
| `reach_b` | `∃ d log', Reaches Registry.hooks ctx none log start d log' b`, through five real `fire` steps | reachability of `a` and `b` |
| `forced` | `(enabledUnits a dA (idleChecks a) ++ rootFirst a).length = 1` | no schedule orders anything before the remover |
| `alone` | `a.queuedSignals.toList.map (·.1) = [kx]` | no other batch is pending at the remover's run |
| `caught` | `b` queues `compensate ρ` | the run is the Cancel catch |
| `clears_root`, `clears_ρ`, `clears_sp` | `Clears a b ρ τ` for the root, `ρ`, and `SP`'s key | the whole hook run's footprint at three targets (concrete) |
| `outside_root`, `outside_ρ`, `inside_sp`, `sp_gone` | the exclusion holds for the root and `ρ`; `SP`'s key is inside and no longer stands at `a` | premises |
| **`gate_root`, `gate_ρ`** | `write_gate_kept` applied at the reachable pair `a → b`, for every write list and writer | the concrete application on the admitted witness |

What is instantiated, at its real strength:
- The implication `write_gate_kept` is applied on reachable admitted states with both premises discharged (`Clears` by evaluation of the real hook run, `Outside` by evaluation).
- There is no queued write at `a` (`alone`). So the application is to the gate of a write that *would* target the root or `ρ`, not to a queued signal. The premise "queued in another batch" is not part of the implication, and the witness shows that premise has no admitted instance for this remover.
- `Clears` for the whole raise-unit run (`Hooks.raise`, `searchScopes`, `leaveOccurrence`, `conclude`) is established only at three targets of the witness, by evaluation. The general per-remover lemma (every `τ`, every state) was **not** built.

## 4. Premises and their owners

| Premise | Supplied by | Owner |
|---|---|---|
| `Clears` (the remover's run clears exactly `ρ`'s strict interior) | general for `State.clearInside` (`stands_clearInside`); for the whole hook run only by evaluation on the witness | State (proved); Propagation plus the frames of the hooks the raise unit runs (`callOutputs`, `Subscriptions.offerWrites`, `Listeners.cancelledEnds`), which are Q3's frame fills (unmeasured here) |
| `Outside`, co-offered route | `Bridge.Apart'` through the ghost (`apart'_enabled`) plus a write effect whose `places` hold its target | admission (`Apart`), the K5b lane (ghost, `ExposedPairs`); the write's placement is a per-producer fact (13 sites, section 6) |
| `Outside`, this remover's route (forcedness) | (i) the raise is the tail of `[complete CE, raise]`; (ii) a token unit runs only with an empty signal queue; (iii) `complete CE`'s unit queues no group root (else `rootFirst` lets it preempt, after which the raise is co-offered with that unit's other heads) and no write into `ρ`'s interior | (i) Propagation (`arriveThrow`, its own producer); (ii) Step (`enabledUnits`); (iii) **the End Event completion pipeline's hooks: Subscriptions (`leave`, `offerWrites`), Flow (`select`, `outflow`), Listeners (`listen`, `cancelledEnds`), Compensation (`completed`), Data (`writeOutputs`), Step (`continueAfter`, `processEnd`)** |
| `admitted`, `scheduled`, `refused` | `native_decide` | admission |
| reachability, `forced`, `alone`, `caught` | `native_decide` runs of `Proofs.Concurrency.fire` | Step, closure relation |

Premise (iii) is a fact about other features' producers: census form 4. Section 7 covers it.

Not used, per the brief: `EdgeRecorded`, `mayMakeTrue`, `Compact`. `WellFormed` is not needed: `stands_clearInside` reads `clearInside_eq` directly.

## 5. Negative controls

Proved refutations in the file (control model `q9c`, injected state `aI` = `a'` plus `write σSP' []` queued under `input/s7`, a key of another batch, `injected_other_batch`):
- `sp_stands'`, `inside'`, `clears'`: `SP` stands at `aI`, lies inside `ρ'`, and the real remover run `aI → bI` clears it.
- `gate_before`: `gone aI W = none`. `gate_after`: `gone bI W = some "queued-work-scope-gone"`.
- **`square_needs_outside`**: `¬ ∀ a b ρ τ, Clears a b ρ τ → gone b W = gone a W`. The square without the exclusion premise is false at that pair.
- `write_after_fails`: the injected write, fired after the remover, fails as `queued-work-scope-gone`.
- `both_offered`: with no batch draining, the remover and the write are offered together, and the write runs first successfully. This is the split the exclusion rules out.

Injected mutants (`review-c/q9/neg/`, full copies with one change). Each must fail, and each fails (exit 1):

| Mutant | Change | Error |
|---|---|---|
| N1 | `write_gate_kept`'s `Outside` premise replaced by `True`, proof kept without it | unsolved goal `(a.stands τ && !below …) = a.stands τ`; `gate_root`/`gate_ρ` then mismatch |
| N2 | claim `Outside ρ' σSP'` on the control | `native_decide` evaluated the proposition false |
| N3 | claim `alone` at the injected state `aI` | `native_decide` false |
| N4 | claim `forced` at `aI` with no batch draining | `native_decide` false |

## 6. `#print axioms` (`review-c/q9/logs/e6.log`)

- `write_gate_kept`, `stands_clearInside`: `[propext, Classical.choice, Quot.sound]`.
- `outside_of_apart'`: `[propext, Quot.sound]`.
- `reach_b`, `forced`, `alone`, `gate_ρ`, `refused`, `square_needs_outside`, `write_after_fails`, `both_offered`: the same three axioms plus per-use `K5bQ9.*._native.native_decide.ax_*` axioms only.
- There is no `sorryAx` in any log.

## 7. Hub judgment

- **Census tool:** `node scripts/hub-census.ts --base 8913f5a0e…` reports every count 0 (`review-c/q9/census-delta.txt`). The spike adds files under `spikes/` only.
- **The square core: no hub.** `write_gate`, `stands_clearInside` and `write_gate_kept` are Step and State facts. `outside_of_apart'` reads only `Bridge`.
- **The exclusion's supply for this remover: a hub as stated (H8, form 4).** The remover is never co-offered with a write on an admitted program, so `Apart'` never supplies its `Outside`. What does supply it is forcedness, and forcedness holds only if the predecessor in its batch, `complete CE`, queues no group root. A group root is keyed at depth 0 and preempts through `rootFirst`, and then the raise is co-offered with the rest of that unit's batch.

  Census of who would supply "an End Event's completion with `.flows []` and `.values []` queues no group root and no write into the Transaction's interior":

  | Hook field | Feature | Reading of the body (not proved) |
  |---|---|---|
  | `leave` | Subscriptions | disarms the occurrence's items, no signal seen |
  | `select` | Flow | no signal |
  | `listen` (end) | Listeners | execution listeners are not admitted (stage G); no signal seen |
  | `writeOutputs` | Data | writes in place, never a `Signal.write` |
  | `completed` | Compensation | retains records only (`Compensation.lean:108-133`), no signal |
  | `outflow` | Flow | tokens only, none for `.flows []` |
  | `written` (`offerWrites`, in `conclude`) | Subscriptions | offers the micro-step's writes, none for an End Event; may queue `fire` |
  | `cancelled` (`cancelledEnds`, in `conclude`) | Listeners | nothing cancelled by an End Event's completion |
  | `continueAfter`, `processEnd` | Step | `.flow` continuation calls `outflow` only |

  That is 9 hook fields in 5 features plus Step. Group roots come only from MI's body finish (a `complete` whose `acts = [body]`, `Step.finishOf?`) and from Compensation's `compensationReady` (`Step.readyKey?`, one producer site, `Compensation.lean:229`). Neither is reached from these hooks by reading, and the witness confirms `C1 = ∅`.
- **Recommendation: do not state (iii) as a premise of Q9's exclusion. Route the group-root-preemption case into the open group-root work (G1 and Q6, `Fit.alone`/`Duel'`, README step 8).**
  - *Why.* Without preemption, the Cancel raise is forced in every schedule of the relation and in the default schedule (it is shallower than every descendant of its predecessor). So it contributes no split to P6 and needs no `Outside` at all.
  - *What the preemption case is.* It is B8's topology: any batch whose head's unit queues a group root. That is already an open, priced risk with its own route, not a Q9-specific obligation.
  - *Cost of the alternative.* Stating (iii) per hook would be a new obligation kind on 9 fields in 5 features (form 2/4).
  - *What would tip it.* If G1/Q6 resolve preemption by a weaker `Unordered`, one that admits ordered siblings co-offered after a root, then that route needs `Outside` for ordered pairs. (iii), or a write-placement clause filled at the 13 write producer sites, would then return as a Q9 cost.
  - *What remains open either way.* The register rows (`queued-work-scope-gone` never fires) still need "the completion queues no interior write", since a forced remover ahead of such a write fails in every schedule. That is a consistent invariant failure, not a split, so it is the register's discharge (Q10b), not P6's.

## 8. Measured times (wall clock, this agent; `date` readings, `review-c/q9/timelog.txt`)

| Piece | From | To | Minutes |
|---|---|---|---|
| reading and orientation (CLAUDE.md, K5b README, QUEUE-ORDER, ledger, Q4 report, kernel removal, queue and relation code) | 21:00:48 | 21:07:39 | 6.9 |
| witness generation (one refusal found: concurrent CE refused; made sequential), trace | 21:07:39 | 21:09:36 | 2.0 |
| **one-pair square**: general gate lemmas (first elaboration green), witness application, reachability, `forced`, `alone`, the control on `q9c` with injection, `#print axioms` | 21:09:36 | 21:14:37 | 5.0 |
| injected mutants N1–N4, all failing | 21:14:37 | 21:15:03 | 0.4 |
| producer and remover counts, hub reasoning | 21:15:03 | 21:16:53 | 1.8 |
| census, commit, archive | 21:16:53 | 21:17:49 | 0.9 |

- The one-pair square clock (stop line 2 h) read about **5.5 min** to green with controls.
- Each elaboration of `Q9Square.lean` took 1–3 s: 6 runs of the spike, 4 mutants, 3 scratch explorers.
- Not measured: a general `Clears` for the whole raise-unit run, and any general supply of `Outside`.

## 9. Q9 re-estimate, with the class's scaling

**Counting method** (`review-c/q9/count.sh`, output `review-c/q9/counts.txt`): grep of the executable modules (`Kernel/Feature`, `Kernel/Hooks.lean`, `Kernel/Step*`, `Kernel/State*`) for lines that queue each gated `Signal` constructor (`.signal (.<c>` / `Signal.<c>`, excluding `signalWork`'s match arms), and for remover call sites (definitions and comments excluded). Lines, not fields: the census tool's per-field counts differ (QUEUE-ORDER:48-56).

**Producers whose targets a gate reads:**

| Producer | Gate | Sites (files) |
|---|---|---|
| write | `requires` | 13 (7) |
| compensate | `requires` | 3 (3) |
| compensationReady | `requires` | 1 (1) |
| remove | `requires` | 0 by this grep |
| complete | `acts` | 26 (10) |
| cancel | `acts` | 8 (5) |
| begin | `scopes` / `acts` | 10 (5) |
| occur | `scopes` | 2 (2) |
| raise | origin scope, `raise-from-missing-scope` | 5 (3) |

That is **68 producer sites**. The boundary-job (`boundary-scope-gone`) and frame (`own-frame-gone`, `delivery-frame-gone`) checks add their callers on top.

**Removers that can take a scope occurrence or an occurrence** (12 sites, 11 hook bodies plus the queued `cancel`):
- `clearInside`: cancel catch `Propagation.lean:301` (measured); Terminate `Throws.lean:164`; `failExit` via `Propagation.lean:117`; `endInstance` `Step.lean:138`;
- `interruptInside`: `Scopes.lean:102` and `Subscriptions.lean:422`;
- `leaveScope`: Compensation `:191`, `:229`; MI `:481`, `:543`;
- `Step.complete`'s `removeOccurrence` (`Step.lean:118/121`);
- the queued `Signal.cancel` (`Step.lean:173`).

The `withdraw*` calls (12 more sites) remove items only, which no gate above reads.

**Scaling:**
- **Naive pairs:** 12 removers × 68 producer sites = **816**; for `write` alone, 12 × 13 = 156.
- **Per-hook obligations on the route measured here:**
  - 12 remover footprints (`Clears` over each whole hook run);
  - 68 producer placements (the target among the effect's `places`, which feeds `ExposedPairs`);
  - 9 gate lemmas (one per gated constructor, as `write_gate`);
  - 12 per-remover exclusion analyses: co-offered, forced, or hidden tail.
  - Total: **about 101**.

| Sub-item | Count | Rate | Hours |
|---|---|---|---|
| gate lemmas | 9 | measured: `write_gate` and `write_gate_kept` together took under 2 min with first-run green | 0.2–0.5 |
| remover footprint `Clears` over the whole hook run | 12 | **unmeasured**; only `clearInside`'s State part is measured (seconds). The hook-run part reads the raise unit's own frames plus Q3's hook frames. Analog: `LeaveFacts` 70 min for one removal-law family (INDUCTION2:109); low end assumes `clearInside_eq`-style records carry most | 4–14 |
| producer placement | 68 | **unmeasured** as general proofs; at Q4's 18 s per thin field ×1–5 if it is a field of an existing per-kind effect | 0.3–1.7 |
| per-remover exclusion analysis | 12 | measured on one remover: about 7 min of reading plus the witness to classify it (forced, no co-offer). Others may be co-offered (Terminate, interrupting firing) and need the `Apart'` route on hidden tails (M1) | 1.5–6 |
| hidden-tail and descendant `Unordered` extension (M1), for co-offered removers | 1 | **unmeasured**; not exercised here (this remover has none) | 2–6 |
| intra-unit case (QUEUE-ORDER item 2) | 1 | measured here as zero for this remover (`forced`, `alone`); open for the others | 0–3 |
| **Total** | | | **≈ 8–31 h** |

The prior was 6–31 h.

The measurement does not shrink the range. It moves its content:
- The gate algebra is minutes.
- The cost sits in the 12 remover footprints and in the M1 extension for co-offered removers.
- For the measured remover, Q9's obligation reduces to forcedness. Its only open case is group-root preemption, which the recommendation routes to G1/Q6 rather than pricing a second time here.
- If the root instead states premise (iii) per hook, add a new obligation on 9 hook fields in 5 features, and a hub-census decision before any pricing.

## 10. Findings beside the brief

- `flow.concurrentInterference` refuses a Cancel End beside any concurrent work inside its Transaction (`q9c`). So on admitted programs the cancel catch's interior holds no concurrently standing scope occurrence. The measured remover's interior was empty at its run on the witness. This makes the remover's `clearInside` mostly a no-op on scope occurrences in admitted runs; the items and records it drops are outside Q9's gates.
- `rootFirst` lets any depth-0 group root preempt a draining batch. So the forcedness of a batch's tail, which this remover relies on, is exactly as strong as the open group-root work (B8, M15, M16) makes it. This is the same coupling the rootless calibration found for `Fit.alone`.
