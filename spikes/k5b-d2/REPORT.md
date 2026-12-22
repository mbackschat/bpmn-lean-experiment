# K5b D2 calibration: `WellFormed.innerStarted`

The spike branch `spike/k5b-d2` in `<session scratch>/a2/k5b-checker` starts from `spike/k5b-g1` (`fd5e1cfbf5886224586115ff19b7f78b1a24897e`). It has three commits, all pushed to `../../archive.git`, where the ref was verified:

| Commit | Content |
|---|---|
| `38a31176d9c9c3066f2ca332525e7d910c85da6f` | The field, every `WellFormed` construction site, and the Subscriptions producer |
| `5123dc6ae806c71464baa833bb66e06639babff9` | The transport: pop → `BodyPhases.begin` → `HookContract.enterSubProcess`/`behaveSubProcess` → Scopes |
| `b0db7cf9cbd70512918b6dd02b223834f4941678` | `spikes/k5b-d2/D2Start.lean` (Scopes' discharge, the admission lemma, the witness and the controls), its fixtures, and the port of Q4's `ScopesNested` |

The kernel executables are untouched; every edit is in Laws, Proofs or spikes. Evidence is in `<session scratch>/a2/review-c/d2/`:

- `census.txt`;
- `importers-phase1.log` and `importers-phase2.log`;
- `spikes.log`;
- `d2start.log`;
- `neg/`;
- `probe/espw.mjs` and `probe/espw.log`.

## 1. Result

D2 holds and is not a hub. The design was built and proved in full:

- the field is in `WellFormed`;
- all 18 `WellFormed` construction sites are filled;
- the Subscriptions producer is proved, its premise supplied by Subscriptions' own applier;
- Step's pop, `BodyPhases.begin` and the Scope hook tuples carry the start's element to Scopes' `behaveSubProcess`.

At `behaveSubProcess`, the carried fact and the admission fact `StartsSingle` give Q4's `InnerOfStart` and `BeginPlaced`, so the behave hook keeps `Nests`. `StartsSingle` is **proved from `AdmissionRegistry.admit p = none`**, not assumed. All 222 kernel importers and all 33 spike importers of `Kernel.Laws.State.Invariant` build green; one spike needed a port.

The design was applied on an admitted witness, a non-interrupting Event Sub-Process with one Timer start. The witness is opened by the registered `Step.step`, and its Timer is fired by a second registered `Step.step`. The four mutant controls each fail at the mutant alone.

`notSelf` is **not** derivable by Subscriptions, nor by Step from today's facts (verdict in section 5).

## 2. Old and new types

**New definition and field** (`Kernel/Laws/State/Invariant.lean`):

```lean
def InnerStarted (program : Program) (s : State) (request : BeginRequest) : Prop :=
  ∀ id ∈ request.inner.toList, ∀ occurrence ∈ s.occurrences, occurrence.id = id →
    request.reserved = none ∧ StartsUnder program occurrence.element request.element
-- WellFormed, after `sited`:
innerStarted : ∀ request, Queued s request → InnerStarted program s request
```

The file also adds `InnerStarted.mono` (fewer occurrences) and `InnerStarted.none` (`inner = none`).

The conjunct `request.reserved = none` was added during the transport. Without it, `BodyPhases.begin` cannot name the begun element when a request both reserves and carries an inner.

**Retyped contracts and records.** In each case the old type is the new one without the added conjunct or premise.

| Declaration | Change |
|---|---|
| `SubscriptionsOps.insideBegin`/`closeBegin`/`reopenBegin` (`Kernel/Laws/Subscriptions.lean`) | Gained premise `StartsUnder program item.element element` after `Linked` |
| `Laws.State.Fired`, start conjunct | Was `found.scope = item.scope`; now `found.scope = item.scope ∧ found.element = item.element` |
| `BeginOrigin` fresh disjunct (`Laws/Step/Contract.lean`) | Was `continuation = .flow ∧ reserved = none ∧ FreshSource …`; now also `inner = none` |
| `BodyPhases.begin` conclusion tuple | `… ∧ found.scope = placed` became `… ∧ found.scope = placed ∧ StartsUnder program found.element (beginOccurrence …).2.element` |
| `HookContract.enterSubProcess` (premise and conclusion), `HookContract.behaveSubProcess` (premise), `ScopesOps.clear` (premise), `BeginFrame.ready` | The inner tuple's `found.scope = occurrence.scope` became `found.scope = occurrence.scope ∧ StartsUnder ctx.program found.element occurrence.element` |
| `Laws.Scopes.Entered` | Takes `program` as its first argument |

**Law and Proofs theorems with new binders:**

- `signal_wellFormed` gained `+starts`, an auto-param that discharges non-begin signals;
- `signal_named_wellFormed` gained `+started`;
- `fired_begin` gained `+under`;
- `clearInside_inner`, `disarm_ready`, `withdrawHost_keeps`, `enter_keeps`, `enterSubProcess_keeps`, `behaveSubProcess_keeps`, `beginScope_keeps` and `dispatch_keeps` have the widened tuple.

**New State lemmas** (`Kernel/Laws/State/Begin.lean`):

- `begin_innerStarted`: the begun record's start lies under the begun element;
- `innerStarted_signal` and `innerStarted_token`: a popped request keeps the field at the state after the pop.

## 3. Census and manual supply check

`node scripts/hub-census.ts --base fd5e1cfbf5886224586115ff19b7f78b1a24897e` reports at HEAD `5123dc6ae`; the third commit is spike-only. Full output: `review-c/d2/census.txt`.

> hub-census: 0 types with new strict (i) consumers outside their owner family, 0 new obligation fields, 0 vacuity facts changed, 0 producers with changed fan-in, 0 State producers added, removed or reclassified, 8 types with a changed shape, 7 retyped record fields, 11 law theorems with changed premises

**Manual supply check: who supplies each new premise.**

| Premise | Consumer | Supplier | Form 4? |
|---|---|---|---|
| `StartsUnder item.element element` on the 3 SubscriptionsOps fields | `fired_begin` → `signal_named_wellFormed` | Subscriptions' own applier: one `have` from its `typed` (`start?`) and `parent` (`Laws/Subscriptions.lean`, near the ESP begin arms) | no: owner's own fact |
| `started : InnerStarted` on `signal_named_wellFormed` | `WellFormed` fill | `fired_begin` (`under`); `released_wellFormed` and `scopesOps.begin` give `InnerStarted.none` from their own `inner = none` | no |
| `starts` on `signal_wellFormed` | `WellFormed` fill | `queue_wellFormed`: `ready.1` (`names = []`), Step's own; the auto-param covers non-begins | no |
| `inner = none` in `BeginOrigin` fresh | `BodyPhases.begin` fill | Step's own literals (`beginRoot_keeps`, `arrive_keeps`) | no |
| `StartsUnder` in the `BodyPhases.begin` conclusion | Step's `beginScope_keeps` → hook tuples | `Proofs/Step.lean`: `begin_innerStarted` plus `innerStarted_signal`/`token` from `WellFormed` at the pop | no: a State fact |
| `StartsUnder` in the `enterSubProcess`/`behaveSubProcess`/`clear` tuples | Scopes | Step through `BeginFrame.ready`; Propagation's `clearInside_inner` call passes `inner := none` (vacuous) | no |
| `found.element = item.element` in `Fired` | `fired_begin` | `closeItem_fired`, a State law, its own | no |
| `StartsSingle program` (Scopes' choice point) | `innerStart?_startsUnder` | **admission**, proved: `startsSingle_of_admit` | no: an admission fact |
| `IdsUnique program` | Q4's `entered_placed` (element half) | the existing IL identifier contract, a hypothesis throughout the kernel | no: unchanged from Q4 |

**Hand-checked hub classes** (the check-first pass):

- **H1, H9:** no type gains a case.
- **H2:** no new obligation kind. The producer premise sits on three existing Subscriptions fields and is filled by their owner. The shared lemma's new premise `started` sits next to the existing `placed : InnerPlaced`, and is filled by `InnerStarted.none` wherever `inner = none`.
- **H3:** no dismissed fact becomes possible.
- **H6, H8:** no executable change, no runtime check added or newly reached, and no fact made false.
- **H7:** see section 7.
- **H18:** fan-in is unchanged (census). The only producer of a begin with `inner ≠ none` is `fireEventStart`, the sole setter at `Feature/Subscriptions.lean:439–459`.
- **H19 improves:** reading `request.inner` as "an Event Sub-Process start's reservation" is now a proved fact, not a flag reading.

## 4. Statements proved, with premises and owners

All of these are in the kernel build (commits 1–2), green in every importer.

- **The Subscriptions Event Sub-Process begin producer.** `Proofs.Step.fired_begin`, filled into `insideBegin`, `closeBegin` and `reopenBegin` (`Proofs/Step/Subscriptions.lean`). Premises: `WellFormed`, `Fired` (State), `site = .start`, `start?` (Subscriptions), and `under` (Subscriptions' applier).
- **Transport through the pop.** `Proofs/Step.lean`, `bodyPhases.begin`, reads the field off the queue entry `BeginOrigin` names: `innerStarted_signal` or `innerStarted_token`. A fresh begin uses `InnerStarted.none` from `bare`. `begin_innerStarted` then puts it on the conclusion tuple. Owner: Step and State.
- **Transport through entry and behave.** `HookContract.enterSubProcess` and `behaveSubProcess` carry the tuple, and `Proofs/Step/Contract.lean` `registered_contract_of` compiles unchanged. Owner: Step.
- **Preservation: all 18 `WellFormed` constructions**, which covers every mutator path, including close, rearm, withdrawal, absorption, deferred work, hold and commit. **The costliest other path is rearm** (`afterFiring` → `openSubscription`):
  - `Reserves.wellFormed` (`Laws/State/Reserve.lean`) must show that the new reservation is named by no queued begin. It does this by contradiction, from `formed.claimed.named` and `fresh`: 5 lines.
  - The rearmed begin then goes through `reopenBegin`'s `fired_begin`, with `Fired` from `openSubscription_fired`, which is unchanged.
  - Close (`closeItem_fired`) needed only the `Fired` conjunct.
  - Withdrawal (`Cleared`, `Prunes`, `Left`) is pass-through via `Queued.shrink` + `mono`.

Proved in `spikes/k5b-d2/D2Start.lean`. All carry only `[propext, Classical.choice, Quot.sound]`, and the file has no `sorry`.

- **`startsSingle_of_admit`:** `admit program = none → StartsSingle program`. The proof goes `findings_nil_of_admit .elements` → `element` → `kindChecks` → `startCombination = none`, plus `canonical_of_admit`, `place` and two members of `siblingStarts`. Owner: admission.
- **`innerStart?_startsUnder`:** under `StartsSingle`, a start declared under the scope is the one `innerStart?` chooses, for any payload kind.
- **`innerOfStart_of_ready`:** the behave hook's tuple plus `StartsSingle` give Q4's `InnerOfStart`.
- **`behave_begin_placed`:** Scopes' triggered-start begin `{ element := start, scope, reserved := entry.inner }` is `BeginPlaced`. Premises: `IdsUnique`, `StartsSingle`, `WellFormed`, and the hook's own `named`/`entered`/`ready`/`chosen`.
- **`behave_nests` and `behave_nests_of_admit`:** `behaveSubProcess`'s triggered-start branch keeps `Nests` from `NestedInv`, the hook's premises, `IdsUnique` and `admit = none`. This is exactly Q4's gap at `behaveSubProcess_keeps`, closed with no Subscriptions producer fact. The implicit-start branch is Q4's existing `entered_placed_bare` and is not D2's.

**The witness** is `fixtures/espw.program.json`: `S → W → E` with a non-interrupting Event Sub-Process `ESP`. `ESP`'s only start is `ES`, a `PT1S` Timer, and `ES → EW → EE`.

- `admitted`: `admit p = none`.
- `ran1`/`ran2` and `atRest1`/`atRest2`:
  - `s1 := Step.step Registry.hooks p none start`;
  - `s2 := Step.step Registry.hooks p (some s1) fire`, the `timerFire` of `ES`;
  - `AtRest`, including the new field, holds at both, from `registered_startIs` and `registered_stepKeeps`.
- `observed2`: `s2` holds `ESP`'s occurrence, and `EW` in `ESP`'s scope occurrence.
- `formed_q`, `field_q`, `reservation_es`:
  - at `s1`, `ES`'s open item `it` is fired through the producer's fill (`fired_begin`, the `closeBegin` arm), giving `q`;
  - at `q` the field reads the standing reservation (element `ES`) as a start under `ESP`, with the begin unreserved.
  - The TS kernel's tap at the same fire shows the identical begin request: `element ESP`, `scope ""`, `inner 2:ES#0@`, `writes []`, `locals []` (`probe/espw.log`).
- `innerOf_q`: for any `ctx` with `ctx.program = p`, whatever `innerStart?` chooses in `ESP` is the reservation's element. `StartsSingle p` comes from `startsSingle_of_admit admitted`; `single'` re-checks it by evaluation.

**Evidence limit.** `q` is the state the producer's fill makes from the real `s1`. It is not extracted from inside `ran2`'s run. That run as a whole is covered by `atRest2`, the registered theorem, whose proof uses the same fills.

## 5. `notSelf` verdict

**Subscriptions cannot derive it.** `openBegun` receives `host`, a bare `boundaries : Bool` and state facts (`Laws/Step/Contract.lean:807–811`). `Nests` admits `LiesIn.self` unconditionally (`Laws/State/Nested.lean:81`: `holder.element = some id → LiesIn program holder id`). So with Subscriptions' facts, a host may lie in a scope occurrence of its own element. `boundaries` is Step's `opensBoundaries payload.envelope` (`Step/Begin.lean:156`: `!boundaries.isEmpty && multiInstance.isNone`), and Subscriptions does not see it.

**Step cannot derive it from today's facts either.** Nothing in `WellFormed` or `Nests` ties self-lying to a Multi-Instance element or a compensation handler. Supplying `notSelf` itself on `openBegun` would make Step rest on every `Signal.begin` producer's scope choice: Multi-Instance's instance begin, Compensation's handler begin, and every other producer showing it is not self. **That is census form 4 (H18): a hub.**

**A route with no hub.** This is unmeasured, by reading.

1. `LiesIn.self` carries its reason as an IL fact: the element has a Multi-Instance marker, or is a compensation handler.
2. Its producers supply that reason from their own appliers:
   - Q4's Multi-Instance instance begin (`spikes/k5b-q4/MultiInstanceNested.lean:61`);
   - Compensation's handler begin, which no spike has proved yet;
   - the two reflecting checkers (`Q4Pair.lean:795`, `F2Nested.lean:143`), whose `liesB` gains the check.
3. `notSelf` at `openBegun` then follows from:
   - `Nests`;
   - Step's own premise on `HookContract.openBegun`, `boundaries = true → (element? host.element).bind envelope? |>.all (·.multiInstance.isNone)` (Step's own function: a field retype, not form 4);
   - admission's `compensation.handlerBoundary` (a handler's `openHost` folds an empty boundary list);
   - IL facts excluding `inside` and `called` for `holder.element = some id`. No kernel lemma for IL parent acyclicity was found; this is **unverified**.

The route changes `Nests`, a K5b lane type that is not in the kernel yet, so its census is spike-local. Estimate: 2–7 h, unmeasured.

## 6. Controls

The mutant files are in `review-c/d2/neg/`, generated by `review-c/d2/tools/mutants.py`. Each is the spike file plus one mutant theorem. Each elaborates with exactly one error, at the mutant (`neg/*.log`):

| Control | Mutant | Result |
|---|---|---|
| N1 mutant start choice | `reservation.element = ew` (the ESP's Task) | `native_decide` evaluated it false |
| N2 second start, admission | `espneg2` (a second Timer start `ES0` in `ESP`): `admit pneg2 = none` | false |
| N3 second start, the law | `StartsSingle pneg2` | false |
| N4 mutant producer | `fired_begin` queuing the begin for `EW` (the start is not under it): its `StartsUnder p it.element ew` | false; the producer premise cannot be met |

In-file controls, proved:

- `mutant_choice`: `¬ InnerOfStart q request.inner ew`.
- `neg_refused` and `neg2_refused`: `admit = some "start.subProcessCombination"` for `espneg` (a None start `ES0` before `ES`) and for `espneg2`.
- `neg_unsingle` and `neg2_unsingle`.
- `neg_divergent`: under the refused `espneg`, the step opens `ES0`'s item, not `ES`'s. Both are starts under `ESP`, so the field holds for either, but `innerStart?` chooses `ES` (the first with a subscription). Without admission's one-start rule, the reservation's start and the chosen start differ.

The TS probe confirms this executably. In `espneg` the fire begins `ES` with `ES0`'s reservation, and the run ends with `ESP` gone (`probe/espw.log`). This is F2's `esp2` finding, which admission refuses.

## 7. Construction sites of `WellFormed`

There are 18 sites in 11 files. F2 counted 8; the census tool's `WellFormed` strict-site count is 405 uses in 72 files, unchanged.

- **Real proofs (5).** All are State laws, each 3–6 lines:
  - `Begins.wellFormed`: the begun record is unclaimed, else old.
  - `Reserves.wellFormed`: a fresh reservation is named by nothing.
  - `StartsReserved.wellFormed`: a case split, with the old occurrence in both cases.
  - `Keeps.signal_wellFormed`: the new begin comes from `starts`.
  - `Enter.deferBegins_wellFormed`: deferred requests are `nameless`.
- **Pass-through (13):**
  - shrink plus `mono`: `Frames` 1, `Clear` 3, `Enter.enterScope` 1;
  - `formed.innerStarted`: `Issuer` 1, `Keeps` 3, `Opens` 1;
  - vacuous: `Initial` 1, `Sample` 1, `CompactedKeys` 1.

**The H7 burden for later features.** A future State operation that adds occurrences pays a freshness case like `Begins` or `Reserve`, which `ReservationsClaimed` already supplies. A future producer of a begin with `inner ≠ none` pays `StartsUnder` at its own field. Every other begin producer discharges `InnerStarted.none` inside the shared lemma.

## 8. Axioms

From `review-c/d2/d2start.log`:

- The generic spike theorems carry `[propext, Classical.choice, Quot.sound]` only: `startsSingle_of_admit`, `innerStart?_startsUnder`, `innerOfStart_of_ready`, `behave_begin_placed`, `behave_nests` and `behave_nests_of_admit`.
- The witness theorems add per-use `native_decide` axioms: `atRest2`, `observed2`, `formed_q`, `field_q`, `innerOf_q`, `mutant_choice` and the `neg_*` controls. The axioms come from `triple`, `s1`, `s2`, `it`, `it_site`, `it_start`, `it_under`, `reservation`, `admitted` and the control checks.
- The kernel theorems' axioms are unchanged in kind. The edits add no `native_decide`, `sorry` or axiom.

## 9. Times

The run started at 03:39. The commit landed at 04:44. All times are wall-clock.

| Phase | Wall | Of which builds |
|---|---|---|
| 1. The field, 18 sites, producer, `Fired`, `reserved` strengthening (03:44–04:04:39) | 25 min | One green pass of the 222 kernel importers takes 424 s summed (`importers-phase1.log`); 1.5 passes ran |
| 2. Transport, including the declared script `tools/transport.py` and 3 pattern fixes plus 1 projection fix (04:05–04:11:40) | 7 min | 319 s, 209 importers (`importers-phase2.log`) |
| Spike importers (04:11–04:40) | 29 min | 1,672 s summed over 33 spikes, of which `induction2.FullState` took 616 s and `induction3.Monitor` 952 s (pre-existing, not D2); 1 port (`q4/ScopesNested`, `clear`'s tuple, 1 min) |
| 3. Scopes' discharge, admission lemma, witness, controls, census, `notSelf` reading | about 20 min active (written while the spike job held the Lean lane; 7 elaborations of 1–4 s each, 04:40–04:44) | – |
| Total to commit | 65 min | |

The 3 h trigger was not reached, and no stop trigger fired.

**Build cost of a `WellFormed` edit:**

- kernel: 222 importers, 424 s summed, one at a time;
- spikes: 33 importers, 1,672 s, 94 % of it from two spikes.

## 10. Re-estimate

**Scaling.** F2's rule multiplies measured minutes by 5–30 for landing. That rule was for sampled fills. Here the measured work is the complete D2 change, built green across all importers, so the remaining landing work is:

- review, comments and doc;
- moving `D2Start`'s generic lemmas into Laws next to the Q4 lane (about 120 lines);
- rebasing onto the current `tracks-c` mainline, whose `WellFormed` fills may have moved.

Measured D2 work is 25 + 7 + about 15 min (Scopes discharge and admission lemma), about 47 min. Landing at ×2–5 gives **1.5–4 h**.

| Sub-item | F2 (h) | Now (h) | Basis |
|---|---:|---:|---|
| `InnerOfStart`, D2 (field, 18 sites, producer, transport, Scopes discharge, `StartsSingle` from admission) | 3–8 | 1.5–4 | measured 47 min complete × 2–5 |
| ESP begin parent premise (R5, R6: about 11 fields) | 1–3 | 0.7–2.5 | the applier supply measured at 3 of 11 fields: one `have` each, minutes; the other 8 unmeasured |
| boundary placement, including `notSelf` | 2–6 | 2–7 | the verdict adds a `LiesIn.self` reason, a Compensation handler-begin supply and an IL acyclicity fact; unmeasured |
| all other rows | unchanged | unchanged | – |
| **Q4 total** | **≈26–74 (center ≈45)** | **≈24–71 (center ≈43)** | the row deltas above |

The measured share of Q4 rises by D2's row, now measured in full. The costliest unmeasured items remain:

- the ghost `Steps` family (8–17.5 h);
- C1 (4–10 h);
- the `notSelf` route (2–7 h).

**Recommendation:** calibrate the `notSelf` route next. It is the only remaining item with a hub risk: route R1 is form 4, and route R2 is unmeasured. Its costliest proof is the Compensation handler begin's `self` reason, so calibrate that first.

## 11. Hub judgment

**D2 is not a hub.**

- The census is clean on all four forms.
- Every new premise is supplied by its owner (Subscriptions' applier), by Step's or State's own facts, or by admission (`startsSingle_of_admit`, now proved).
- The cross-feature cost is the one-time retype of 7 record fields and 11 theorems, all measured and built green. It is a priced cost, not a recurring obligation.
- The new `WellFormed` clause (H7) has the shape of `innerPlaced` next to it. 13 of its 18 fills are pass-through.

D2 crosses Step, Scopes and Subscriptions, so it still falls under the owner disclosure rule (a proof that crosses features). Its measured cost is now under one agent-day.

**`notSelf` is the open hub risk.** As a Step-supplied premise on `openBegun` it is form 4, a hub. Through a reasoned `LiesIn.self` it is not, but that route is unmeasured.

## 12. Unverified

- The `notSelf` route in section 5: an IL parent-acyclicity fact, the `called` case, and Compensation's handler begin as a `self` producer.
- Whether `tracks-c`'s current `WellFormed` has moved since `a88d8c9dd`, which would change the rebase cost.
- `IdsUnique` stays a hypothesis, as everywhere in the kernel.
- `q` is the producer's fill applied to the real `s1`, not a state extracted from inside `ran2` (section 4).
