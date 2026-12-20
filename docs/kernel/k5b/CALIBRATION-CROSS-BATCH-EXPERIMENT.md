# K5b calibration spike: cross-batch preservation (review M1, 2026-12-20)

Branch `spike/k5b-cross-batch` from `integrate/stack65` at `9eaaa4049362d4f599a74dc281694aaba7964353`, one commit `ae419daa165b1d8292da82115f9778938dc4a80a`, pushed to the scratch archive only (no origin push, no tags). Wall clock: 15:42:34 to about 16:23 CET, about 0.7 h of the 3 h box.

## Verdict in one paragraph

No counterexample: every admitted probe, run under every schedule, commits one result. Hidden tails need no premise of their own. A descendant becomes an active item once queued, and `Ghost.Holds` and `ExposedPairs` already range over every active item. A descendant keyed under its queuer is in a batch apart from every earlier ungrouped batch, and that is proved (`tail_apart`). The one new premise is `CrossUnordered`, which is `Unordered` read over two queued signals of distinct batches (`apart'_batched`, proved). The spike found one case the batch-granularity design does not cover. A group root (`finishKey?`, `readyKey?`) joins the batch of the unit that *issued* its body or trigger (`batchOf (u.push (.finish …)) = u`), not a batch of its own. So a hidden tail can merge into another pending batch. Instrumented probes never saw that happen (0 merges in about 93,000 `enabledUnits` calls), but nothing proves it cannot. That case is the concrete form of PLAN's "intra-unit case", and it also decides whether the diamond gives `RunBounded` at batch granularity. I could not do the measurement on a real witness with actual `Steps`/`StartHolds`/exposure evidence on this base, for two reasons. First, the kernel cannot reduce `List.mergeSort`, which `Step.enabledUnits` uses to order batch heads, and a cross-batch state has two or more heads by definition. Second, base has no `effect`, no `Sound` instances and no signal `Rule` births (KD2′ and the E-units are not on base). The proved parts are generic, not tied to a witness.

## Probes

Every probe ran the compiled TypeScript kernel (`packages/kernel` rebuilt at the base), profile `bpmn-2.0.2` with `orderInvariant`. Each did an exhaustive DFS over every `choose` pick sequence unless marked capped, and compared each run with the default schedule (`scheduleDisagreement`). Harness: `<session scratch>/a2/review-c/xb-probe/enumerate.ts` (one model) and `<session scratch>/a2/review-c/xb-probe/corpus.ts` (every discovered orderInvariant scenario). Models are in `<session scratch>/a2/review-c/xb-probe/m/`.

| Probe | Class | Admission | Runs (choice points) | Distinct run orders | Disagreements |
|---|---|---|---|---|---|
| corpus sweep | every orderInvariant scenario (183, 44 with a choice) | as retained | 4,591, all exhausted, at most 5 options | — | 0 |
| `p1-literal` | (a) interrupting Signal boundary on S beside a non-interrupting one on work inside S, one throw | refused `flow.concurrentInterference` | — | — | — |
| `p1-twin` (3 items) | (a) parallel MI Sub-Process, each instance's inner task with an interrupting Signal boundary | admitted † | 20,000, capped (256,256) | — | 0 |
| `p1-twin2` (2 items) | (a) as above | admitted † | 864, exhaustive (7,440) | 12, one instance's `[cancel, complete]` batch run whole before the other's, both ways | 0 |
| `p2-*` MI-finish regroup | (b) MI body finish beside a same-micro-step write | refused (`flow.concurrentWrite`, `multiInstance.mappings`, `multiInstance.outputDataItem`) | — | — | — |
| `p2-comp-ni` | (b) compensation readiness regrouped beside a non-interrupting conditional ESP fire, with the ESP's hidden tail | admitted | 8 (26) | 8, both batch orders, `begin[Esp]` then hidden tail `begin[Heard]` | 0 |
| `p2-comp-int` | (b) as above, interrupting | refused `profile.interruptedScopeEnd.terminated` | — | — | — |
| `p4-invalidate` | (c) and scope item 3: `set v`, `remove v` (read by T's conditional boundary), `set w`, `remove w` (read by H's held input and a root ESP), then `set v,w` | admitted | 36 (168) | 6, K's `occur` interleaved between the ESP's head and its hidden tail | 0 |
| `p5-finish-vs-interrupt` | (b) MI finish beside an interrupting boundary on the body | refused `multiInstance.mappings` | — | — | — |
| `p6-ready-vs-interrupt` | (a)+(b) handler write wakes an interrupting boundary on the region holding the thrower | refused `flow.concurrentInterference` | — | — | — |
| `p6-ready-vs-notice` | (b) as above, non-interrupting | admitted | 6 (16) | 6, fire's child `occur` overtakes the regrouped readiness | 0 |
| `p7-entry-*` | entry write against entered children | refused (`profile.interruptedScopeEnd.terminated`; the non-interrupting variant was malformed, `start.withoutEnd`) | — | — | — |
| `p8b` | in-closure compensation readiness (fresh group root, two none-task handlers) | admitted | 2 (2) | 1 | 0 |
| `p9-release-vs-interrupt` | A5 release (writeOrdered `child`) beside an interrupting conditional on the enclosing Sub-Process, one write | admitted | 2 (2) | 1, release runs before the cancel, which leaves no signal | 0 |
| `w-arming` | two non-interrupting conditional boundaries armed true at start: `occur(N)`, `occur(M)` in two batches | admitted | 4 (8) | 4, both batch orders | 0 |
| `w-esp` | one root Signal throw, two non-interrupting Signal ESPs: `begin[E1]`, `begin[E2]` in two batches, each with hidden tail `begin[H]` | admitted | 180 (1,164) | 180 | 0 |

† `p1-twin*` reads the loop item into each instance through a data input association, and no Scope or process declares that item. Its availability most likely rests on the `instanceItems` exception (scope item 2), so the conservative `mayHold` fix may change its admission. No other admitted probe uses Multi-Instance.

Group-root instrumentation: for one run, a scratch patch to the compiled `enabledUnits` counted queued signals whose key ends in a `finish` or `ready` step and shared a batch with another queued signal. The patch has since been restored byte for byte from the saved copy. Corpus: 93,200 calls, 612 root-form group keys (committed body or trigger, so `batchOf` is the key itself), 0 fresh group keys, 0 merges. Models: `p8b` showed 2 fresh group keys, 0 merges; every other model showed 0 merges.

## Statement

Proved and committed in `Kernel/Proofs/Concurrency/Paired.lean` (section "Across batches (M1)"):

```lean
def Batched (state : State) (x y : Item) : Prop :=
  ∃ kx ky, x = .signal kx ∧ y = .signal ky ∧ Live state x ∧ Live state y ∧ Step.batchOf kx ≠ Step.batchOf ky

def CrossUnordered (hooks : Hooks) (ctx : Ctx) (rule : Rule ctx.program) (log : Step.RunLog) (start : State) : Prop :=
  ∀ d log' state g x y lx ly (a b : Branch ctx.program),
    Derived hooks ctx rule none log start (rule.start start) d log' state g →
    Batched state x y → g x lx → g y ly → Parts lx ly a b → ¬ a.Ordered b

theorem apart'_batched (steps : Steps …) (apart : Apart ctx.program) (started : StartHolds …)
    (unordered : CrossUnordered hooks ctx rule log start) (exposed : ExposedPairs hooks ctx bounded effect rule log start)
    (reach : Reaches hooks ctx none log start d log' state) (batched : Batched state x y) :
    Apart' (effect state x) (effect state y)

theorem tail_apart (keyed : Laws.State.QueuesKeyed s)
    (ran : Step.runEnabled hooks ctx (.signal unit next batch) s = .ok (key, after)) {other : UnitKey} {i p : Nat}
    (queued : other.signalUnit i ∈ s.queuedSignals) :
    Step.batchOf (unit.signalUnit p) ≠ Step.batchOf (other.signalUnit i)
```

Designed but not proved: the batch diamond. Take a state reached from the closure's start with no batch draining, and two batches `A ≠ B` with heads offered. If drain(A) reaches `sA` and drain(B) reaches `sB`, then drain(B) from `sA` and drain(A) from `sB` reach one state. If either side fails, both fail with one failure (`FailureSideAgrees`). Its premises are `Steps`, `StartHolds`, `ExposedPairs`, `CrossUnordered` and `Apart`, together with K5b's unit-level diamond from `Apart'` (the E-units, not on base) and a queue frame: a unit keeps every queued signal outside its own key and its own batch, as `Laws.Step.WriteLeaves.kept` already states for `write`. Why hidden tails need nothing more: a drain runs whole, so every pair the exchange swaps is one signal of A's drain against one of B's, with both queued at the moment of the swap. A descendant that A queues during its drain is queued under A's running unit key, so `tail_apart` puts it in a batch apart from B. So every swapped pair is `Batched` and meets `apart'_batched`.

The uncovered case is a hidden tail keyed as a group root. `conclude` keys it under `groupKey?`, and its batch is that of the unit `u` that issued the body's scope segment or the trigger's occurrence. If `u`'s batch is pending and not draining when another batch's unit queues the root, the root joins it. Breadth order (`UnitStep.stepRank`: signal 0 < finish 4 < ready 5) places the root after all of `u`'s ungrouped signals, so its order against those matches the other schedule. Against another group root of `u` queued earlier by a different unit, though, the relative order can differ. That pair sits in one batch, so it is neither `Together` nor `Batched`, and no premise covers it. It also breaks the batch diamond's shape at batch granularity: one side runs the root inside B's drain, the other runs it as an extra drain afterwards.

## Census

Tool, against the base: `node scripts/hub-census.ts --base 9eaaa4049362d4f599a74dc281694aaba7964353` (output in `<session scratch>/a2/review-c/xb-census.out`):

`hub-census: 3 types with new strict (i) consumers outside their owner family, 0 new obligation fields, 0 vacuity facts changed, 0 producers with changed fan-in, 0 State producers added, removed or reclassified, 0 types with a changed shape, 0 retyped record fields, 0 law theorems with changed premises`

The three types are `Kernel.Ctx` (688→689 sites), `Kernel.State` (1627→1628) and `Kernel.Laws.State.QueuesKeyed` (0→1, first use from `Proofs/Concurrency`). These are new consumers of existing types. No type gains a case or field, so form 1 does not apply.

By hand, over the four forms:

| Form | Finding |
|---|---|
| 1 new case or field consumed outside its owner | none: no type changed; the new defs are `Prop`s in `Proofs.Concurrency.Paired` |
| 2 new obligation per hook | none: `CrossUnordered` is one obligation of the closure's rule, discharged through each `FanOut.ordered`, never per hook |
| 3 premise discharged as impossible made possible | none: no state fact changes; `tail_apart` reads the existing `QueuesKeyed` invariant (`Laws/State/Invariant.lean`, field `queues`) |
| 4 fact keyed on a producer's arguments | none in what is proved. A risk if `CrossUnordered`'s discharge needs facts about which features queue signal descendants (open question 3): that would be form 4 and would stop the design |

Check-first pass: the design adds no runtime check and changes no runtime path, publication name, activation numbering or key. Verdict: **no hub** in the proved lemmas or in the designed premise. Two designs stay out of this verdict and need their own census before adoption: the group-root fix and the witness-unblocking sort change (below).

## Measured

| Piece | Measured |
|---|---|
| `Batched`, `CrossUnordered`, `apart'_batched` written and built (`Kernel.Proofs.Concurrency.Paired`, 200 jobs, exit 0) | about 3 min, 15:56–15:59 |
| `tail_apart` proved in scratch, then moved into `Paired` and rebuilt (exit 0) | about 2 min, 16:10–16:12, plus 2 min to integrate (16:13) |
| The strong-confluence core of `RunBounded` and `equal_length`, as an abstract relation (`spikes/k5b-cross-batch/Fuel.lean (branch spike/k5b-cross-batch)`: `exists_terminal`, `bounds`, `run_bounded`, `equal_length`) | about 1.5 min, one fix included, 16:19–16:20:28 |
| Real-witness evidence (`w-arming` and `w-esp` hand-built in Lean, admitted per `#eval`) | stopped after about 12 min (16:00–16:12): the first unit's `fire` does not reduce under `decide +kernel` |

Why the witness stopped. These mechanisms are checked, not guessed:

- `List.mergeSort` is well-founded recursion, and the kernel does not reduce it on two or more elements. `decide +kernel` fails on `[2,1].mergeSort … = [1,2]` (`Wms2.lean`), while `[]` and `[5]` reduce. `Step.enabledUnits` sorts its batch heads with it (`Kernel/Step/Order.lean`, `heads.mergeSort`), and a cross-batch state has at least two heads. So `fire` on any cross-batch state is stuck by construction. `Feature.Propagation.ownReceivers` (`Throws.lean`) sorts receivers the same way. It is why `w-esp`'s Signal throw with two receivers is stuck, while a None throw at the same position reduces (`W9.lean`).
- `mixHash` and `String.hash` are `opaque` externs (`Init/Prelude.lean`). `decide +kernel` fails on `mixHash 1 2 == 0` (`W8.lean`). A scope segment's fingerprint step uses them (`Kernel/State/Key.lean`, `ScopeSegment` `SpineStep`, and `Issue.code` for fresh issues). So any witness whose closure enters a Sub-Process, ESP or Activity scope is probably stuck too. `w-arming` sticks at its first unit, which begins a User Task, but I did not isolate the cause there.
- The draft's `EqualFanWitness` (`6248bceee`, 671 lines) escaped both, since a token split to two root catches sorts and fingerprints nothing.

Even with states computed, `Steps` and `StartHolds` for a signal witness need what base lacks: an `effect`, `Sound` against IL accounts, and a `Rule` with signal births and their `FanOut`s. That is K5b's E-unit and KD2′ body, not a spike-sized piece.

## Price

Raw figures are unmeasured unless marked measured. The documented calibration on small proof rows is 6–12× over (`CALIBRATION-QUEUE-ORDER-EXPERIMENT.md`). This spike's three measured lemmas had no prior price, so they add no new ratio. The two costliest items, 4 and 5, are unmeasured.

| # | Item | Raw price |
|---|---|---|
| 1 | `apart'_batched` | done, measured about 0.05 h |
| 2 | `tail_apart` (ungrouped hidden tail) | done, measured about 0.07 h with integration |
| 3 | Run-bound core (abstract) | done in scratch, measured about 0.03 h |
| 4 | Batch-drain exchange: the batch diamond from the unit diamond, the queue frame for every unit kind, and hidden tails by `tail_apart` | 4–8 h, unmeasured; needs K5b's unit-level diamond first |
| 5 | `CrossUnordered` discharge, per `FanOut` mechanism (9), from the rule's births | 3–8 h, unmeasured; risk in open question 3 |
| 6 | Group-root merge (the intra-unit case): option (i) gives each group root its own batch (`batchOf` returns the key for a `finish` or `ready` last step, Lean and TypeScript pair, ports in `Laws/Step/Waiting.lean` and `Laws/Step/Order.lean`, re-probe) | 2–4 h plus a 0.5 h census, unmeasured |
| 7 | Fuel: instantiate item 3 on the metered relation (`MReaches` at batch and round granularity, `Offered`, `FailureSideAgrees`, meter monotonicity) | 2–5 h, unmeasured |
| 8 | Witness unblocking, if witness-level calibration is wanted: a structurally recursive sort in `enabledUnits` and `ownReceivers` (behaviour-equal for a total order with key tie-break) with law ports | 2–4 h, unmeasured; the opaque fingerprint has no price yet |

Against the plan:

- **Cross-batch (items 4 and 5): 7–16 h raw**, against PLAN's 10–25 h for the cross-batch exclusion lemma. The removal-footprint part of that price is no longer a separate lemma here, because `ExposedPairs` and `Sound` already carry it for every active pair. It stays inside K5b's KD2′ body and is not new cost.
- **Intra-unit (item 6): 2.5–4.5 h raw**, against PLAN's 2–6 h, with the fix of option (i).
- **Fuel adds items 3 and 7: 2–5 h raw**, the core measured at about 0.03 h.
- **Total M1 plus fuel: about 11.5–25.5 h raw.** That exceeds the ledger's 3–9 h allowance on raw figures. Only at the documented 6–12× ratio (about 1–4 h) would it fit, and that ratio comes from small rows, while items 4 and 5 are unmeasured. This is a costly item to disclose to the owner (over one agent-day raw).

Fuel answer. The designed diamond is one action on each side at the metered relation's own granularity (a whole signal batch, a token or idle unit, a round). It runs the same multiset of units on both sides, and children's keys derive from their parents' keys, so neither side depends on the order. That is the strong confluence `Fuel.lean`'s `bounds` needs. So the diamond gives **`RunBounded` directly**, and with it `equal_length` and progress: every bounded run extends to a committing one, by `exists_terminal`. This holds only while no group root merges into a pending batch (item 6). A merge makes one side run the root inside B's drain and the other run it as one more action, so action counts differ by one and `RunBounded` at batch granularity fails. Item 6's fix is therefore also the fuel's precondition. If item 6 were instead closed by proving merges unreachable, the weaker form (`equal_length` plus progress) would need the same proof, so option (i) is the cheaper route for both.

Correction (fifth external review, 2026-12-20): the fuel answer above and the 2-5 h and 11.5-25.5 h prices are withdrawn. The one-action diamond fails without group roots (B9: signal priority forces a fired boundary's `fire` and `occur` before another token), a whole batch charges one fuel per signal while the abstract path counts one edge, and the kernel's default schedule is outside `enabledUnits` (B8); the proposed own-batch group root is withdrawn. See the [K5b record](README.md).

## Open questions

1. **Group-root merge.** I recommend option (i), a group root as its own batch: it makes the whole case `Batched`, keeps `RunBounded` at batch granularity, and matches DC30's wording ("a group root of its own"). Its cost is that a root no longer drains straight after its issuer's batch, which gives more interleavings to re-probe. The alternative is to prove merges unreachable: an issuer's batch drains whole, and progress on the body or trigger needs its descendants or the token and idle phase. That argument crosses features, so it is hub-shaped (H8) and I do not recommend it. Option (i) needs its census first, since `Shape` and `WriteLeaves` read `batchOf`.
2. **`instanceItems`.** `p1-twin` and `p1-twin2` probably depend on the exception (dagger above). Re-run both after the `mayHold` fix; nothing else depends on it.
3. **Ordered pairs with signal descendants on both sides.** `CrossUnordered` fails wherever an ordered parting (for example writeOrdered's resumed against `child`, or against `continuation`) has signal descendants in two batches at once. My discharge argument is that the preempted side is a token or idle continuation, or a same-unit child in the writer's batch whose own descendants come later. `p9` (A5 release against an interrupting conditional) was admitted and agreed, and its release left no signal. A release whose begin queues a signal (for example a conditional boundary armed true at begin) is the next probe to write. If it is admitted and disagrees, it is a kernel or admission finding, not a premise to add.
4. **Witness-level calibration.** On this base it is blocked for any cross-batch closure, by `mergeSort`, and very likely for any program that enters a scope, by the opaque hash. Decide whether calibration needs item 8 or will go symbolic, by `simp` over `List.mergeSort` equations: `simp [List.mergeSort]` closes the two-element sort.
5. **Still to check from the design:** whether `finishOrdinal`/`freeOrdinal` of group roots depends on the schedule (it reads queued signals and transitions); the D3 join draw (rounds are enabled alone, so excluded); `FailureSideAgrees` over the batch diamond.

## Files

- Commit: `ae419daa165b1d8292da82115f9778938dc4a80a` on `spike/k5b-cross-batch` (archive `<session scratch>/archive.git`), `Kernel/Proofs/Concurrency/Paired.lean` (1,120 lines, 992 nonblank). `git diff --check` is clean, and the build of `Kernel.Proofs.Concurrency.Paired` exits 0.
- Scratch Lean: `<session scratch>/a2/review-c/xb-lean/` (`W0.lean`–`W9.lean` witness attempts, `Wms.lean`/`Wms2.lean` sort reduction, `Tail.lean`, `Fuel.lean`).
- Probes: `<session scratch>/a2/review-c/xb-probe/` (`enumerate.ts`, `corpus.ts`, `m/`, `corpus.out`, `corpus-instr2.out`).
- Logs: `<session scratch>/a2/review-c/xb-*.log`, census `<session scratch>/a2/review-c/xb-census.out`.
