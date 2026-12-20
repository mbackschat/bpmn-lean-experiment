# K5b calibration spike: queue order and the S-C sites (2026-12-20)

Branch `spike/k5b-queue-order` from `b1d637487099fd2c5862097934ec079e6bc859f5`, one commit `917f55cc046078598afffe3e3af5addeefc22194`, archived in `the session's scratch archive`. Clone: `<session scratch>/a2/lw`.

Clock: `date` stamps. Start 11:32:15, stop and resume at 11:35:46 (the stop is at most 3 minutes; it is excluded below), end 12:02:08. Total about 30 min of wall clock including the stop. Build logs: `a2/review-c/qo-b0.log` through `qo-b14.log`.

## Verdict

- The queue-order invariant as the register states it ("every queued signal's requires and acts targets stand, kept by every remover through FIFO order (firstBreadth)") is a hub (H8, census form 4). Per the brief, its design was stopped and no part of it was built.
- Two of the six S-C rows did not need it. They are proved and moved from S to P:
  - `begin-into-missing-scope` (row 95);
  - `queued-work-occurrence-gone` at `Step.complete` (row 76).
- The four order-bound rows stay S:
  - `~queued-work-scope-gone` and `~queued-work-occurrence-gone` at `Step.gone`;
  - `raise-from-missing-scope`;
  - `boundary-scope-gone` at Propagation.

## The invariant's design and why it stops

The design statement was `QueueTargets`, a closure-state invariant, not a `WellFormed` clause, since a commit's queues are empty. It reads: every signal queued under unit key `k` whose `SignalWork.requires` or `acts` names `x` has `x` standing, unless a stale gate (`scopes`/`occurrences`) refuses it first.

It would live beside `Laws.Step`'s closure invariants, and it has three preservers:

1. Every producer through `queueBatch`.
2. Every remover.
3. `Step.settle`'s order: `firstBreadth`, with the existing order core `firstBreadth_least`, `breadth_push`, `breadth_siblings`, `breadth_lt_trans` and `breadth_total`, plus a missing children-inherit-order lemma.

### Hand census

Preservers 1 and 2 are the hub.

- **Immediate removers.** These remove inside the running unit instead of the two-step withdraw-then-`cancel` signal:
  - `clearInside` at Propagation's cancel catch (`leaveOccurrence`), `failExit` and the Terminate end (`Throws.lean`);
  - `endInstance`;
  - `Step.complete`'s `removeOccurrence`;
  - MultiInstance `leaveScope` ×2, Compensation `leaveScope` ×2 and `dropWithin`;
  - `Ctx.interruptInside`.

  Each of them needs the premise "no pending or batched signal names a target in the removed subtree". Only the producers of those signals can supply it.
- **Producers.** About 22 `write` producer sites, plus the `compensate`, `compensationReady`, `complete` and `cancel` producers, across 9 feature modules. Each needs the converse premise: no pending removal covers its target.
- **`raise`.** The removal footprint is Propagation's run-time catcher search, so it cannot be stated at queue time without a cross-feature frame.
- **Multi-Instance counter write.** `write run.scope counts` is safe against the depth-0 finish group key that removes `run.scope` only through the admission profile pairing: `cibLocals` is admitted only under `declarationDepthFirst`, where `finishOf?` is none. That is a profile fact, not a Step fact.

### Tool census

`node scripts/hub-census.ts --types Signal`, on the tree:

| Signal producer | fields | records | files |
|---|---|---|---|
| `write` | 6 | 6 | 5 |
| `compensate` | 13 | 10 | 7 |
| `compensationReady` | 4 | 4 | 3 |
| `complete` | 30 | 17 | 14 |
| `cancel` | 12 | 7 | 6 |
| `raise` | 13 | 11 | 8 |
| `signal` | 85 | 17 | 13 |

The census classes the State removal producers `review`: `cancelOccurrence`, `clearInside`, `leaveScope`, `removeOccurrence` and `withdrawOccurrence`. Removal call lines in executable code number about 40, across 13 modules.

A `QueueTargets` premise on each remover's operations-record field puts premises on other features' producing fields, so it is H8.

### Census of what was committed

`node scripts/hub-census.ts --base b1d637487099fd2c5862097934ec079e6bc859f5`, verbatim summary:

`hub-census: 8 types with new strict (i) consumers outside their owner family, 0 new obligation fields, 1 vacuity facts changed, 0 producers with changed fan-in, 0 State producers added, removed or reclassified, 0 types with a changed shape, 0 retyped record fields, 0 law theorems with changed premises`

- The 8 consumers are the new proof module, in the Proofs/Step group.
- The vacuity change is `Laws.State.Committed.issued`: ambiguous (name-shared) uses rose from 98 to 99, and discharge uses stayed at 2.

No hub. Full output: `a2/review-c/qo-census-2.txt`.

## What was proved

All new theorems are in `Kernel/Proofs/Step/Targets.lean`. It is a new module along the owned contract "the targets a guard reads stand" and is feature-free: its build is 212 jobs, and it sits in no feature cone. Three body laws were added beside it:

- `Laws.Step.requireScope_of_stands` (`Laws/Step/Stale.lean`);
- `Laws.Step.beginWork_scopes` and `Laws.Step.occurWork_scopes` (`Laws/Step.lean`, which is already under guard-exception(10)).

Row 95, `begin-into-missing-scope`, has every caller of `requireScope`:

| Caller | Theorem | Source of the fact |
|---|---|---|
| queued begin, signal or deferred token | `queuedBegin_requireScope` | `scopesIssued`, then `scope_of_fresh` |
| queued `occur` | `queuedOccur_requireScope` | `Former.PlacedLane.issued`, under the placement lane's model premise `ReferencesPlaced` (this avoids a `QueueSound.occurs` shape change) |
| `takeFlow` | `flowToken_requireScope` | `Owned.tokenScopes` |
| `arrive`'s job and begin after the take | `tookTo_requireScope` | `HookContract.take` / `evaluateTaken` frames |
| `openRootStart` | `root_requireScope` | `Rooted` |
| the root start's begin | `rootBegin_requireScope` | `rootOpened_keeps` and `openInstance_keeps` |

None of these is composed into `signalWork`'s run; precedent is row 127.

Row 76, `queued-work-occurrence-gone` at `Step.complete`, has both callers:

- `Laws.Step.occurrence_of_present`, which already existed, covers `Signal.complete`.
- `occur_reserved` covers `Signal.occur`: past `requireScope`, the reservation's key was never issued (`Reserves.fresh`), so `occurrence?` finds it.

## Measured hours per item

Times are wall clock by `date`, with the stop excluded.

| Item | Register price | Measured | Ratio (price / measured) |
|---|---|---|---|
| Design, hand census, stop of `queued-work-scope-gone` (rows 96 and 97) | 8–16 h (to prove) | about 10 min to reach the hub verdict; nothing built | n/a: stopped at the hub |
| `begin-into-missing-scope` (row 95) | 1–2 h | about 8 min: 11:39:33–11:43:54, 11:49:10–11:50:25, and 2 min of guard 9/15/decide fixes to the module | about 8–15× |
| `queued-work-occurrence-gone` at `Step.complete` (row 76) | 0.5–1 h | about 1 min (11:51:49–11:52:33) | about 30–60× |
| `raise-from-missing-scope` and `boundary-scope-gone` at Propagation (rows 201 and 203) | 4–8 h | not attempted: same order fact, hub | n/a |
| #393 analysis and probes | not priced | about 10 min | n/a |
| Gates and commit | not priced | about 6 min | n/a |

The two proved rows together were priced at 1.5–3 h and took about 9 min of proof, or about 15 min with their share of gates and commit. The ratio is about **6–12×** with gates, and about 10–20× for proof alone. That agrees with the earlier C-stage readings: R-06 about 9× high, and R-24 at 8–12 h against about 35 min.

## Projection for the remaining S rows

65 S rows remain (67 at the base). This split is a keyword triage of each row's proof-need text, so it is rough:

| Class | Rows | Register price | Projection |
|---|---|---|---|
| compose existing facts | 51 | 56–108 h | **about 5–18 h**, central about 8 h. Confidence low: n = 2, both from the cheapest sub-class ("facts exist but are not composed"), while the bucket also holds rows that need a fresh lemma |
| new invariant clause (shape change, H18 fan-in) | 6 | 17–33 h | **unmeasured**; this calibration does not transfer, because each one adds a `WellFormed` field with its fill fan-in |
| frame-stands | 3 | 24–42 h, one shared fact counted 3× | not priced: R-49's remainder, after K5b |
| queue order | 5 | 20–40 h; two facts, queue order and the raise origin, counted 5× | not priced: hub (above) |

S-C is not representative of S as a whole. It mixes the cheapest class (2 rows, proved) with the hub class (4 rows, stopped). The measured ratio transfers only to the compose class.

## #393: does the order hold for every complete run under K5b's schedules?

### No as stated: the default-schedule queue order does not hold under `Schedule.choose` or `settleUnder`

- While no batch is draining, `enabledUnits` enables the head of every pending batch. So a later batch's removal can run before an earlier batch's work.
- While a batch drains, only its next signal is enabled, so within-batch FIFO survives.
- Tokens and idle checks still wait for an empty signal queue.
- The FIFO argument of #121 and #151 (`Step/Stale.lean`) rests on `firstBreadth`, so it covers the default schedule only.

### `ClosureAgrees` would be falsified by such an overtaking only on an admitted program

The draft `spike/k5b-final` was read only, never built (`EqualFinal.lean`).

- `ClosureAgrees` has no `Refused` escape: if one complete run commits, every complete run commits.
- Its premise is `Admitted`, from which `Laws.Flow.Apart` follows. Under `Apart`, two `Concurrent` units neither remove a region holding the other's work nor act on it. Admission enforces this with `flow.concurrentInterference`.

### Probes

Two scratch BPMN models in `a2/review-c/qo-probe` try the witness. In both, one Signal broadcast fires nested interrupting boundaries, so that the outer region's cancel can overtake the inner boundary's `cancel(Inner)`:

- `nested-interrupts.bpmn`: a parallel trigger branch;
- `self-nested.bpmn`: the throw inside the inner Sub-Process.

Each was run under the default schedule and `choose` with `first`, `last` and seeds 1–8. Both are refused at deployment, `unsupported flow.concurrentInterference`, on every schedule. So on admitted models the cross-batch race this needs is excluded by the model premise, not by queue order.

### What K5b needs, priced

1. **A cross-batch exclusion lemma.** On an `Admitted` program, no enabled unit's removal reaches a target (requires, acts, or a raise's origin scope) of work pending in another batch. It follows from three parts:
   - the provenance lemma (`Paired.paired_enabled`), which puts two pending batches in distinct units of one `Concurrent` case;
   - `Apart`'s non-interference for that pair;
   - removal-footprint soundness: the run-time removed region of `clearInside`, `leaveScope`, `removeOccurrence`, `cancelOccurrence` and `withdrawOccurrence` lies within the account's `withdraws`/`mayRemove`, and a queued signal's targets lie within the other unit's `exposed`/`uses`.

   This rides on KD2′'s planned footprint lemmas, which are per-hook declarations, so it is the non-hub route.

   Price: **10–25 h raw, unmeasured.** Calibrate it first on one remover (Propagation's cancel-catch `clearInside`) against one producer (`write`).
2. **An intra-unit case, to show impossible or ordered.** This is one unit holding two pending batches at once, the later one removing the earlier one's target, such as a run that queues a removal batch beside its own write batch. `Apart` does not cover it. Price: **2–6 h, unmeasured**, and possibly zero if the provenance ghost already shows a unit holds one batch at a time.
3. **Rows 96, 97, 201 and 203 move to P only through items 1 and 2.** The default-schedule route is the hub found here, so the register's 8–16 h plus 4–8 h is not a price for any buildable route.

### Option for the root

Restate `ClosureAgrees` with the `Refused` escape that `InputAgrees` already has. Then P6 no longer needs items 1 and 2. Only the register's P class does, and the rows can wait in S under an S-class guard. The cost is a weaker per-closure statement.

Recommendation: keep `ClosureAgrees` as drafted, and price item 1 into K5b. The weaker statement would let a schedule fail where the kernel's order commits, which the "kernel's order is one schedule" claim is meant to rule out.

## Gates run

| Gate | Result |
|---|---|
| `./scripts/lake.sh build Kernel.Proofs.Step.Targets` | exit 0, 212 jobs |
| guard 25 (`scripts/kernel-invariant-checks.test.ts`) | 3/3 pass |
| fast guard suite (`scripts/*.test.ts`) | 703/704 pass |
| `test:kernel` | 2535/2535 pass |
| `git diff --check` | clean |

The one fast-guard failure is G8 pairing history: "after main's merge base, a commit changes both halves of a paired module". It names 8 commits (`a19f7672`, `62241e80`, `a6ed91ec`, `167d709d`, `2a117c19`, `56b26e65`, `dae6c78b`), all ancestors of the base. This comes from the base history: `tracks-c` is measured against the owner's `main` `4e840ce52bdd18e6424667ead43b347e58279ca6`. It does not come from this change, which touches no paired module.

The brief's `git fetch … main:refs/remotes/origin/main` was rejected as non-fast-forward. The clone's tracking ref was updated with `+main`; this is local to the scratch clone.
