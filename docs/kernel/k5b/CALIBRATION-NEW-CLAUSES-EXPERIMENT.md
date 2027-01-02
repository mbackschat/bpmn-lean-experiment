# K5b calibration: rows that need a new invariant clause (2026-12-20)

Spike on `spike/k5b-new-clauses`, branched from `917f55cc046078598afffe3e3af5addeefc22194`, in the clone `<session scratch>/a2/lw`. The branch is pushed to `<session scratch>/archive.git`, which holds the same SHA.

## Result

| Row | Verdict | Measured | Register price | Ratio |
|---|---|---|---|---|
| `complete-without-element` | **Hub** (second form). The spike stopped the row and committed nothing. | 0.37 h until the stop | 2–4 h | n/a (not finished) |
| `compensation-exit-owner-missing` | **Hub-free.** Proved and moved to P in `b89095e621642a9a764fe1dd5e64765a5a073fbd`. | 0.43 h, all gates included | 3–6 h | 7–14× below the price |
| `listener-take-without-source` | Projected **hub** (H8 / second form) | — | 3–5 h | — |
| `~published-scope-owner-gone` | Projected **hub-free**. It needs no new clause. | — | 3–6 h (shared) | — |
| `~published-scope-unnamed` | Projected **hub** (H8): the fact holds only at commit and depends on the producers of the MI and Compensation slots. | — | 3–6 h (shared) | — |
| `~published-instance-not-begun` | Projected **hub** (H8): the same MI gap as row 1, through other features' removal frames. | — | 3–6 h (shared) | — |

**Timing.** The spike started at 12:12:02. Row 1 ran from 12:12:02 to 12:34:15. Row 2 ran from 12:34:27 to about 12:50. The session was cut at about 12:50: the last recorded stamp was 12:49:31, followed by about a minute of edits. Timing restarted at 12:52:59, and row 2 finished at 13:03:02 with its gates green and the archive pushed. The outage of about 3 minutes is excluded from the hours. Projection and report writing started at 13:03.

**Build cost.** Incremental narrow builds took 5–40 s each. The full dependent leaf set (16 targets, 386 jobs) took 4–15 s once its upstream modules were built.

## Row 1: `complete-without-element` (Step-local check, Kernel/Step.lean:97)

### Design

The design adds a WellFormed field `known : Known program s`.

- **Clause.** Every occurrence's element is `Laws.IL.Declared`, meaning `program.element?` finds it or it is a boundary. `Laws.IL.sourceType?_isSome` proves `Declared` is equivalent to `sourceType?.isSome`. Every pending reservation is also declared: a queued `Signal.occur`, a queued compensate that resumes by `.occur`, or a held run that resumes by `.occur`.
- **Discharges:**
  - **Begin:** a new premise `program.sourceType? request.element = some sourceType` on `Phases.begin`. This is Step-local; `begin_ok` already yields it.
  - **Reservations:** a `declared` premise on the State law lemmas `reserve`, `openSubscription`, `openJob`, `openInstanceJob` and `openInstanceAfterJob`. The Proofs callers discharge it from facts the feature ops records already carry: `BoundaryOf`, `PendingIn`, `declares`, `stagesInstances`, `standsHandler`, `TimesOut`, and an item's own occurrence.
  - **Commit:** `compact_known`, built from the rename lemmas.

### Where it stops

The Multi-Instance `asyncAfter` job is the stopping point. `State.openInstanceAfterJob` (State.lean:739) reserves an occurrence of `run.element`, and `Step.complete` later completes it through `startReserved`. That completion is the checked lookup. The WellFormed filler of `MultiInstanceOps.standAfter` (Proofs/Step.lean:365) has no fact that `run.element` is declared, and WellFormed holds no element fact for MI runs or scope entries. The fact exists only in MI's own invariant: `BeginsQueued.looped : ∀ run, ∃ loop, LoopOf program run.element loop` (Laws/MultiInstance/Rules.lean:222).

I tried three routes inside WellFormed. Each needs a premise on an MI producing field:

1. A clause over MI runs. This needs `MultiInstanceOps.runs` to carry `LoopOf next.element`, because `base` may be fresh.
2. A clause over scope entries. This needs `MultiInstanceOps.enter` to carry it; that field carries only `Anchored`, whose `Linked` is reflexive. It also needs `RunsOps.enter`, which carries only `RecordAnchor`.
3. A premise on `standAfter`.

Every route is "a fact that needs a premise on producing fields of other features" (ARCHITECTURE-SPEC hub census, the fact-keyed-on-producer form). So the row stopped as a hub.

### Hand census before the stop

I recorded no hub until the MI site. The pre-build census missed it: the hand pass listed the feature producers of pending reservations, but not MI's after-job reservation.

The census tool, run on the row-1 working tree (`nc-census-row1.txt`), reported:

```
hub-census: 1 types with new strict (i) consumers outside their owner family, 0 new obligation fields, 0 vacuity facts changed, 0 producers with changed fan-in, 0 State producers added, removed or reclassified, 2 types with a changed shape, 1 retyped record fields, 11 law theorems with changed premises
```

It did not see the MI gap: the gap shows only as a missing fact in a filler. Its "1 type with new strict consumers" is a name artifact. The new `Laws.IL.Declared` shares its short name with `Laws.Hooks.Declared`, so the tool moved 3 text uses between them. A delivery should rename the new one, for example to `Laws.IL.Sourced`.

### Measured

From 12:12:02 to 12:34:15, which is 0.37 h:

- 7.7 min on design and census reading;
- 11 min writing the clause and about 75% of its fills, in 31 files, +323/−66;
- 3 min tracing the MI gap.

The WIP is saved, not committed, at `<session scratch>/a2/review-c/nc-row1-known-wip.patch` (a copy is `nc-row1-known-wip.keep.patch`). The tree was reset to base before row 2.

### Projection: a hub-free variant to measure before adoption

This variant splits ownership:

- **WellFormed side.** `Known` covers every occurrence and pending reservation except those whose continuation is `.multiInstance _`.
- **MI side.** MI's own `BeginsQueued` gains a sibling of `continued`: an occurrence with continuation `.multiInstance body` has a declared element. MI's own producers fill it from `looped`. Other features' frames keep it because they add no `.multiInstance`-continuation occurrences, and removal keeps a ∀-clause.
- **P lemma.** It is composed at the MI-registered level.

Estimate: 2–3 h. The WellFormed part is about 0.5 h at the measured rate, with 75% done in 11 min. The MI part is unmeasured at 1.5–2.5 h. Its risk is an H8 frame premise if any non-MI producer can create a `.multiInstance` continuation; the cheapest check is a grep of reserve callers.

## Row 2: `compensation-exit-owner-missing` (Kernel/Feature/Compensation.lean:312), proved

### Design

The commit is `b89095e621642a9a764fe1dd5e64765a5a073fbd`.

- **Clause.** WellFormed gets a new field `exits : ExitsOwned s`, defined in Laws/State/Invariant.lean.
  - `ExitLevel s scope` means `ScopeIssued s scope` and every standing entry under `scope` has `occurrence.isSome`.
  - `ExitsOwned` says every queued `Signal.compensate scope … (some (.raise …))` names an `ExitLevel`, and so does every run whose resume is `.raise`.
  - `ExitsFrom s scope resume` abbreviates the per-resume form.
  - Two lemmas carry it: `transport` (entries standing or fresh-unissued, history grows, old or proven runs and signals) and `same`/`shrink`.
- **Producer: `State.failExit`.** `Proofs.Step.failExit_wellFormed` in Proofs/Step/Queue.lean, moved out of Proofs/Step.lean, discharges it. The proof uses only Propagation's existing `failScope` premise `exitOwner? level = some owner` and the key uniqueness of entries. **Propagation is unchanged.**
- **Queue to run.** `Phases.resumable` (Step-owned) is strengthened to also return `ExitLevel` of the erased-queue state; the WellFormed filler is `exitsFrom_erased`. `HookContract.compensate` (Step-owned, filled by Compensation) and `Proofs.Step.CompensationKeeps.compensate` gain the premise `ExitsFrom state scope resume`, which Step's own Keeps discharges from `Phases.resumable`. `Laws.Compensation.Stands` (Compensation-owned, "what WellFormed asks of every run") gains the `ExitsFrom` conjunct, and `compensate_keeps` passes it into the fresh run's `Stands`. The group run's conjunct is vacuous.
- **Commit.** `Laws.Step.compact_exits` relies on four facts:
  - no signal is queued at commit;
  - each run is an old one renamed (`compact_runs_of`, `renameResume_raises`);
  - each entry is an old one renamed, keeping its owner (`compact_scope_eq`);
  - `renameScope_apart` separates keys that rename alike.
- **P evidence.** Two theorems in Proofs/Compensation/Hooks.lean:
  - `Proofs.Compensation.exitOwner_found`: in a WellFormed state, a raise-resuming run's `exitOwner? run.scope` is some. It uses `RunsStanding`, `ExitsOwned.runs`, `scopeOwners`, `scopeOf?_of_mem` and `occurrence?_of_mem`.
  - `Proofs.Compensation.exitOwner?_ended`: `advance`'s `eraseRun` and its optional `.cancel` signal leave `exitOwner?` unchanged.

  These follow the row-127 precedent: they are not composed into `advance`'s intermediate states.
- **Other changes.** A 3-line `Laws.State.exitOwner?_def` was added to Laws/State.lean, the only module that opens `Kernel.State` bodies; it is already under `guard-exception(10)`. The register row is moved to P with those theorem names.

### Hand census (before code)

- No new case in any type.
- No new obligation field.
- The producer of a raise-resume compensate signal is only `failExit`, whose Propagation field already carries `exitOwner?`. No premise lands on another feature.
- The run producer is Compensation's own `RunsOps.store` through `Stands`.
- The carrier is Step's own `Phases.resumable` and its compensate hook field.
- No discharged-impossible fact becomes possible.

### Census tool after the commit (`ex-census-row2-final.txt`)

```
hub-census: 10 types with new strict (i) consumers outside their owner family, 0 new obligation fields, 2 vacuity facts changed, 2 producers with changed fan-in, 0 State producers added, removed or reclassified, 5 types with a changed shape, 3 retyped record fields, 5 law theorems with changed premises
```

Classification:

- **Types (10).** These are projection growth in proof modules plus the move of the `failScope` proof from Proofs/Step.lean to Proofs/Step/Queue.lean. The move accounts for `Counted`, `LeaveIssued`, `Resume`, `DecidedCatch` and `Occurrence` showing a new file and a gone file. No new match on a new case: **not a hub**.
- **Vacuity (2).**
  - `Committed.issued`: `ambiguous_uses` went from 99 to 100. This is an untyped name-shared `.issued` projection, which the brief excludes.
  - `allSignals` in the new `compact_exits`: this is a **new consumer** of the existing quiet-at-commit fact, with `vacuity_discharge_uses` 0. Nothing that was discharged as impossible is made possible. One more use does raise the price of ever relaxing quiet-at-commit by one site. I judged it **not a hub**; the coordinator should confirm.
- **Fan-in.** `raise` went from 13 to 16, gaining `ExitsOwned.queued`, `ExitsOwned.runs` and `BodyPhases.resumable`, all Step or State owned. `compensate` went from 13 to 14 (`ExitsOwned.queued`). No premise on another feature's producing field.
- **Retyped fields (3).** `BodyPhases.resumable`, `HookContract.compensate` and `CompensationKeeps.compensate`, all owned by Step or Compensation. Their fillers forward unchanged, or gained one binder (3 composite fillers in Proofs/Compensation/Registered.lean).
- **Shapes (5).** `WellFormed` gained `exits`, `Stands` changed body, plus the three retyped records.
- **Premises (5).** `signal_wellFormed`, `slots_wellFormed` and `queue_wellFormed` take defaulted premises, so most callers are unchanged. `compensate_keeps` and `compensate_fitted` have one caller each.

**Verdict: hub-free.**

### Structural cost found

Guard 6 limits a struct literal to 50 lines.

- Two WellFormed literals already sat at exactly 50 lines at base: `slots_wellFormed` and `compact_wellFormed`.
- Two more sat at 49: `signal_wellFormed` and the `bodyPhases` record.

So every new WellFormed field must be hoisted into a `have` and share a line with an existing field. I did that; `exits := exitsAfter, issuer := …` follows the file's existing pattern. This recurs for every future clause. It is not a hub, but it is a small fixed cost per clause and is worth a guard-6 note.

### Ceilings

- Proofs/Step.lean grew from 1197 to 1208 before the `failExit_wellFormed` move, and ended at 1172.
- Proofs/Step/Contract.lean went from 1199 to 1201 and was brought back to 1199 by the `ExitsFrom` abbreviation.
- Laws/Step/Contract.lean ended at 1197, Laws/Step/Keeps.lean at 1192, and Proofs/Compensation/Hooks.lean at 1190.

### Gates (all green on b89095e62)

- Narrow Lean builds of every leaf depending on `Kernel.Laws.State.Invariant`: 16 targets, 386 jobs, plus `Kernel.Proofs.Compensation.Hooks`.
- Guard 25: 3/3.
- Fast guard suite after the origin/main fetch: 704/704. The first run failed guard 6, fixed as above.
- `./scripts/pnpm.sh run test:kernel`: 2535/2535.
- `git diff --check`: clean.
- Guard 8: no executable Lean module and no TypeScript module was touched.

### Measured

0.43 h in total:

- 12:34:27–12:37:43: design and hand census.
- 12:37:43–12:49:18: clause, all fills and P lemmas green (11.6 min).
- 12:52:59–13:03:02: ceilings, guard 6, gates, commit and push.

Against the register's 3–6 h, that is 7–14× below the price, consistent with the compose class (6–12×).

## Projections for the other four rows

### `listener-take-without-source` (Feature/Listeners.lean:191)

- **Why it needs a premise.** `State.emit` takes `source : Option FlowSource`. Flow's `emit` ops field (Laws/Flow.lean:162) quantifies over any `source`, with no premise.
- **Clause.** "Every queued `Token.flow` carries some source" needs `source.isSome` on Flow's producing field. Flow's law can discharge it from `leaveSource`, and the after-job anchor's `released` from `ItemsSited`. But the fact serves Listeners' check, so it is a premise on another feature's producing field: **hub (second form, H8)**. The register already says so.
- **Alternative.** Making the token source non-optional is a type change on `Token.flow`, which consumers outside the owner match: first form, also a hub.
- **Price if the owner accepts the premise.** 1–2 h at the measured rate: a WellFormed token clause with about 25 fills, about 0.3 h at row-2's rate; the Flow premise with about 3 fillers; and the `leaveSource` and after-job `released` lemmas, which are unmeasured.

### `~published-scope-owner-gone` (Publish.lean:110)

- **Proof.** It fails only when `scope.occurrence = some id` and `occurrence? id = none`. `Owned.scopeOwners` and `occurrence?_of_mem` refute that, the same argument as `exitOwner_found`, over the committed WellFormed state. **No new clause and hub-free.**
- **Price.** About 0.2–0.3 h, a 10–15-line lemma.
- **Clause sharing.** It does **not** share the instance-hosting clause.

### `~published-scope-unnamed` (Publish.lean:110)

- **What must hold.** It fails when the element is some, the occurrence is none, `restoredIn?` is none and `instanceIndex?` is none. A clause would say: every entry with an element but no owner is a compensation context or a listed MI instance.
- **Why that is a hub.** `scopeName?`'s doc says an instance scope can stand before its run lists it, so the fact holds only at commit. Establishing it needs MI's `enter` and `runs` and Compensation's `RunsOps.enter` to tie the entry to the slot. That is **hub (H8)** unless it is restated as a commit-point fact proved at `compact_wellFormed` from the slot clauses, which is unmeasured.
- **Price.** 3–5 h unmeasured.

### `~published-instance-not-begun` (Publish.lean:126)

- **What must hold.** An active MI instance scope hosts a non-job occurrence of the body's element, or its after-job anchor continuing into the body. This is MI's own domain, like `BeginsQueued.continued`.
- **Why that is a hub.** A new MI-owned clause must survive other features removing occurrences from an instance scope while it stays listed: cancellation, interrupting clears, Terminate. That needs those features' frames to say the scope's instance list goes too. **Hub (H8)** unless the existing removal frames already drop the run with the scope (the `RunsStanding` analogue for MI); a grep should settle this before pricing.
- **Price.** 3–6 h unmeasured if it is not a hub.

## Unsettled

1. **Row 1.** The hub-free split variant (WellFormed minus `.multiInstance` continuations, plus an MI-owned clause) is a different design. It must be measured before adoption.
2. **Row 2's new `allSignals` consumer** in `compact_exits` is classified as not a hub; the coordinator should confirm the reading of "vacuity discharge change".
3. **Row 2's P evidence** is at WellFormed level, not composed into `advance`'s intermediate states, per the row-127 precedent. The register's "Tame intermediate-state carry" is not done.
4. **The census name artifact.** Row 1's `Laws.IL.Declared` collides with `Laws.Hooks.Declared` in the tool's text classification.
5. **Guard-6 headroom.** WellFormed literals are at the 50-line limit, so every future clause pays the hoist-and-pair cost.
