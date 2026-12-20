# K5b opening record

K5b proves settle agreement (P6): every schedule of a closure's units that settles commits the same state, journal and intents as the kernel's own order. [PLAN](../../PLAN.md#exact-resume-point) owns the plan and its budget; this record holds the working state an agent on any machine needs to resume K5b between PLAN's checkpoints: the decisions taken, the measured results, the branches and the next steps. Session scratch files are not retained; everything a resume needs is here or on a pushed branch.

## Status (2026-12-20)

The main proof campaign is blocked by three external reviews until the availability fix (B5), the statement corrections and the two costliest calibrations are done, then K5b is repriced by proof dependency for one owner-approved budget. The draft rebase is projected (unmeasured) at 14-30 h against PLAN's 4-10 h; the owner was told at once and approved no new figure until the repricing.

| Branch | Tip | Content | State |
|---|---|---|---|
| `tracks-c` | `2a379666b5e7337eb4aa5e7958292c43f9190d8d` | stack63: `compensation-exit-owner-missing` proved, guard 3 fix | green on all four hosted lanes |
| `docs/k5b-x-reclass` | `0e38321506e3a1f1402ee6966f0be63cf63e73a5` | two invariant checks reclassified S to X | on origin |
| `integrate/stack64` | `66801ce3a65bee5c804555154c63c78e45d8be69` | B1 fix, review rules, this record | evidence retaken by Verify run 50634328781 (`evidence/run-50634328781`) |
| `integrate/stack65` | `9eaaa4049362d4f599a74dc281694aaba7964353` | stack64, its evidence, the metered decision, the B2 fix | must not land before the B5 fix: `held-carried-offers` is reachable (class R) on admitted mixed-option programs |
| `docs/k5b-review3` | this record's branch | the third review's findings and decisions | lands with the B5 fix |
| `spike/k5b-final` | `6248bceee` | the K5b proof draft, about 334 commits behind | pushed for resume; port or restate per the repricing |

## External review findings

| ID | Finding | Verdict | State |
|---|---|---|---|
| B1 | `settle` refused `closure-bound` before checking for a remaining unit: an off-by-one, and a false draft `CapacityStop` | confirmed | fixed in `11a44de3b` (closure units after the input's micro-step, capacity spent only in front of a unit); tail witness pair re-cut, evidence retake running |
| B2 | an Error catch's variables were offered to Conditional subscriptions before the interrupt removed them | confirmed by the CIB oracle, see [the oracle report](ERROR-CATCH-ORDER-ORACLE-EXPERIMENT.md) | fixed in `f2de93116` (stack65): `State.carryUnoffered` hands the micro-step's unoffered writes to an interrupting Event Sub-Process, an interrupting non-`asyncBefore` boundary and a raising Activity's own boundary (found by probing); register CIB-EXT-0028 widened; seven witness scenarios in `scenarios/open-rows/error-catch-conditional-order/` await their hosted CIB retake |
| M6 | the B2 prototype dropped carried notifications when the catcher holds (admitted under `localValues=outputSet`) | confirmed | fixed in `f2de93116`: `flow.heldFrame` also refuses a raise-catching Event Sub-Process that may hold, and `Step.scopeEntry` fails closed (`held-carried-offers`, class S) if a holding entry still carries offers; both CIB catalog profiles select `activityLocals`, so no CIB-profile model loses admission |
| B3 | the inventory's failure-record contradiction (D1) | accepted: `continuationFailure=.incident` is unclaimed by `orderInvariant` (`Kernel/Admission/Profile.lean`), so `standards_of_admit` excludes it | D1 withdrawn; literal `SameCommit` stays |
| B4 | the revised `CapacityStop` cannot name joins or the root completion (`Enabled` has signal, token and idle only), the log counts the input, a join round hides intermediate exhaustion, work needs the execution prefix | accepted | metered relation designed before any calibration against it |
| M1 | cross-batch preservation needs every pending descendant and hidden tail, not the exposed heads | accepted; its calibrated strategy is refuted by B8 and B9 and must be repriced | calibration on an admitted witness with removal, queued descendant and regrouped signal, building the real `StartHolds`, `Unordered` and exposure evidence (`Kernel/Proofs/Concurrency/Paired.lean`, `Bridge.lean`) |
| M2 | the draft's `Attempt` over-approximates executable inputs | accepted | define `Attempt` from a pre-settlement `openWith` factored out of `stepWith` (unmeasured 2-4 h) |
| B5 | `instanceItems` exempts an ancestor loop's item from `holdsInput`, so `mayHold` answers false for a catcher whose Data Input Association reads it, though a command may delete the item (`removeVariables`); the exemption settles only whether a later write can release the hold. Reproduced on 8 of 8 admitted variants (Error and Escalation, both bindings, both loop modes, `undeclaredWrite=refused`): `held-carried-offers` fires; under `activityLocals` the kernel commits a held, begun, framed Event Sub-Process with no local scope, falsifying R-49's frame-presence premise. No catalog profile admits it (24 variants per profile, root probe): both CIB profiles select `atInstanceRoot` and `flow.heldFrame` refuses, and `bpmn-2.0.2` selects `refused` but refuses on `profile.interruptedScopeEnd.terminated` and neither carries nor frames; the fix is still required, as admission is a property of the option set | confirmed by root reproduction on stack65 | split the availability analysis: whether an occurrence may enter the held state (conservative: a deletable ancestor item is a possible missing input) and which writes may release it; probe every consumer of `mayHold` and `holdsInput`; rerun frame presence against the deletion witness |
| B6 | the release side of the exemption is unsound too: an Event Sub-Process's delivery locals (`deliveryVariables=installs`, rule `.own`, which `undeclaredWrite` does not restrict) restore a deleted item and release a held sibling while `mayHold` is false; script `setLocal`, an unframed Service Task's result and an external worker's technical-failure locals restore it on the sole path | confirmed by root reproduction (both loop modes, with controls); outside `orderInvariant` (`deliveryVariables=installs` is unclaimed) | the exemption is removed from both analyses; release precision returns only where a proof shows no eligible write can queue a release, never through a list of trusted writers |
| B7 | an instance can lose its own item before its own Data Input Association runs: under `loopReferences` with the loop's `asyncBefore`, a variable command addressing the staged instance deletes `item`, and the job begins a held instance with no local scope (no catcher needed) | confirmed by root reproduction (both modes; `atInstanceRoot` with `activityLocals` refuses it) | the entry analysis covers the element's own instance items; the own-item read restriction that `Admission/Data.lean` checks only under JUEL is reported separately |
| M9 | consumer classification: `heldFrame` asks entry; `heldBeside`, `holdsAlone` and `holdsWriter` (`Concurrency.lean:345,547,558`) ask whether an instance's input may hold; the closure walk, `walkChecked` and the owned-wake check ask potential release, which must cover empty releases; the laws (`Laws/Flow/Walk.lean`, `Laws/Flow/Concurrent.lean`, `Laws/Admission/Flow/Closure.lean`, `Laws/Admission/Flow/Concurrency.lean`) change with the definitions before the diamond is built on them | accepted | in the B5 fix's scope |
| M10 | `equal_length` plus "extends to a complete run" is too weak: a fuel stop is already a complete `MRuns` | accepted | `RunBounded` stays the calibration target; the weaker route needs genuine prefix progress (a strict, charged extension of the stopped prefix to an unmetered complete execution, compared by length) |
| M11 | stack65's retake failed on six unlisted evidence disagreements | causes verified by running admission on each scenario: four `job.asynchronous.scopeOutflows`, `listener.task.profile`, `listener.task.script`, all documented refusals | ledger entries in `0ce2406e8` under CIB-EXT-0027 and CIB-LIM-0178 |
| B8 | the kernel's default schedule is outside the closure relation: on overlapping compensation joins (the R2 topology of `compensation-readiness-schedules.test.ts`) `firstBreadth` picks a newly queued `compensationReady` while `enabledUnits` forces the running batch's `begin`, so `Picks.signal` fails; at `closureWork` 69 and 70 the kernel stops on `closure-bound` while both relation schedules commit (14 units), so the existential `CapacityStop` has no witness and `KernelScheduled` is false; the proposed own-batch group root makes a root and its children share a batch, a second failure | confirmed by root reproduction (declaration orders Y,Z,W and Z,Y,W) | scheduling contract decided: production's breadth order stays (changing it would be an observable capacity change made to fit a proof model) and the relation is corrected to admit the kernel's actual picks, including mid-batch readiness and group roots as singleton work with a precise rule for the rest of their batch; the corrected relation must pass the B8 witness and prove `PicksAlong`; the group-root change is withdrawn |
| B9 | the one-action diamond fails without group roots: after a Parallel split into a task with a true non-interrupting Conditional boundary and a plain task, signal priority forces `fire` and `occur` before the other token, so the two choices do not rejoin in one action each; and a batch of n signals charges n fuel while the abstract path counts one edge | confirmed by root reproduction | the calibration's fuel conclusion and its 2-5 h price are withdrawn; next is a weighted exchange that preserves charged length, covering forced signal work, a pending join round, a fuel stop or failure inside a batch, root completion and a terminating success; `RunBounded` stays the target; cost unmeasured |
| M12 | fresh finishes share an ordinal family keyed without the element (`State/Issue.lean`), so freshness does not show that competing finishes keep their identities after a swap | accepted | calibrate that concurrently allocatable finishes have distinct key families or that their allocations commute, with no premise on unrelated producers |
| M13 | the own-item read restriction under `loopReferences` is enforced for plain variables only under JUEL | accepted, with CIB source | enforce the selected restriction under every evaluator by the names an expression reads, keeping evaluator semantics for permitted reads and Call input copies separate; check `multiInstance.outflowReadsInstance` with a witness |
| M14 | admitting production picks must not admit policy switching mid-closure, which adds interleavings nothing requires | accepted | the claimed schedule domain is the existing arbitrary-choice domain plus the kernel's complete default schedule, the policy fixed for the closure; a broader mixed relation is a strengthening needing its own justification |
| M15 | after a group root, production recomputes global breadth | accepted | a group root is singleton work, after which the next signal is the global breadth minimum (as `firstBreadth` recomputes); the relation distinguishes the interrupted batch from the root's issuer's batch |
| M16 | `Laws/Step/Waiting.lean`'s `Shape` and `enabled_write` rely on a draining batch enabling only its own next signal (root-verified in source), which an interrupting readiness root breaks | accepted | the correction is tested against `Shape`, `enabled_write` and `Pending` and hub-censused before adoption; a scheduling-level argument is preferred, and an obligation on compensation or Multi-Instance producers stops it as a hub |
| M17 | a join round is not a token's forced work: joins park on arrival under `orderInvariant` (`parksOnly`, root-verified) and fire as a round at quiescence | accepted | the weighted exchange keeps join rounds a separate phase (one per fired slot, retaining the outstanding suffix), charges a token with only the signal work it forces, and assumes the canonical round order, `Schedule.choose`'s join permutation staying outside the claim |
| M7 | uniform fuel exhaustion left outside acceptance contradicts PLAN's K5b row (only the state-size work measure is exempt; the step bound is not) | accepted | decision 3 reversed: `RunBounded`, or the weaker result that where one schedule commits within fuel F no schedule stops on fuel at F, is in acceptance and priced with the cross-batch diamond |
| M8 | the catch-order fix's third site is justified; non-interrupting catchers stay unverified against CIB | accepted | no equivalence is claimed for non-interrupting catchers until a separating oracle witness exists; non-interrupting Escalation Event Sub-Process and boundary witnesses join the next evidence retake |
| M3 | frame presence unproved | accepted | calibrate one frame-presence result before `HookSound` fills; X if it needs foreign premises |
| M4 | hub verdicts (a)-(d) agreed; `queue_wellFormed`'s `exits` default elaborates at callers | accepted | move the obligation into the owning queueability contract |
| M5 | price unreliable for missing invariants | accepted | reprice by proof dependency, comparing porting the draft with restating on the base |

Why our own reviews missed these, and the countermeasures now in [CLAUDE.md](../../../CLAUDE.md) and the [engineering policy](../ENGINEERING-POLICY.md#reviews): [review misses](REVIEW-MISSES-LEDGER.md).

## Statement decisions

These constrain K5b's statements beside the [register's constraints](../CONFORMANCE-RISK-REGISTER.md#constraints-on-k5bs-statements); the full statement table is the [rebase inventory](REBASE-INVENTORY-LEDGER.md).

| ID | Decision |
|---|---|
| D1 | Withdrawn. `SameCommit` stays literal; the failure-record difference is an admission-premise discharge (`standards_of_admit` gives `continuationFailure=.rolledBack`). The record is observable through the host's open-wait view (`Kernel/Run.lean`). |
| D2 | Designed and elaborated in the [metered capacity decision](METERED-CAPACITY-DECISION.md) (branch `spike/k5b-metered`). `CapacityStop` is a metered refinement of the closure relation carrying remaining fuel and work, the active signal batch, the outstanding join-round suffix and the actual execution prefix; its next action is an enabled unit, a join firing or the root completion; capacity is checked once such an action exists; `RunLog` counts the input unit, so the count subtracts it; erasure to the unmetered relation and the equal-length result are separate lemmas. The work stop is existential (the work charge is schedule-dependent); uniform fuel exhaustion is in acceptance (M7). |
| D3 | `KernelScheduled` covers the kernel's own settler; `Schedule.choose`'s join permutation is outside the claim, its commutation bridge priced debt (3-6 h). |
| D4 | `ClosureAgrees` stays strict, with no `Refused` escape; the cross-batch exclusion lemma is paid. |
| D5 | Adopt draft commit `a58231d4a` (`TokenTaken` quiet only under `.settle`) after rechecking its 8 `TakenFlow` consumers, keeping auxiliary `.free` reasoning apart from executable scheduling. |
| D6 | The witness modules (`EqualWitness`, `EqualFanWitness`, `EqualSeatWitness`) move out of the library, stay executable and are checked for non-vacuity. |
| D7 | Derive a dedicated signal placement view at `signalWork`'s owner; `SignalWork.scopes` does not serve raise, fire and release, and stale-target semantics stay unchanged. |
| D8 | Generalise the unit lemmas over the actual offer fold and selected listener lists, including the corrected B2 handoff, instead of carrying the draft's `Unoffered` restriction. |

## Calibrations

| Report | Result |
|---|---|
| [Queue order](CALIBRATION-QUEUE-ORDER-EXPERIMENT.md) | Rows 95 and 76 proved (stack62); the queue-order invariant is a hub (removers would need producers' premises), stopped; compose-existing-fact rows run 6-12 times below register price |
| [New clauses](CALIBRATION-NEW-CLAUSES-EXPERIMENT.md) | `compensation-exit-owner-missing` proved at 0.43 h against 3-6 h (stack63); `complete-without-element` a hub |
| [Cross-batch](CALIBRATION-CROSS-BATCH-EXPERIMENT.md) | Withdrawn as a price and a strategy (B8, B9): its probes found no counterexample and `apart'_batched` and `tail_apart` stand on `spike/k5b-cross-batch`, but its one-action diamond, its group-root fix and its prices (fuel 2-5 h, total 11.5-25.5 h) do not hold; see its correction note |
| [Split clause](CALIBRATION-SPLIT-CLAUSE-EXPERIMENT.md) | The split design is not hub-free (Subscriptions' `scheduleDelivery` needs a premise); `complete-without-element` and `~published-instance-not-begun` reclassified X |

## Next steps, in order

1. Fix B5, B6 and B7: remove the loop-item exemption from entry and release, include own-instance inputs, reclassify the consumers (M9) and their laws, check every runtime release candidate (including empty ones) against the static release analysis, measure the admission loss per catalog profile and under `orderInvariant`, add the deletion regressions and their controls, restore `held-carried-offers` to class S.
2. Land stack64, stack65 and the B5 fix together once the B2 and B5 witnesses' CIB evidence is retaken, then rerun the four lanes.
3. D2's metered relation is designed and elaborated ([decision](METERED-CAPACITY-DECISION.md)); left to land: `Laws.Step.settle_eq`, `journal_count` (1-4 h unmeasured) and the port to house style.
4. Correct the closure relation to admit the kernel's actual picks (B8 scheduling contract, under M14-M16: the arbitrary-choice domain plus the default schedule with the policy fixed per closure, group roots as singleton work followed by global breadth, tested against `Shape`, `enabled_write` and `Pending` with a hub census), passing the B8 capacity witness and proving `PicksAlong`; then calibrate a weighted, charged-length-preserving exchange against B9 and the B8 witness, the finish ordinal allocations (M12), and the begin unit restated over R-69's stage order; reprice M1 only after these.
5. Calibrate frame presence (M3) against the B5 deletion witness.
6. Reprice K5b by proof dependency, comparing porting `spike/k5b-final` with restating on the base, and bring one budget to the owner.
7. Port or restate, then the proof campaign.

## Open work outside the K5b path

| Item | When |
|---|---|
| Real job wait for asynchronous effect hosts | after K5b |
| Move the host's population evaluation into the kernel (host-interface tier 2) | after K5b |
| Move the pnpm pin to 12.29.0 | on or after 2026-12-24 |
| Fix the 100 ms lease timing races in the PostgreSQL recovery tests | after K5b |
| Placement design E; first prove no W cure touches a K5b contract | after K5b |
| Prove a called process's start placement and admit its asyncBefore (`job.asynchronous.calledStart`) | after K5b |
| Settle the listener remainder before admitting execution listeners (stage G) | stage G |
| Build stages A3 (with S21), H1 and H3 | after K5b |
| Fix guard 6's nine `Laws` definitions defined by feature bodies and enforce the clause with a role test | after K5b |
| Stop differential tests from rebuilding `kernelRun` silently (`prepareNativeLeanDriver`) | open |
| Split the files at their line ceiling along an owned contract before their next edit (`Laws/Work.lean`, `Proofs/Step/Contract.lean`, `Laws/State/Rename.lean`, `scripts/kernel-effects.lean`, `packages/kernel/src/step.ts`) | before their next edit |
| Owner decision: guard 18's budgets over `Laws` and `Proofs` (recommendation: measured counts, no headroom) | owner |
| R-49 remainder: prove frame-stands, retire the frame-gone checks and the read-only debt | after K5b |
| Guard audit tier 2: the remaining partial guard clauses | after K5b's calibration |
| Move `queue_wellFormed`'s `exits` default into the owning queueability contract (M4) | before further resume extensions |
| Narrow `flow.heldFrame`'s carry clause to catchers that can receive carried offers: it now also refuses a non-interrupting raise-catching Event Sub-Process that may hold under the standards profile, possibly a model without the defect | off the K5b path |
| Property-based test over small generated models, admitted option mixes and generated command sequences that invalidate earlier facts (delete a loop item before a dependent catcher, remove a subscription's host before a pending notification, withdraw a held occurrence before a releasing write, a join round with one unit of fuel left); the notification property is stated over eligible dispatches, allowing legitimate cancellation and refusal | price by calibration first |
