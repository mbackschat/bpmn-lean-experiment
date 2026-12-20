# K5b rebase inventory: draft `6248bceee` (base `f2a597744`) onto `0e3832150`

Read-only analysis, 2026-12-20. Draft tree: `<session scratch>/k5bw/Kernel` (byte-identical to `refs/scratch/k5b-final`). Base tree: `<session scratch>/a2/run-owner` at `0e3832150`. "D:" is a draft file:line and "B:" is a base file:line. Classes: **(a)** ports mechanically, **(b)** needs new proof obligations (named), **(c)** contradicts the base. Nothing here was built. Every hour figure is raw and **unmeasured**.

Supporting files:
- `<session scratch>/a2/review-c/inv-mergetree.txt`: the `git merge-tree` conflicts.
- `<session scratch>/a2/review-c/inv-hooks-old.txt` and `inv-hooks-new.txt`: the `Hooks` field lists of the draft base and of the base.
- `<session scratch>/a2/inv-scripts/imports.py`: the guard 5 and 15 scan.

## 1. Edit classes landed since `f2a597744` and what each breaks

| Edit class (base commit or locus) | What the draft assumed | Effect on the draft |
|---|---|---|
| Instance-start unit (`1a2a87b3e`; B:`Kernel/Step/Begin.lean:196` `openInstance`, `:207` `startEntry`; B:`Kernel/Step/Root.lean:30` `beginRoot`) | The start input ran `beginRoot` with no root listeners or root evaluation. | `Attempt`'s start arm, `stepWith`'s start arm and every start-unit proof gain `processListen .start` and `evaluateRoot` inside the input transition. **(b)**: `HookSound.processListen`/`evaluateRoot` clauses, and the start unit's footprint covers the root's listener writes. |
| Carried catcher offer (`41ef5184f`; B:`Kernel/Step/Begin.lean:81` `offerCaught`; `Hooks.raise` now returns `State × Bool`, B:`Kernel/Hooks.lean:759`; `Step.signalWork .raise` calls `written origin.offers` unless the offer was carried) | `raise : … → Except Failure State`; a raise offered nothing. | `HookSound.raise`'s `asStep` (D:`EqualSound.lean:195`) is ill-typed **(a)**. Its footprint must cover `written origin.offers` **(b)**. `ScopeEntry`/`BeginRequest.offers` feed `scopeEntry` **(b)**: the begin unit's read set includes the carried writes. |
| R-69 begin pipeline order (B:`Kernel/Step/Begin.lean:136` `afterEntry`: `openStage` → `timers` → `hooks.listen` → `evaluateBegun (carried ++ heard.writes)` → `behave` only if still standing) | `afterEntry` = `next.behave (← next.timers state)` when nothing was opened. | Every unfolding of the old `afterEntry`/`runStages` is false on base without a listen-silence premise. D:`EqualTerminate.lean:311`, D:`EqualThrow.lean:253` and D:`EqualWaking.lean:262` are **(b)**: restate them over R-69's stages, generic over the listener list (register). `Laws.Step.begin_catch` is **(c)** (see §2). |
| Take listeners (B:`Kernel/Step.lean:239` `arrive` → B:`Kernel/Step/Begin.lean:91` `takeFlow`; `Token.flow` gains `source : Option FlowSource`) | `moveToken (.flow flow scope)` = begin/absorb/conclude directly. | `.flow` has 3 arguments everywhere **(a)**. `Laws.Step.moveToken_begins` is **(c)**. The arrival unit's footprint gains the take listeners **(b)**. |
| End and process listeners (`conclude`, B:`Kernel/Step.lean:204`: `hooks.cancelled` before `journalDraft`, then `processEnd` (`processListen` at the root), then `written`; `listenEnd` B:`Kernel/Step/Begin.lean:69`; `State.endRaised`) | `conclude` = cancelled/journal/written with no listener stage. | Every proof that unfolds `conclude` (D:`EqualCatch.lean:95` `conclude_written`, the `*_settled`/`*_confined` lemmas) is **(b)**: it covers the `processEnd` stage and the `cancelled`-before-journal order. |
| `ReadsKept` conjuncts, `ArmFrame.reads`, `Reserves.clock` (B:`Kernel/Laws/Step/Contract.lean` `openBegun`/`openTimers`/`evaluateBegun` `∧ ReadsKept`) | `HookContract` without them. | `seatsFrom_contract` (D:`EqualKept.lean:121`) supplies them **(a)** when it is built from base `registered_contract_of` (B:`Kernel/Proofs/Step/Contract.lean:732`). Draft code consumes none of them, so they are upkeep only. |
| `SearchHooks.callOutputs` `root ∈ state.scopes` premise | Absent. | The draft never names `callOutputs`/`SearchHooks` (grep of D:`Proofs/Concurrency`). It enters only through `HookSound.complete`/`writeOutputs` fills. **(a)** for the statements; it is a premise to discharge in the Call-completion unit's fill **(b)**: the root stands where the unit runs, which `Rested`/`WellFormed` gives. |
| `WellFormed.exits`/`ExitsFrom` (`compensate`/`resumable` gain `ExitLevel`/`ExitsFrom`, B:`Kernel/Laws/Step/Contract.lean:1043`) | No exit levels. | Binders in `seatsFrom_*` fills **(a)**; `SeatsFrom`'s `WellFormed` conjunct carries the new field **(a)**. |
| Frame checks (`f8471e7de`; B:`Kernel/Hooks.lean:385` `Ctx.requireFrame`, S check `own-frame-gone`; B:`:370` `Ctx.frameWrite`) | Writes from a missing frame silently went to the enclosing scope occurrence. | New `.invariant` failure sites in the decision, submission, effect, raise and mapped-Error paths. **(b)**: each is a `HookWitness.failsAt` obligation. Its condition reads `program` (schedule-invariant) and `localScope? occurrence`, which lies in the occurrence's own seat, so the obligation is local (§5). |
| Unspecified-Message refusal (`5a8ba93fd`; B:`Kernel/Feature/Subscriptions/Delivery.lean:37`) | Delivery installed variables. | An input-side refusal before any closure **(a)**: `.unsupported` is `Refused`, and the closure is never reached. |
| `jobRun`/`effectContinuation` carry the failure (B:`Kernel/Step/Jobs.lean:57,69,95`; `setJobRetries` takes `Option FailedRun`) | `fail : Unit → Outcome` ignored the failure. | `InputAgrees`/`SameCommit` is **(c)** (§2). `stepWith` re-transcription **(a)**. |
| `Halt` (B:`Kernel/State/Failure.lean:47`; `microStep` maps errors through `locate`) | `Failure` flat. | `Refused` keeps its match-pattern abbrevs **(a)**. A `located` failure wraps only `rolledBack` and model failures, never `.invariant`/`.unsupported`/`.request`. Every proof that cases on a micro-step's failure needs the `locate` step **(a)**, mechanical. |
| `Hooks` (B:`Kernel/Hooks.lean:653`) | 37-clause `HookSound` over the old fields. | `arriveStart` drops the trigger, `evaluateBegun` takes `List WriteEvent`, `writeOutputs` takes a `Writer`, `removeVariables` takes a `WriteSource`: **(a)**. New `listen`, `take`, `processListen`, `evaluateTaken`, `evaluateRoot` need clauses **(b)**. `updateUserTask` and `setJobRetries` are input-only: add them to `HookSound`'s exclusion list **(a)**. |
| `State` (fields `transients`, `interrupted`, `endRaised`) | Absent. | D:`EqualLocal.lean:26` `Cell` has no cell for them. **(b)**: add `transient (scope,name)`, `interrupted scope` and `endRaised id` cells (or fold them into `.scope`/`.record`, whose lifetimes they share: "dropped with the scope occurrence/occurrence") and extend `Cell.Agree` and every footprint. `transients` is emptied at commit (B:`Kernel/State.lean:571`), so it joins `runningOf`'s per-input parts or its own cell. |
| `Signal` (B:`Kernel/State/Signal.lean:79`: `.occur` has 6 arguments with `offers`, `.complete` takes `Outputs`, `.remove` has 3) | Old arities. | Every `Signal` pattern **(a)**. `Outputs` is guarded and owned by `Kernel.Step.Outputs`, so a proof may not match it (guard 1). |
| IL | — | No IL change met in the draft's statements. The draft's `IL`/`IL/Reads`/`Flow/Walk` Laws edits were not inspected line by line. |
| `Laws.Step` (`RunsTransition` gains `jobFailure … element code` (B:`Kernel/Laws/Step/Ran.lean:143`); `StartRan` uses `admittedStartsFired`; `HookContract.startsFired` dropped (`7dcfc4ed0`); `PipelinePhases.startReserved` takes `CompletionFrom` (B:`Kernel/Laws/Step/Contract.lean:1202`); `BeginOrigin` uses `TakenFlow`; `Rested` moved to B:`Kernel/Laws/Step/Settled.lean:553`) | Old forms. | **(a)**, except the `TakenFlow` interplay with `a58231d4a` (§2, **(b)**). |
| Module moves (`Kernel.Feature.Work.Submission`, `a0e413ee4`; `Kernel.Proofs.Concurrency.Fans` merged into `Paired.lean`, `a3540f454`) | Old module names. | Import renames **(a)**. |
| Admission/TS (`d2083508e` = B `b79002967`; `5359f2393` = B `54604bff3`) | Draft copies. | Drop the draft's versions and keep the base's. This explains every admission and TS conflict in `inv-mergetree.txt`. |

## 2. Draft statements K5b depends on

| Statement | Draft | Base | Class | Obligation or reason |
|---|---|---|---|---|
| `Committed` | D:`Proofs/Concurrency.lean:185` | B:`Kernel/Proofs/Concurrency.lean:185` (unchanged) | **(c)** vs register | Program-fixed (`Committed hooks program`). The register requires before-state invariants with transport obligations. Superseded by `EqualFinal`'s `good`; delete it with `SettleRuns`. |
| `OpensAttempt` | D:`Proofs/Concurrency.lean:218` | B:`:218` | **(c)** vs register | Uses `Committed hooks program`. Replaced by `Attempt`. |
| `CommitsAgree` / `FailureSideAgrees` / `SchedulesAgree` / `SettleRuns` | D:`:263`/`:289`/`:320`/`~:302` (with the draft's added `admitted` parameter) | B:`:263`/`:289`/`:316`/`:303` | **(c)** vs register | Program-fixed through `OpensAttempt`. The draft already supersedes them with `ClosureAgrees`/`InputAgrees`/`KernelScheduled`. Remove them from base in the same commit and repoint PLAN/registers. |
| `Admitted` | D:`Proofs/Concurrency/EqualFinal.lean:27` | no counterpart | (a) | — |
| `Attempt` | D:`EqualFinal.lean:33-48` | depends on B:`Kernel/Step.lean:593` `step`, B:`Kernel/Laws/Step/Ran.lean:122,143` | **(b)**, over-approximation | Start arm uses `hooks.startsFired`, not `admittedStartsFired`, and checks no `admitHead`/transients. On base the start transition also runs `openInstance`. Running arm takes an existential `RunsTransition` (see root item 2, §6). |
| `CapacityStop` / `Scheduled` / `KernelScheduled` | D:`EqualFinal.lean:59`/`:65`/`:71` | B:`Kernel/Step.lean:479-484` (`settleIndexed`), `:335-338` (`settle`), `:402-405` (`settleUnder`) | **(c)** | `closure-bound` is refused at fuel 0 and on `work < entryCount` before the status and unit checks, so a complete state is refused and `Scheduled` is false (root item 1). The converse is weak: `reached` may be `start` by reflexivity. |
| `SameCommit` / `Refused` | D:`EqualFinal.lean:75`/`:80` | — | (a) as definitions | `Refused` matches through `Halt`'s match-pattern abbrevs. |
| `ClosureAgrees` | D:`EqualFinal.lean:86` | — | (a) as a statement; **(b)** for its proof | Requires that if any complete run commits, every complete run commits identically: no `.invariant` escape. Obligations are in §5. |
| `InputAgrees` | D:`EqualFinal.lean:98` | B:`Kernel/Step/Jobs.lean:57-103` | **(c)** | When the closure fails under both settlers, `jobRun`/`effectContinuation` commit a failure record carrying `locate`'s element and the code (`jobFailure` → `setJobRetries (some {activity := element.getD item.element, code, atMs})`). Two schedules failing first at different apart units commit different records, so `SameCommit after after'` is false. On the draft base the record ignored the failure. P13 already allows the codes to differ. |
| `Settler` / `stepWith` / `kernelSettler` / `step_with` | D:`Proofs/Step/With.lean:23`/`:41`/`:81`/`:90` | B:`Kernel/Step.lean:567-640` | (a) | Re-transcribe `stepWith` (5-tuple `inputHead`, `admitHead … transients`, `userUnknown := true`, `jobFailure … element code`, `cancelInstance`). `step_with` is the drift guard. |
| `HookSound` (37 clauses) | D:`EqualSound.lean:126` (`arriveStart` :128, `evaluateBegun` :155, `raise` :195, `writeOutputs` :211, `removeVariables` :215, `written` :244) | B:`Kernel/Hooks.lean:653-815` | (a) + **(b)** | (a): signature changes. (b): five new clauses (`listen`, `take`, `processListen`, `evaluateTaken`, `evaluateRoot`), each generic over the listener list selected at its site and over the host-answered write set (register). `raise` covers `written origin.offers`; `evaluateBegun` covers the offered carried writes. |
| `HookWitness` / `HookBound` / `FailsAt` | D:`EqualSound.lean:93`/`:104`/`:86` | — | (a) | Generic. New `failsAt` obligations for every new check site (§5). |
| `Paired` / ghost (`Steps`, `Active`, `EnabledUnrun`, `StartHolds`, `IdleCovers.unrun`; `Parting.Paired`, `Birth.Valid`) | D:`Paired.lean:248`, `:146`, `:153`, `:223`; D:`Idle.lean:53` | B:`Kernel/Proofs/Concurrency/Paired.lean:794`, `:699`, `:769`; B:`Idle.lean:36`; B:`Ghost.lean:163`, `:192`, `:229` | (a) statements; **(b)** births | Base `Paired.lean` absorbed `Fans` with no merge conflict. New raise sites need `Birth.Valid` births: start, end and take listener raises, token-unit and completion-unit raises, and the carried offers' fired items. |
| `Kept` / `Step` (`.turn`) | D:`EqualStanding.lean:41`/`:57` | — | (a) | Generic over `GroupSites`. |
| `GroupSites` / `sites` / `NewItem` | D:`EqualFanned.lean:84`; D:`EqualSites.lean:75`/`:88` | — | (a) statement; **(b)** `sites` | `standing`/`Coming` must cover items born from listener and carried-offer firings. |
| `SeatsFrom` and fills | D:`EqualKept.lean:28`, `:79` `seatsFrom_occurs`, `:100` `seatsFrom_pipelinePhases`, `:121` `seatsFrom_contract`, `:219` `fire_lies` | B:`Kernel/Proofs/Frame/Alongside.lean:88` (`errorCompensate`), B:`Kernel/Laws/Step/Contract.lean:1202` | (a) | New `OccursAlongside.errorCompensate` field; `reserve`'s `released` and `occur`'s `offers` binders; the `CompletionFrom` binder; `FrameAlongside.emit`'s `source`; `fire_lies`' 3-argument `.flow`. `EqualKept:43-44` breaks guard 6 (§4). |
| Draft `Rested` / `Resting` / `Settled` | D:`EqualIndex.lean:126`, `EqualWriter:194`, `EqualSettled.lean:34` | B:`Kernel/Laws/Step/Settled.lean:553` `Rested hooks program s` | (a) | Rename the draft's to avoid a clash (e.g. `Equal.AtRest` is taken too, B:`:561`). `runningOf` (D:`EqualLocal.lean:50`) gains `transients`. |
| Diamonds: `Owing`, `UnitKind`, `Lawful`, `kinds_commute`, `duel_of_pairing`, `schedules_agree`, `schedulesAgree_of` | D:`EqualComposed.lean:49`, `:67`, `:85`, `:111`, `:365`, `:502`, `:525` | — | (a) statements; **(b)** instances | Generic over kinds. Each unit kind's instance (`EqualUnits`/`EqualFires`/`EqualToken`/`EqualTwins`, `Closure.lean:144` `closure_units_commute`) must be re-proved where it unfolds a changed body (below). `schedulesAgree_of` concludes the old program-fixed `SchedulesAgree`: retarget it to `ClosureAgrees`. |
| Per-unit lemmas unfolding begin, conclude or arrive | D:`EqualTerminate.lean:311`, `EqualThrow.lean:253`, `EqualWaking.lean:262`, `EqualCatch.lean:95`, `EqualBirth`, `EqualFire`, `EqualRuns` | B:`Kernel/Step/Begin.lean:136`, B:`Kernel/Step.lean:204,239` | **(b)** | Restate them over R-69's stages, the completion's stages and the arrival's stages, generic over the listener list. |
| `Unoffered` premise | D:`EqualWrite.lean:180`; used in `EqualBeside`, `EqualBirth`, `EqualCatch`, `EqualFire`, `EqualFires`, `EqualKept`, `EqualKind`, `EqualRuns`, `EqualSettled`, `EqualSignalled`, `EqualTerminate`, `EqualThrow`, `EqualThrown`, `EqualWrite` | — | **(b)** | `hooks.written` is the identity: a program restriction to Conditional-free models (`unconditional : ∀ id, conditionOf? ctx id = none`, discharged by `decide +kernel` in the witnesses). The carried offers and listener writes make `written` live on more paths on base. The token, fire, throw, catch and terminate unit lemmas need an offered form, which `EqualOffer.lean`'s `offerFold_same` starts. See root item 4. |
| `Laws.Step.moveToken_begins` | D:`Kernel/Laws/Step.lean:1297` | B:`Kernel/Step.lean:239`, B:`Kernel/Step/Begin.lean:91` | **(c)** | Ill-typed (2-argument `.flow`; no `locate` in `microStep`). False on base: the arrival runs `takeFlow` first. Restate it as `moveToken (.flow flow scope source)` = `takeFlow` then begin/absorb/conclude, generic over the take list. |
| `Laws.Step.begin_catch` | D:`Kernel/Laws/Step/Begin.lean:337` | B:`Kernel/Step/Begin.lean:136` | **(c)** | Claims begin = `openCatch.bind behaveCatch`. On base the listen stage sits between, and `behave` runs only if still standing. Restate it with the listen and evaluate stages. |
| `a58231d4a` (`TokenTaken`/`FireStep.token` quiet only under `.settle`) | D:`Kernel/Laws/Step/Contract.lean:415`, D:`Kernel/Laws/Step/Ran.lean:77` | B:`Kernel/Laws/Step/Contract.lean:415`, `:453` `TakenFlow`; B:`Kernel/Laws/Step/Ran.lean:78` | **(b)** | Base added `TakenFlow` consumers. Recheck each for a use of quietness under `.free`: B:`Kernel/Laws/Step/Listens.lean:85`, B:`Kernel/Laws/Step/Keeps.lean:1006,1026,1126`, B:`Kernel/Proofs/Frame/Alongside.lean:378`, B:`Kernel/Proofs/Step/Targets.lean:108`, B:`Kernel/Proofs/Step/Contract.lean:137`, B:`Kernel/Proofs/Former/PlacedFrame.lean:739`. |
| `signalScope?` | D:`Kernel/Laws/Step/SignalScope.lean:19` | B:`Kernel/State/Signal.lean:79` | (a) + guard 3 | Arities. It restates the scope `signalWork` reads per case, a possible mirror enumeration (§4). |
| Small Laws helpers (`requireMappings_nil`, `sameAt_append`, `evaluateMappingsWith_reads`, `requireMappingsWith_outputReads`, `stands_congr`, `Wait` signal-view lemmas, `event?_scope?`, `requireScope_of`) | D:`Laws/Hooks`, `Laws/State`, `Laws/State/Wait`, `Kinds`, `Stale` | conflicts in B:`Kernel/Laws/Hooks.lean`, B:`Kernel/Laws/State/Wait.lean` | (a) | Resolve the conflicts by hand. |

## 3. Register constraints (`docs/kernel/CONFORMANCE-RISK-REGISTER.md`, "Constraints on K5b's statements")

1. **Program transport.** The draft's `Committed`/`OpensAttempt`/`CommitsAgree`/`FailureSideAgrees`/`SchedulesAgree` (B:`Kernel/Proofs/Concurrency.lean:185-316`) are program-fixed, which violates the register. `EqualFinal`'s `good : Program → State → Prop` complies in form, but `InputAgrees` instantiates it with no transport obligation in its owner. **(b)**: state `good`'s transport obligation (R-30, R-N5, R-66) where `good` is fixed, and delete the old forms.
2. **Listener units generic over the list versus D9 silence.** The draft predates listeners. Porting its begin, arrival and completion unit lemmas by adding `silent_of_admit`/`takeSilent_of_admit`/`processSilent_of_admit` (B:`Kernel/Laws/AdmissionRegistry.lean:94,124,139`) would violate the constraint. They must be stated over the selected list, with the empty list at job anchors.
3. **Begin unit over R-69's stages.** The draft's `afterEntry` unfoldings (D:`EqualTerminate.lean:311`, `EqualThrow.lean:253`, `EqualWaking.lean:262`) use the old order. Restate them (**b**).
4. **Completion, arrival and begin over their CIB dispatch stages.** Same as 2 and 3: `conclude`'s `processEnd` and `arrive`'s `takeFlow` are not in the draft.
5. **Host-answered units generic over the write set.** The new `HookSound.listen`/`take`/`processListen` clauses must quantify over every name the host may write. `Unoffered` contradicts this for writes that reach `written`.
6. **`startReserved` takes `CompletionFrom`.** A fill binder only (a).
7. **`.raised` L1 generic, `NoDeferred`, MI slot count, release/clear generic over a held body.** No draft statement contradicts them as written. The draft's `Unmarked` (`deferred` is the identity, from `unmarked_of_admit`) is what the register's `NoDeferred` clause endorses. Moving it onto `Laws.Step.NoDeferred`/`Proofs.Step.reaches_noDeferred` is optional (a).

## 4. Guard violations in the draft

| Guard | Finding | Needed |
|---|---|---|
| 5 (`import all` only in `Laws.X` of `X`) | 510 `import all` lines in draft `Proofs/Concurrency/Equal*`: `EqualFanWitness` 108, `EqualWitness` 106 (both into Admission modules), `EqualTerminate` 21, `EqualFire` 19, `EqualThrow` 18, `EqualWaking` 17, `EqualPair` 15, `EqualTask` 15, `EqualWakers` 13, `EqualSettled` 12, `EqualSchedule` 10, `EqualReader` 10, `EqualWoken` 10, `EqualCompact` 9, `EqualWriter` 8, `EqualClear`/`EqualNames`/`EqualWrite` 7, and others. Targets include `Kernel.State`, `Kernel.Step(.*)`, `Kernel.Feature.*`, `Kernel.Hooks`, `Kernel.IL.*`, `Kernel.Registry`, `Kernel.Laws.IL.Reads`, `Kernel.Laws.Step.Keeps`. | Move each body-reading lemma into the owning `Laws.X`, and import only `public` facts in `Proofs`. |
| 6 (no `decide`/`rfl` reduction of Step, Run or a registry; no feature-body unfold outside its Laws) | `decide +kernel`: `EqualFanWitness` 14 (e.g. `:151` `catching_admitted : AdmissionRegistry.admit catching = none`), `EqualWitness` 15 (`:260`), `EqualSeatWitness` 4, and `EqualKept:43-44` on a clause list. 56 `unfold`/`simp` of `Feature.*` bodies: `EqualWaking` 13, `EqualFire` 10, `EqualThrow` 9, `EqualTerminate` 9, `EqualSettled` 4, `EqualNames` 3, `EqualWriter` 2, and one each in `Woken`, `Witness`, `Walk`, `Wakers`, `Task`, `Recorded`. `EqualWoken` closes `unfold signalWork` by `rfl`. | The unfolds move into the features' `Laws`. The witness `decide +kernel` over `admit` is the witness method itself, so it is a root decision (§7, D6). |
| 1/2 (one dispatch owner; no catch-all over a guarded type) | D:`EqualWoken.lean:370-373` `def Plainly : Signal → Prop \| .fire _ _ => True \| .release _ => True \| _ => False`. | Replace it with a predicate the owner exposes, or an existential over the two constructors. |
| 3 (no mirror enumerations) | D:`Kernel/Laws/Step/SignalScope.lean:19` `signalScope?` restates per `Signal` case the scope `signalWork` reads. | Either derive it from `signalWork`'s own scope selector (preferred) or register it as the owner-adjacent law of `signalWork`. |
| 15 (≤ 5 direct importers for non-hubs) | Draft importers: `IL.Footprint` 9, `Laws.IL.Reads` 16, `Laws.Flow.Walk` 7, `Laws.Scopes` 7, `Laws.Subscriptions` 7, `Laws.Work` 7, `Laws.Step` 6, `Laws.Step.Keeps` 6, `Laws.Step.Ran` 6. The same modules have 4–5 on base. | Route the `Equal*` modules through one or two façade modules per dependency, or declare the hubs. |

## 5. Failure agreement: must every `.invariant` check be proved unreachable?

**No.**

**What the statements require.** `ClosureAgrees` (D:`EqualFinal.lean:86`) has no `Refused` escape. If one complete run commits, every complete run commits the same. So no `.invariant` check may fail on one schedule of a closure while another schedule of the same closure commits.

**Why locality suffices.** The diamond (`kinds_commute`, `schedules_agree`) runs the same units on every complete run. Each check's verdict comes from the unit's own read footprint, which `HookWitness.failsAt` (D:`EqualSound.lean:86,93`) and `Owing.again` (D:`EqualComposed.lean:49`) state. No apart unit writes that footprint. That does not prove the failure side by itself (external second opinion, 2026-12-20): a failed prefix need not run the units another failed prefix ran, and "every run fails" also needs coverage, eligibility kept across forced work, no withdrawal by removals, and progress. K5b proves the positive form instead: from one committing completion, every enabled next action of a completable prefix succeeds, which gives `FailureSideAgrees` (commit or refuse). Neither the failing unit nor the failure code is schedule-invariant: a parallel split into an Exclusive and an Inclusive gateway whose flows are all guarded false rolls back at whichever branch runs first, with `exclusive-gateway-no-outgoing-flow` or `inclusive-gateway-no-outgoing-flow` (`Kernel/Feature/Flow.lean:96-106`; the review's TypeScript probe, its code paths checked by the root), so no statement names either. The witness first recorded here, `kernel-modeled-key-unbound-standards`, was misattributed: its failure comes from the next command, a delivery refused before settlement. A check whose condition reads only schedule-invariant data is trivially local: `ctx.program`, an occurrence's fixed element, or a record in the unit's own seat. This covers most class S checks (about 60) and the new `own-frame-gone` (B:`Kernel/Hooks.lean:385`: `program` plus `localScope? occurrence`, which lies in the seat).

**Where locality is not enough.** These checks need a cross-unit fact, either unreachability or an exclusion lemma:
- Checks that read a target another unit removes: the queue-order rows `queued-work-scope-gone`, `raise-from-missing-scope`, `boundary-scope-gone`, and R-49's missing-frame writes now failing closed (`4bfeba0fe`). They need the #393 cross-batch exclusion lemma (10–25 h) plus the intra-unit case (2–6 h), as `K5B-CALIBRATION-QUEUE-ORDER.md` prices them.
- Step-level checks that read global data: `group-key-collision` (`groupsFresh` reads every queue), `ready-join-refused`, `offer-unit-unkeyed`, `idle-unit-unkeyed` (B:`Kernel/Step.lean:391`), and `unit-key-reused` (covered by `Owing.unrun`). Each needs a reachability invariant, which is unreachability under `Rested`, not agreement.
- The 14 class X checks: by definition they rest on another feature's fact. Each is either local by footprint (a) or one of the above.
- Publish and commit-path checks are outside the closure and irrelevant here.

**InputAgrees is a separate problem.** It does admit `.invariant` via `Refused`, but its commit side fails for a different reason: the committed failure record (§2, **(c)**).

**Caveat.** Two apart units that can both fail make every schedule fail, but with different first failures. `ClosureAgrees` is silent there, which is fine. `InputAgrees` is not, because `jobRun` turns that failure into a commit. That is the (c) above.

## 6. Answers to the coordinator's addendum

### Item 1: `CapacityStop` / `KernelScheduled` — **(c)**

**Evidence.**
- B:`Kernel/Step.lean:482` refuses at fuel 0, and `:484` refuses on `work < state.entryCount`, both before `!state.status.isRunning` and the round/signal/token/idle/join dispatch.
- The same pattern is in `settle` (`:335-338`) and `settleUnder` (`:402-405`).
- So a closure whose state is complete (no enabled unit) is refused when fuel or work reaches the bound. `Scheduled`'s first disjunct fails because the settler returned no `Runs` outcome. Its second disjunct needs `¬ Complete … reached` for some `reached`, which is false only if every reachable state is complete. When the start itself is complete, `reached = start` is complete, so neither disjunct holds.

**Form after the root's fix** (refuse only when a unit would run):

```lean
/-- A capacity stop: the settler ran `log` from `start` to `reached`, a unit is enabled there, and the step or the work
bound is exhausted at `reached`. -/
def CapacityStop (hooks : Hooks) (ctx : Ctx) (start : State) (outcome : Except Failure (State × Step.RunLog)) : Prop :=
  outcome = .error (.unsupported "closure-bound") ∧
  ∃ (draining : Option UnitKey) (log : Step.RunLog) (reached : State) (enabled : Enabled),
    Reaches hooks ctx none inputLog { start with reporting := [] } draining log reached ∧
    enabled ∈ Step.enabledUnits reached draining (Step.idleChecks reached) ∧ reached.status.isRunning ∧
    (log.size = closureBound ctx ∨ closureWorkBound ctx < Exhaust.work log reached)
```

This is a sketch. `Exhaust.work` is a placeholder for the work counter `settleIndexed` threads, and the argument order of `enabledUnits` follows B:`Kernel/Step/Order.lean`. Points of this form:
- **Distinguish the two exhaustions in the witness**, not by a new refusal code, because both bounds share `closure-bound` today (B:`:482,484`). Splitting the code would be a wire change.
- **Close the reflexive fabrication.** The fuel half needs `log.size = closureBound` (the settler's own count), so `reached = start` fits only when the bound is 0. The enabled unit must be one the executable would dispatch, so tie it to the same `enabledUnits` the scheduler reads, B:`Kernel/Step/Order.lean:~270-287`. Do not use `¬ Complete`, because `Complete` admits "no unit enabled but status not running".
- **The converse weakness that remains.** The witness run is existential, so a refusal on one schedule can cite a different run's `reached`. It does not let a settler refuse a closure that terminates within the bound, because the fuel half's "every complete run is as long" corollary is still needed to show agreement. State that corollary as a lemma beside `CapacityStop`, not inside it.
- **Proof obligation (b).** `settle_capacity`: the fixed `settleIndexed` returns `closure-bound` only after `closureBound` recorded units, or with the work counter below the next unit's entry count, and with an enabled unit. Unmeasured, 2–4 h.

### Item 2: `Attempt` over-approximation — **(b)**, and it can be made exact

**Evidence.**
- The start arm (D:`EqualFinal.lean:36-37`) uses `hooks.startsFired`. Base uses `admittedStartsFired` (B:`Kernel/Laws/Step/Ran.lean:139`, `StartRan`) and `admitHead … .start payload.transients` in `step` (B:`Kernel/Step.lean:593+`).
- The running arm takes `RunsTransition` (B:`Kernel/Laws/Step/Ran.lean:143-147`), whose fourth disjunct fires any open item with an existential `fired`. It skips `Hooks.delivered`'s selection and compatibility checks and the command or effect admission in `onRunning` (B:`Kernel/Step.lean:567-592`).
- `Attempt` therefore admits start states no input reaches. `ClosureAgrees`/`Scheduled` quantify over more starts than needed. That is harmless for soundness but makes the proof cover unreachable starts, which may falsify agreement (a start with a fired item no delivery could pick).

**Exact definition.** Factor `stepWith` into `openWith hooks program before input : Except Failure (Ctx × State × State)`, the pre-settlement prefix returning `(ctx, clocked, start)`, and `stepWith settler = openWith >>= settler >>= commit`. Then define:

```lean
def Attempt (hooks : Hooks) (good : Program → State → Prop) (program : Program) (input : Input) (clocked start : State) : Prop :=
  ∃ before, (∀ s, before = some s → good program s) ∧
    openWith hooks program before input = .ok (closureCtx hooks program input, clocked, start)
```

`step_with` then proves `step = stepWith kernelSettler` through the factoring. Two complications:
- `jobRun`/`effectContinuation` run the transition twice (the retry with `.technicalFailure`). `openWith` must expose both attempts, or `Attempt` takes a disjunction over the first attempt and the failure-continuation attempt.
- The `withTakeOrder` context collapses to `closureCtx` only under `orderInvariant` (B:`Kernel/Laws/Step/Context.lean`, `withTakeOrder_cases`), which `Admitted` supplies.

Cost: about 2–4 h unmeasured, mostly `step_with`'s re-proof and both job attempts. This replaces the existential `RunsTransition` dependence in K5b, and every per-unit start fact gets its real start.

### Item 3: `Schedule.choose`

`chosenUnit` (B:`Kernel/Step/Order.lean:292`) picks among `enabledUnits`, the same units the relation enables, so a `.choose` settler is a `Scheduled` settler for unit choice.

`drawnRound` (B:`:305`) reorders the joins of one round, an order the relation fixes. `Proofs.Concurrency.fire` fires the round with no unit between. Its own doc claims the draw "adds no schedule P6 speaks of" only if same-round join firings commute. The draft has `join_arrivals_commute` (D:`Join.lean:125`, arrivals) and `fire_fire_commute` (D:`EqualFires.lean:21`, open-item firings), but no join-firing commutation. A `.choose` run is therefore not a `Runs` outcome without a bridge.

`settleUnder` runs only in K3's TypeScript sweep. No host runs a non-default schedule (B:`Kernel/Step.lean:394-399`), and `kernelSettler` uses `settleFrom`, which is `.default`.

**Recommendation:**
- State `KernelScheduled` for `kernelSettler` only.
- Exclude the diagnostic scheduler from the theorem's claim, saying so in `InputAgrees`' doc.
- Record that the K3 sweep's `choose` evidence covers a schedule superset whose join-draw half rests on an unproved commutation.
- The bridge (`fireJoin`/`fireJoin` commutation for distinct slots of one round) is optional, about 3–6 h unmeasured. Take it only if the owner wants the sweep's draws inside the claim.

### Item 4: proofs resting on temporary silence or a program restriction rather than direct preservation

Base proofs K5b relies on:
- B:`Kernel/Proofs/Step.lean:57-110`: `ExclusiveArrival`/`exclusiveArrival` take premises `∀ id, executionListeners id = []` and flow `listeners = []`, discharged through `take_silent` (B:`Kernel/Laws/Listeners.lean:271`), `tookTo_silent` (B:`Kernel/Laws/Step/Begin.lean:114`) and `listen_silent` (B:`Kernel/Laws/Listeners.lean:283`).
- B:`Kernel/Proofs/Step.lean:1107-1109`: `registered_returnContinuesCaller` uses `calledEnd_silent` (B:`Kernel/Laws/Listeners.lean:259`).
- B:`Kernel/Proofs/Step/Contract.lean:1168-1215`: `callInputsAvailable` (`silent` premise) and `registered_callInputsAvailable`, through `listen_silent` and `silent_of_admit` (B:`Kernel/Laws/AdmissionRegistry.lean:94`).
- B:`Kernel/Proofs/Step/Contract.lean:1216-1250`: `bodyReadAvailable` (`silent` premise). Its registered form (`:1251-1269`) uses `listen_silent_body` (B:`Kernel/Laws/Listeners.lean:296`), a semantic fact (a body runs no listener), not admission. It is not temporary.
- B:`Kernel/Proofs/Former/Calls.lean:224,245,658-665`: `CallInstallsSnapshot`/`ReturnContinuesCaller` state under D9 with a `silent` premise, using `calledStart_silent` (B:`Kernel/Laws/Listeners.lean:248`).
- Admission-sourced silence: `silent_of_admit`, `takeSilent_of_admit` and `processSilent_of_admit` (B:`Kernel/Laws/AdmissionRegistry.lean:94,124,139`).
- Admission-sourced facts that are register-endorsed, not temporary: `unmarked_of_admit` (`:451`, `deferred` as the identity, which the register's `NoDeferred` clause endorses), `ilNested_of_admit`, `apart_of_admit`, `grounded_of_admit`, `canonical_of_admit`, `effectHostMarked_of_admit`, `referencesPlaced_of_admit`, `itemApart_of_admit`, `outputsNamed_of_admit`, `cancelStarts_of_admit`, `incomingEnds_of_admit`.

Draft proofs:
- **`Unoffered`** (D:`EqualWrite.lean:180`, `written` is the identity) across the 14 `Equal*` modules listed in §2. It is discharged from `unconditional` (Conditional-free programs), e.g. D:`EqualBeside.lean:243`, D:`EqualFires.lean:41,71`, D:`EqualFanWitness.lean:400` by `decide +kernel`. This is the draft's largest temporary restriction: it narrows every token, fire, throw, catch and terminate unit lemma to Conditional-free models.
- **`quiet : ∀ t, hooks.written ctx [] t = .ok t`** (D:`Join.lean:43,125,213,243`, D:`Closure.lean:144`) is semantic (an empty offer does nothing), not temporary.
- **The witnesses' `lawful_of_admit`** (D:`EqualLawful.lean:149`) and the `*_admitted` `decide +kernel` facts are admission-derived by design.
- **`schedulesAgree_of_supplied`** (D:`EqualLawful.lean:155-158`) leaves `Supplied` open for every closure, which the witness modules discharge only for their programs.

Of these, only the listener silences, `Unoffered` and the open `Supplied` are temporary. The register forbids carrying the listener silences into K5b's statements.

## 7. Root decisions needed

- **D1 – `InputAgrees` versus the failure record (c).**
  - *Options:* (i) restate `SameCommit` modulo the committed `FailedRun`'s `activity`/`code`, adding the fact that each side's record names a failing unit of the closure; (ii) make the kernel pick a canonical failure among the closure's failing units (an executable and TS change, and CIB itself records whichever failed first); (iii) weaken `InputAgrees` so a failure-record commit counts as `Refused`.
  - *Recommendation:* (i). It claims exactly what is schedule-invariant (that the input failed and incurred a retry or incident), leaves the executable alone, and matches P13's "codes may differ".
- **D2 – `CapacityStop` form after the executable fix (c).**
  - *Recommendation:* the form in §6, item 1, with the "every complete run is as long" corollary as a separate lemma.
- **D3 – `Schedule.choose` in or out of the claim.**
  - *Recommendation:* out (§6, item 3). It is in only if the owner wants K3's draws covered, at the price of the join-firing bridge.
- **D4 – `ClosureAgrees` without `Refused`.**
  - *Recommendation:* keep it strict, as the queue-order calibration recommends, and price #393's exclusion lemma (10–25 h plus 2–6 h). The weaker alternative (`Refused` admitted in `ClosureAgrees`) loses the commit-side guarantee for every invariant check.
- **D5 – adopt `a58231d4a` on base.**
  - *Recommendation:* adopt it after the eight `TakenFlow` consumer rechecks (§2). It is the draft's one Laws contract change and is needed for `FireStep.token` under `.free`.
- **D6 – witness modules versus guard 6.**
  - *Facts:* `EqualWitness`/`EqualFanWitness`/`EqualSeatWitness` reduce `AdmissionRegistry.admit` and registry data with `decide +kernel` (33 sites).
  - *Options:* move them out of the library (a test target or `Kernel.Run` scenarios), or mark a `guard-exception(6)` with owner approval.
  - *Recommendation:* move them out. They are witnesses, not semantic authority, and they carry the 214 `import all` lines.
- **D7 – `signalScope?` (guard 3).**
  - *Recommendation:* derive it from `signalWork`'s scope selector in its owner rather than restating it.
- **D8 – `Unoffered` scope.**
  - *Options:* generalise the unit lemmas over `written`'s offer fold now, or carry Conditional-free as a disclosed temporary restriction of K5b's first landing.
  - *Recommendation:* generalise. The carried offers and the listener writes make `written` reachable from the begin, raise and arrival units regardless of Conditionals in the start trigger, so the restriction would not even hold on Conditional-free models' listener paths. This is a register-style forward-compatibility issue.

## 8. Ordered rebase plan

**Port first (mechanical, a)**
1. Drop the draft's admission and TS commits (`d2083508e`, `5359f2393`) in favour of base `b79002967`/`54604bff3`.
2. Resolve `Kernel.lean`, `Laws/Hooks.lean` and `Laws/State/Wait.lean` by hand.
3. Rename imports (`Feature.Work.Submission`, `Fans`→`Paired`, `Rested`).
4. Fix arities: `Token.flow` gains a source, `Signal.occur` gains offers, `.remove` gains a source, plus `Outputs`, `Writer`, `WriteSource`, `arriveStart`, `evaluateBegun` and `raise`'s pair.
5. Re-transcribe `stepWith` and re-prove `step_with`.
6. Add the new `Cell`s for `transients`/`interrupted`/`endRaised`.
7. Fill `seatsFrom_*` binders.

**Re-state (c, then b)**
8. Delete `Committed`/`OpensAttempt`/`CommitsAgree`/`FailureSideAgrees`/`SchedulesAgree`/`SettleRuns`.
9. Land `Attempt` over `openWith` (§6, item 2).
10. `CapacityStop` and `KernelScheduled`, after the root's executable fix (§6, item 1).
11. `InputAgrees`, per D1.
12. `good`'s transport obligation.
13. `moveToken_begins` over `takeFlow`, and `begin_catch` over R-69's stages.
14. Port `a58231d4a` with the eight rechecks.
15. Add `HookSound`'s five new clauses and the `raise`/`evaluateBegun` offer coverage, generic over the lists and write sets.
16. Ghost births for the new raise and offer sites.
17. Restate the per-unit begin, arrival and completion lemmas over the CIB stages.
18. Generalise `Unoffered` (D8).
19. `failsAt` for the new check sites.

**Guard compliance (in the same track, before review)**
20. Move feature-body unfolds into the features' `Laws`.
21. Relocate the witnesses (D6).
22. Fix `Plainly`.
23. Fix `signalScope?` (D7).
24. Add façades to bring guard 15 back to ≤ 5 importers.

**Decision-dependent**
25. #393's exclusion lemma (D4).
26. The optional join bridge (D3).

## 9. Estimate (raw agent-hours, all unmeasured)

| Block | Hours |
|---|---|
| Port (steps 1–7) | 4–8 |
| Re-statements of the (c) items and `Attempt` (8–13) | 9–19 |
| `a58231d4a` port with rechecks (14) | 1–3 |
| **Rebase proper (against PLAN's 4–10 h)** | **14–30** |
| (b) upkeep: `HookSound` clauses and listener-generic units (15–17; PLAN already carries 5–13 h of this in K5b's budget) | 8–18 |
| `Unoffered` generalisation (18) and new `failsAt` sites (19) | 4–10 |
| Guard compliance (20–24) | 8–20 |
| #393 exclusion lemma plus the intra-unit case (25, if D4 keeps strict) | 12–31 |
| Join-firing bridge (26, only if D3 includes `choose`) | 3–6 |

The rebase proper misses PLAN's 4–10 h by about 10–20 h. With upkeep and guard compliance the total is about 34–78 h before #393, and about 46–109 h with it.

The costliest unmeasured items are #393's lemma and the R-69 begin-unit restatement. Calibrate them first, following CLAUDE.md's "costliest first".

## Root decisions (2026-12-20)

- D1 adopted: SameCommit modulo the committed FailedRun's activity and code, plus a fact that the record names a real failing unit (root verified Kernel/Step/Jobs.lean jobRun/jobFailure at 2a379666b). Register disclosure in K5b's constraints.
- D2 adopted, consistent with the closure-bound fix option A (bound counts closure units, refuses only when a unit would run).
- D3 adopted: KernelScheduled for kernelSettler only; Schedule.choose outside the claim; bridge 3-6 h is priced debt; scope any doc implying choose is covered.
- D4 strict ClosureAgrees, pay #393. D5 adopt a58231d4a after rechecking the 8 TakenFlow consumers. D6 move witness modules out of the library. D7 derive signalScope? from signalWork's owner. D8 generalise the unit lemmas now.
- Budget: rebase proper 14-30 h projected (unmeasured) against PLAN's 4-10 h: reported to the owner; rebase does not start beyond its budget without the owner. Calibrations (#393 lemma, R-69 begin-unit restatement) go first.

## Root decisions revised after the second external review (2026-12-20)

- D1 WITHDRAWN. Keep literal SameCommit. `continuationFailure = .incident` is unclaimed by `orderInvariant` (Kernel/Admission/Profile.lean:101, root-verified), so `standards_of_admit` (Kernel/Laws/AdmissionRegistry.lean:62) gives `.rolledBack`, and `jobRun`/`effectContinuation` never write the failure record inside the theorem's domain. Reclassified from contradiction (c) to an admission-premise discharge. The failure record is observable through the host's open-wait view (Kernel/Run.lean:384-398), so a quotient would have hidden an observable difference.
- D2 REVISED. `Enabled` (Kernel/Step/Order.lean:247-252) has only signal, token and idle; the executable also charges join firings (including later firings of a selected round) and the root completion unit. CapacityStop becomes a metered refinement of the closure relation carrying remaining fuel and work, the active signal batch, the outstanding join-round suffix and the actual successful execution prefix; the next action is an enabled unit, a join firing or root completion; capacity is checked once such an action exists; RunLog counts the input unit, so the count subtracts it; erasure to the unmetered relation and the equal-length result are separate lemmas. Designed before any calibration against it.
- D7 QUALIFIED. `SignalWork.scopes` does not serve raise, fire and release; derive a dedicated placement view at signalWork's owner without changing stale-target semantics (draft Kernel/Laws/Step/SignalScope.lean:19-31 vs Kernel/Step/Stale.lean:52-61).
- D5 conditional on rechecking the 8 TakenFlow consumers and keeping auxiliary `.free` reasoning distinct from executable scheduling. D6 witnesses stay executable and checked for non-vacuity.
- Order: B1 evidence -> D1/D2 statement design -> B2 incl. held catcher -> cross-batch and begin-unit calibrations -> frame presence -> reprice -> rebase-or-restate.
