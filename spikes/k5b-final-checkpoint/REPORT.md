# K5b final checkpoint: Q9's per-remover footprint, G2 (`complete` kind) and G3 (`alone`)

Branch `spike/k5b-final-checkpoint` in the scratch clone `a2/k5b-checker`, from `spike/k5b-q9` (`985abdb088e1a93e57b4dd4b46a61218d82759e6`). Spike files: [CancelFootprint.lean](../k5b-checker/spikes/k5b-checkpoint/CancelFootprint.lean) (M1), [CompleteEstablish.lean](../k5b-checker/spikes/k5b-checkpoint/CompleteEstablish.lean) (G2), [HeldReader.lean](../k5b-checker/spikes/k5b-checkpoint/HeldReader.lean) (G3), fixtures in `spikes/k5b-checkpoint/fixtures/`. Scratch evidence: `review-c/checkpoint/` (`timelog.txt`, elaboration logs `c*.log`, `g*.log`, `h*.log`, `axioms-m1.log`, `axioms-g2.log`, `axioms-g3.log`, the mutant files `Mutants_M1.lean`, `Mutants_G2.lean`, `Mutants_G3.lean` with `mut1.log`, `mut2.log`, `mut3b.log`, the fixture generator `gen/genrel.mjs`, the exploration files `Explore_*.lean`).

Every Lean run was `nice -n 10 timeout 900 ./scripts/lake.sh env lean <one file>`, one at a time. No exit 75, 70 or 69 occurred. No kernel executable, Laws or Proofs module was edited, so no importer needed re-elaboration. No full build, no `LEAN_FULL_GATE`, no `kernelRun`. Times are raw agent wall clock from the machine clock (`timelog.txt`). Each elaboration took about 7–12 s.

## Summary

| Measurement | Result | Measured | Prior | Stop trigger hit |
|---|---|---|---|---|
| M1, Q9's per-remover footprint (the queued `cancel`, co-offered beside another batch) | footprint general over the whole unit run; `Outside` derived from `Apart'`; gate kept; 3 controls and 4 mutants | ≈23 min (21:20–21:43) | 20–70 min per remover (Q9's 4–14 h over 12) | none |
| G2, M16 `Establishing` for the `complete` kind, one registered large pipeline | proved for every registered hook of the pipeline, Compensation's continuation included; Multi-Instance's continuations stay a premise, discharged where no body runs; C9 on a reachable admitted witness; 4 mutants | ≈38 min (21:43–22:21) | 30–50 min | none; no form-2 premise |
| G3, `alone` from the committed queue on the admitted `orderInvariant` domain | proved for every effect-result raise of the domain; C9 on two admitted witnesses, one with a held reader beside the raise; the release witness as negative control; 5 mutants | ≈9.5 min (22:22–22:32) | 1–2 h | none; no hub |

No defect was found: no claimed exclusion or establishment is false on an admitted witness. The one counterexample shape (the second opinion's release witness) is outside the domain, and Lean proves why.

## M1: the queued `cancel`'s footprint beside a co-offered batch (Q9)

**Witness and admission.** `w1` (`fixtures/w1.*`): a Signal End `SE` fans out to an interrupting Signal boundary `BSP` on a Sub-Process `SP` and one, `BT`, on a root User Task `T`, in parallel branches. `AdmissionRegistry.admit = none` and `branchSchedule = .orderInvariant` (`admitted`, `scheduled`). Once the throw's batch drains, the two firings' batches `[cancel SP, complete BSP]` and `[cancel T, complete BT]` are both enabled (`co_offered`), in different batches (`other_batch`), and either cancellation runs while the other batch is pending. The states `a` (before the remover) and `b` (after) are reached by the closure relation from the input's start (`reach_b`, five `Proofs.Concurrency.fire` steps under `Reaches`).

**Statements proved (general).**

- `cancelUnit_footprint`: for every state, key, batch and context, a committed `cancel id` unit (`Step.runEnabled`: gate, `State.cancelOccurrence`, absorb, conclude under `Registry.hooks`) keeps standing exactly what stood outside the scope occurrences `id` owns, removes occurrences only, and, in a keyed occurrence map, keeps every occurrence other than `id`, its attached reservations (`detached`) and those inside its scope occurrences.
- `fire_cancel_footprint`: the same, read at the closure relation's step.
- `gone_kept`: a queued signal whose staleness reads nothing (every kind but `begin` and `occur`) keeps its gate where its required scopes keep standing and its acted occurrences keep being held. `acts_gate_kept` instantiates it for `cancel` and `complete`: the analogue of Q9's `write_gate_kept`.
- `outside_of_apart'_cancel`: `Outside` for an acts-gated producer read off `Bridge.Apart'` (the analogue of `outside_of_apart'` for a removal of an occurrence's owned scope occurrences).

**Applied on `w1`.** `concurrent` (the two resumptions are a `Laws.Flow.Concurrent` pair: one Signal throw wakes both boundaries), `soundX`/`soundY`, `apart'_pair` (admission's `Apart` through the pair), then `outside_T_apart` (derived: `T` lies outside every scope occurrence `SP` owns) and `gate_T_apart` (the pending batch's `cancel T` reads the same gate after the remover). `gate_T`, `gate_BT` and `stands_pair` give the same from state readings.

**Premises and owners.**

| Premise | Owner | How discharged here |
|---|---|---|
| `OccurrencesKeyed` | State (`WellFormed`) | `keyed_a`, state reading |
| `k ≠ id`, `k ∉ detached s id` (identity and reservation exclusions) | the remover's own target; Boundary (reservations) | state readings (`native_decide`), not derived from `Apart'` |
| `Outside` (no owned scope occurrence above the producer) | Admission (`Apart`) through `Bridge.Apart'` | **derived** from `Apart'` (`outside_T_apart`) |
| `ExposedApart` for the pair | Admission/Bridge | discharged by a state reading (`cancel_exposed` with `exposedCheck`), vacuous on `w1` |
| The pending tail `complete BT` | Boundary | footprint plus a state reading, not `Apart'` |

**Negative controls.** `control_gate_flips`: an injected inside act (`UA` inside `SP`) has its gate open at `a` and `queued-work-occurrence-gone` at `b`. `control_inside`: `UA` lies inside an owned scope occurrence. `control_no_apart'`: `Apart'` with the inside act is false, so the derivation cannot reach it. Mutants (`Mutants_M1.lean`, `mut1.log`): the exposure discharge for the inside act, the footprint's keep without the exclusion, the gate square for the inside act and the `Sound` check against the other resumption's host all fail, 4 of 4.

**`#print axioms`** (`axioms-m1.log`): `cancelUnit_footprint`, `fire_cancel_footprint`, `acts_gate_kept`, `gone_kept`, `outside_of_apart'_cancel`: `[propext, Classical.choice, Quot.sound]`. The witness theorems add only their own `K5bCP.*._native.native_decide.ax_*` axioms.

**Measured time.** ≈23 min: design and witness 4 min (21:20–21:24), footprint (State part and unit run) 8 min (21:24–21:32), witness application 2 min, the `Apart'` route and controls 7 min (21:35–21:42), mutants 1 min.

**Re-estimate of Q9.** The `cancel` remover is the smallest of the 12. Its footprint over the whole run took about 8 min; the `Apart'` exclusion and witness took about 9 min more. Scaling the footprint by 1–5× for the larger removers (`leaveScope` inside Compensation and Multi-Instance, `Step.complete`'s `removeOccurrence`, which runs inside G2's pipeline and reuses its frames, the terminate path):

| Sub-item | Count | Rate | Hours |
|---|---|---|---|
| gate lemmas | 9 | Q9's measured `write_gate`; `gone_kept` now covers 7 of the 9 kinds at once | 0.1–0.3 |
| remover footprints over the whole run | 12 | measured 8 min for `cancel`, ×1–5 | 1.6–8 |
| producer placements | 68 | unmeasured, Q9's rate | 0.3–1.7 |
| per-remover exclusion through `Apart'` | 12 | measured ≈9 min including the witness, ×1–2 | 1.8–3.6 |
| hidden-tail and descendant `Unordered` extension | 1 | **unmeasured**: on `w1` the pending tail was a state reading | 2–6 |
| intra-unit case | 1 | unchanged | 0–3 |
| **Q9 total** | | | **≈6–23 h** (was 8–31 h; draft row 6–31 h) |

**Hub judgment: no hub.** Every premise is the remover's own state, State's `WellFormed`, or admission's `Apart` through the existing bridge. No premise asks another feature to exclude anything. The `ExposedApart` and tail discharges are vacuous or state readings on `w1`; a general hidden-tail proof is the unmeasured item above.

## G2: M16 `Establishing` for the `complete` kind

**Witness and admission.** The completion `complete BSP` that M1's remover's unit queued on `w1`, enabled first at `b` (`W1.kc`, the first queued key). `W1.admitted` and `W1.scheduled` as in M1. `W1.reach_b` reaches `b` from the input's start by the closure relation.

**Statements proved (general).**

- `completeUnit_establishes`: a `complete` unit establishes M16 (`Establishes waits program s key' d after`) from `Quiet s`, `RunsEvent s` (every compensation run resumes an Event), a frame premise on the pipeline (`PipelineQuietly`: each stage keeps the queue, the tracked waiting completions, and appends only completions that are not waiting, or calm ones), and the occurrence-element identity at `after`. Generic in a slots predicate `P`.
- `pipeline_quietly`: `PipelineQuietly` holds for `Registry.hooks`' whole `complete` pipeline: start reservation, disarm, own-item closing, end listeners (`listen_keeps`), outputs (`writeOutputs`), `evaluateBegun`/`evaluateTaken`, `completed`, `removeOccurrence`, `recordEnd`, `markOffered`, `raiseCarrying`, `markEndRaised`, `openSubscription`, `outflow` and `continueAfter`.
- `comp_fuel`: Compensation's continuation (`advance`, `release`, `beginHandler`, by fuel induction) keeps `RunsEvent` and the calm-append frame (`Comp`); `comp_handlerCompleted`, `comp_handlerEnded`.
- `quietly_continueAfter`, with Multi-Instance's continuation as a parameter (`InstanceContinuations waits ctx P`, fields `stable`, `instanceCompleted`, `instanceEnded`).
- `unbodied_continuations`: `InstanceContinuations` holds for `P := no Multi-Instance body runs`, vacuously, since `runOf?` finds no run.
- `registered_completeUnit_establishes`: the composition for `Registry.hooks`.

**Applied (C9).** `w1_complete_establishes`: at `b`, the queued `complete` at `W1.kc` runs (`runEnabled … = .ok (key', after')`) and establishes (E), every premise discharged at the run's own state through `completeFacts` (one `Bool`: the unit is a `complete`, `Quiet`, `RunsEvent`, no body runs, element identity at the state `fire` returns), evaluated by `native_decide` (`w1_facts`).

**Premises and owners.**

| Premise | Owner | Discharge |
|---|---|---|
| `Quiet s` (no cancellation noted, empty batch) | Step (`microStep_quiet`) | read at `b` |
| `RunsEvent s` | State/Compensation (`WellFormed.resumesEvent.runs`) | read at `b` |
| occurrence-element identity at `after` | State (`WellFormed.owned.occurrenceElements`) | read at the state the unit leaves |
| `InstanceContinuations` | Multi-Instance | **open** in general; discharged by `unbodied_continuations` where no body runs |
| every hook of the pipeline | the hook's own feature | **discharged** by its concrete registered body; no "every hook appends no waiting completion" premise (no form 2) |

**Multi-Instance's continuation, priced, not proved.** I stopped before proving it (22:13, and again at 22:36 after a second reading) because its route needs facts the measured frames do not carry. What it needs, by path:

- **Every path, `finish`:** `finish` queues `.complete run.occurrence`, the body's own id. `OccurrenceId` carries no role, so "not a waiting Task" needs the body occurrence present with role `.multiInstanceBody` at that stage, and the keyed occurrence map (one occurrence per id). The body is present after `leaveScope` of the instance's scope occurrence only if that scope occurrence lies strictly below `run.scope` (each instance is entered as a child of `run.scope`). So `P` becomes "every Multi-Instance record's body is a present body-role occurrence whose instances are children of its scope", Multi-Instance's own fact, carried by `stable` through `leaveScope`, `setRun`, `signal`, `recordWrites`, `enterScope`.
- **Non-staging path (`beginInstances`):** `enterScope` adds scope occurrences only and `queueInstances` queues `begin` signals, so `Tracked` holds by `Tracked.of_subset`; about 10 stage lemmas at the measured rate.
- **Staging path (`stagesInstances`, a loop's `asyncBefore`):** `stageRequests`/`openInstanceJob` reserve new `.element`-role occurrences, which breaks `Tracked`. The route: a staged disjunct in `Tracked` (`StagedInstance occ`), discharged at the unit's final state by `QueueSound.completes` (a queued completion never names a staged instance), with `WellFormed after` as the premise there (State's, the run's own final state), and the order fact that no stage after `generate` begins a staged reservation (`recordEnd` and the conclusion only follow it).
- `countInstance`'s and `instanceEnded`'s other functions (`checkInstance`, `stops`, `nextItems`, `instancePriorities`) return values or fail and change no state.

Price: **45–90 min**, unmeasured (raised from the 35–60 min I first wrote, for the scope-tree fact behind `leaveScope` and the staged disjunct). Every premise there is Multi-Instance's own or State's `WellFormed`; none is a form-2 premise.

**Negative controls.** `control_contrast`: the `complete` unit at `b` appends no new waiting completion, while `eff-err`'s raise unit, an establishing kind, appends one; so the frame is a property of the kind. `control_injected`: a batch left pending at `b` (the queued `cancel T`) breaks `Quiet`, and the pending cancellation's key is no `complete` unit; each makes `completeFacts` false. Mutants (`Mutants_G2.lean`, `mut2.log`): `complete` appends a waiting completion; `eff-err`'s raise appends none; the facts hold with a pending batch; the facts hold at the cancel's key. All fail, 4 of 4.

**`#print axioms`** (`axioms-g2.log`): `completeUnit_establishes`, `comp_fuel`, `pipeline_quietly`, `unbodied_continuations`, `registered_completeUnit_establishes`: `[propext, Classical.choice, Quot.sound]`. `w1_complete_establishes`, `W1.reach_b`, `control_contrast`, `control_injected` add only their own `native_decide` axioms.

**Measured time.** ≈38 min (21:43–22:21): survey of the pipeline (15 hooks, 28 `.complete` producer sites) 2 min; the reduction (`completeUnit_establishes`) 8 min; registered stages (plain and hook stages) 4 min; pipeline modulo continuations 1 min; Compensation's continuation (mutual fuel induction) 5 min; pipeline with Compensation and threading the runs frame 5 min; Multi-Instance inventory and pricing 2 min (and 2 min of re-reading at 22:34–22:36); the slots frame and the `P`-parametrized continuation 3 min; the C9 application 3 min; controls, mutants and axioms 1 min. About 50 elaborations.

**Re-estimate of Q6 via G2.** Gate 2c priced each big-pipeline kind at 30–50 min. The `complete` kind measured 38 min without Multi-Instance and is priced at 83–128 min with it, so about 1.7–2.6× the prior. Much of it is reusable: the `Plain`/`Comp` frames, `listen_keeps` with `NoticeFrame`, `SlotsSub`, `comp_fuel` and the MI continuation once proved. Per kind:

| Kind | Price | Basis |
|---|---|---|
| `complete` with MI | 1.4–2.1 h | measured 38 min + MI 45–90 min (unmeasured) |
| `occur` | 0.2–0.4 h | `reserve` then the same `complete` pipeline |
| `token` (arrive, begin pipeline) | 0.7–1.5 h | a second pipeline of `complete`'s size (`enterActivity`, `enterSubProcess`, MI staging again), the frames reused |
| `fire` | 0.5–1 h | `fireItem` into boundary catch, `occur`/`begin` |
| finish root | 0.3–0.7 h | MI `finish` into `complete`; reuses the MI continuation |
| **Big pipelines** | **3.1–5.7 h** | was 2.5–4.2 h |

With G3's measurement below, the `alone` row becomes 0.7–2 h: its effect-result case measured at 10 min, raises first queued inside the closure unmeasured (see G3). Q6 moves from 6–11.5 h to about **6.3–13 h**: big pipelines +0.6–1.5 h, `alone` −0.3–0 h (G3).

**Hub judgment: no hub.** No premise puts an obligation on another feature: each hook of the pipeline is discharged by its registered body, `RunsEvent` and the element identity are `WellFormed` fields, and the open Multi-Instance continuation is Multi-Instance's own. No State, IL, wire or law type was extended and no hook added. One caution: the staged-instance reservation (item b above) touches `Tracked`, a spike frame, not a kernel type; if the landing chooses issue-freshness frames over the staged disjunct, it reads State's issue fields, which are already in `WellFormed`.

## G3: the held-reader discharge of `alone`

**The question.** The raise kind's `registered_raiseUnit_establishes` takes `alone` (no other signal queued at the raise's start). The second opinion (finding 3) showed that `Laws.Work.raiseFrom_queue` does not give it: `Step.conclude` queues a release for every logged write (`Step.queueReleases`), carried ones included, so a held reader of a written name is queued beside the raise.

**Domain probe (22:22–22:25).** Generated with `gen/genrel.mjs` through the repository's own `admission-refusal-support.ts` builders, read by Lean's `AdmissionRegistry.admit` and the opening (`Explore_rel.lean`, `x1–x4.log`):

| Model | Admission | Queue after the input micro-step |
|---|---|---|
| `eff-err` (business Error, no outputs, nothing held) | admitted, `orderInvariant` | `[raise]` |
| `rel-bf-oi` (the same with `U` held on `x`) | admitted, `orderInvariant` | `[raise]`, `U` held |
| `rel-bf-oi-out` (the Error carries `x`) | admitted, `orderInvariant` | input rejected (`error-path-outputs-not-accepted`) |
| `rel-oi`, `rel-oi-empty` (`errorPathOutputs = mapped`) | refused `profile.branchSchedule.orderInvariant` | — |
| `rel-def-oi` (a worker's success raised by an error definition, `ctx` written, `U` held on `ctx`) | refused `work.service.externalErrorDefinition.expression` | (`[raise, release]` if run) |
| `rel-def-ddf` (the same under `declarationDepthFirst`, JUEL): the second opinion's release witness | admitted, `declarationDepthFirst` | `[raise, release]` |

**Statements proved (general).**

- `raiseFrom_unwritten`: under `errorPathOutputs = .none`, `Feature.Work.raiseFrom … [] patch` either rejects (nonempty patch) or leaves `RaiseFrame`: the raise appended to the batch, and the write log, the noted cancellations, the status and the queue unchanged.
- `effectResult_failure`, `deliver_failure`: the registered effect result of a business Error, and the input's whole body (`deliverEffectResult`, `offerBegun` included), leave `RaiseFrame`.
- `effectRaise_alone`: an effect result's input micro-step (`microStep … (deliverEffectResult …)`) that delivers a business Error, from a start with no queued signal, no running batch, no logged write, no noted cancellation and status running, under `errorPathOutputs = .none`, leaves exactly one queued signal, the raise: `∃ key event origin, s.queuedSignals[key]? = some (.raise event origin) ∧ ∀ k ≠ key, s.queuedSignals[k]? = none`. It goes through `microStep_ok`, `absorb_ok` (a raise is no completion), `conclude_ok`, `processEnd_running`, `registered_notices.unwritten`, `queueReleases_nil` and `queueBatch_grouped_eq`. Nothing about held occurrences is assumed: with no write, `queueReleases` queues nothing whatever is held.
- `std_of_admit`, `admitted_effectRaise_alone`: the same with `errorPathOutputs = .none` derived from `admit = none ∧ orderInvariant` (`Laws.AdmissionRegistry.standards_of_admit`).
- The domain's other effect raises never fire: `unexpressed_of_admit` (no external error definition has an expression on the domain: the evaluator is Simple Boolean, and `Admission.Work.errorDefinition` refuses one; derived through `element_of_admit`, `work_of_activity`, `Admission.Work.service`), `definedError_unexpressed`, `definitions_quiet` (the list `Feature.Work.effectResult` reads holds no Error, on either report), `workerFailure_unsupported` (a worker's failure report is unsupported or rejected: `technicalFailure = .hostFailure`).

**Applied (C9).** `opening_alone`: for any fixture texts whose opening (`Step.step` of the first stimulus, the input's clearing and clock, then the input's micro-step, the transcription gate 2c used) has every premise true, the opening's state holds the raise alone. `effErr_alone` and `relBf_alone` apply it to `eff-err` and to `rel-bf-oi`, where `U` is held (`relBf_held`) beside the raise.

**Premises and owners.**

| Premise | Owner | Discharge |
|---|---|---|
| `errorPathOutputs = .none` | Admission (profile, DC28) | **derived** from `admit = none ∧ orderInvariant` |
| the outcome is a business Error | the input | the domain's other raises are **proved** not to fire (`definitions_quiet`, `workerFailure_unsupported`) |
| `start.queuedSignals = ∅` | Step (`Laws.Step.orderJournal_closed`, `Committed.unsignalled`) | existing law at the commit; the clearing and `advanceClock` keep it; read on the witnesses |
| `start.batchSignals = []` | Step (`microStep_drained`) | existing law per micro-step; its transport to the committed state is not chained here; read on the witnesses |
| `start.writes = []`, `start.draft.cancelled = []` | Step (the input's clearing sets `writes := []`, `draft := {}`) | definitional at the clearing; read on the witnesses |
| `start.status = .running` | Step (`onRunning`) | read on the witnesses |

**Negative controls.** `control_release`: on the release witness `rel-def-ddf` (admitted under `declarationDepthFirst`) the queue is `[raise, release]` and the premises read false; the same model under `orderInvariant` (`rel-def-oi`) is refused with `work.service.externalErrorDefinition.expression`. `control_injected`: `rel-bf-oi`'s start with one logged write of `x` injected queues `[raise, release]`, so `unwritten` is what keeps the raise alone, not the absence of a reader. Mutants (`Mutants_G3.lean`, `mut3b.log`): the premises hold on the release witness; the release witness queues the raise alone; the injected write leaves the raise alone; `orderInvariant` admits the error-definition raise; a business Error with outputs opens on the domain. All fail, 5 of 5.

**`#print axioms`** (`axioms-g3.log`): `raiseFrom_unwritten`, `deliver_failure`, `effectRaise_alone`, `admitted_effectRaise_alone`, `opening_alone`, `definedError_unexpressed`, `unexpressed_of_admit`, `definitions_quiet`, `workerFailure_unsupported`: `[propext, Classical.choice, Quot.sound]`. `effErr_alone`, `relBf_alone`, `relBf_held`, `control_release`, `control_injected` add only their own `native_decide` axioms.

**Measured time.** ≈10 min (22:22–22:32): reading 1 min (the second opinion's finding and the release code were known from the brief), the domain probe 3 min, the general theorem 3 min (3 elaborations), the application and controls 2 min, the domain closure (`unexpressed_of_admit`, `definitions_quiet`, `workerFailure_unsupported`) 3 min.

**Re-estimate of Q6's `alone` (G3's row).** Gate 2c priced `alone` at 1–2 h, ratio 5–9× the raise conclusion, as a cross-layer fact. The effect-result input case took 10 min, because on the domain the business Error carries no write: `errorPathOutputs` is fixed by the profile, so the release question never arises. What is left of `alone` for M16's raise kind: a raise queued by a token or listener inside the closure (a throw End, an Error End inside a Sub-Process, a listener raise: the last refused by `listener.execution.profile`), where `alone` reads the closure's queue rather than the committed one. On `w1` and the gate 2c fixtures such raises were not first units with company; whether `alone` holds there in general is **not measured**. Price: 0.2–0.5 h for the effect case's landing (moving `raiseFrom_unwritten` into `Laws.Work` and `effectRaise_alone` into `Laws.Step`, plus the commit chain for `batchSignals = []`), plus 0.5–1.5 h, unmeasured, for in-closure raises. Row G3/`alone`: **0.7–2 h** total, of which the measured case is 10 min.

**Hub judgment: no hub.** No premise excludes another feature's releases or held occurrences. The discharge is a profile fact (DC28's standards reading), a Work fact about its own raise (it writes nothing when its patch is empty), and Step's existing commit facts. The held reader is allowed beside the raise (`rel-bf-oi`) and the theorem holds there. Outside `orderInvariant` (`declarationDepthFirst` with JUEL or mapped Error outputs) the claim is false (`control_release`): a release is queued beside the raise. K5b's property is restricted to `orderInvariant`, so this is no counterexample to it, but any extension of M16 beyond that domain needs its own argument for releases ordered behind the raise.

## Evidence limits

- The witness applications rest on `native_decide` evaluations of the kernel (spike evidence for C9, never a landing; the general theorems use only the standard axioms).
- The openings transcribe `Step.onRunning`'s prefix (`openedOf`, `opening`); that they equal `Step.step`'s prefix is a transcription, as in gate 2c, not a proof.
- G2's Multi-Instance continuation is priced, not proved; G2's (E) is proved where no Multi-Instance body runs.
- M1's identity, reservation, `ExposedApart` and pending-tail discharges are state readings on `w1`; only `Outside` is derived from `Apart'`.
- G3 covers the effect result's input micro-step; raises first queued inside the closure are not covered.
- `CompleteEstablish.lean` is 1,481 lines, over the 1,200-line file ceiling; as a spike it is outside the guard, and a landing splits it along its owners (Step reduction, Work/Data/Listeners stage frames, Compensation, Multi-Instance).

## Repricing input

| Row | Draft | After this checkpoint | Change basis |
|---|---|---|---|
| Q9 | 6–31 h | ≈6–23 h | M1: footprint 8 min for the smallest remover ×1–5; `Apart'` exclusion 9 min; hidden tail still unmeasured |
| Q6 (with G2, G3) | 6–11.5 h | ≈6.3–13 h | G2: big pipelines 3.1–5.7 h (from 2.5–4.2); G3: `alone` 0.7–2 h (from 1–2), its effect case measured at 10 min |
| G2 | 30–50 min | 38 min measured + 45–90 min MI, unmeasured | inside Q6 |
| G3 | 1–2 h | 10 min measured + 0.5–1.5 h in-closure raises | inside Q6 |
