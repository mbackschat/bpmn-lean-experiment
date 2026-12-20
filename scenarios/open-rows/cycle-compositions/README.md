# Sequence Flow cycles

Answer-free schedules for [PC-CF-06](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list): explicit Sequence Flow cycles across mixed tasks and a reusable scope, with fresh occurrence identity per iteration and an automatic cycle with no wait. The [flow semantics](../../../docs/kernel/semantics/FLOW-SEMANTICS-SPEC.md#cycles) own the meaning; these inputs only exercise it, and the retained CIB Seven `2.2.0` answer is the row's target. The profile is `cibseven-2.2.0` with no source overlay. The Service Task binds `${bpmnLeanEffectHandler}` with `camunda:asyncBefore="true"`, so its effect waits for an `effectResult` stimulus.

## Models

| Model | What it holds |
|---|---|
| [rework-loop](rework-loop.bpmn) | An Exclusive merge, the Sub-Process *Assess* around the User Task *Inspect damage*, the Service Task *Price repair*, the User Task *Review quote*, and a Choice that returns to the merge on `${decision == 'rework'}`. |
| [automatic-loop](automatic-loop.bpmn) | An Exclusive merge, a plain Task whose output mapping stores `${n + 1}` in `n`, and a Choice that returns to the merge on `${n < limit}` before the User Task *Report*. The cycle holds no wait and no script. |
| [automatic-loop-tail](automatic-loop-tail.bpmn) | The automatic-loop cycle, whose exit passes a Choice that runs no, one or two plain Tasks on `${tail == 1}` and `${tail == 2}` before *Report*, so a start's micro-step count can be set one at a time. |
| [automatic-loop-waiting-branch](automatic-loop-waiting-branch.bpmn) | The automatic-loop cycle, whose return passes a Parallel Gateway that also starts a User Task *Review*, so every iteration leaves one more open wait. |

## Schedules

| Schedule | Model | Case it separates |
|---|---|---|
| [two-reworks-with-stale-commands](rework-loop-two-reworks-with-stale-commands.scenario.json) | rework-loop | Two rework decisions and a final approval; after each rework the first iteration's *Inspect damage*, *Price repair* and *Review quote* identities are used once again while the later iteration's occurrence is open. |
| [short-burst](automatic-loop-short-burst.scenario.json) | automatic-loop | `limit` is 3, so the automatic cycle runs a few times before *Report*. |
| [long-burst](automatic-loop-long-burst.scenario.json) | automatic-loop | `limit` is 2000, so the automatic cycle runs far more times in one resumption. |
| [tail-at-closure-bound](automatic-loop-tail-at-closure-bound.scenario.json) | automatic-loop-tail | `limit` 33332 and `tail` 1 make the start's closure exactly `Step.closureBound` units after the start's own micro-step, so it commits. |
| [tail-beyond-closure-bound](automatic-loop-tail-beyond-closure-bound.scenario.json) | automatic-loop-tail | `limit` 33332 and `tail` 2 make it one unit longer, so the kernel refuses the start (`unsupported "closure-bound"`). |
| [waiting-branch-at-work-bound](automatic-loop-waiting-branch-at-work-bound.scenario.json) | automatic-loop-waiting-branch | `limit` 1413 keeps the closure's scanned state entries within `Step.closureWorkBound`, so the start commits with 1412 open *Review* tasks. |
| [waiting-branch-beyond-work-bound](automatic-loop-waiting-branch-beyond-work-bound.scenario.json) | automatic-loop-waiting-branch | `limit` 1414 is the first iteration count whose closure scans more, so the kernel refuses the start (`unsupported "closure-bound"`) far below the micro-step bound. |

The row's declared limit is `Step.closureBound`, 100000 units in one closure after the input's own micro-step, which this model reaches at about 33000 iterations (about three micro-steps an iteration, measured 2026-11-10). No schedule runs far beyond the bound: the tail pair witnesses the refusal one unit past it, and a 50000-iteration schedule, once kept beside it, broke a hosted CIB evidence retake on the 30 s scenario deadline (Verify run 50456650943, 2026-12-19, against about 13 s measured alone). The automatic-loop-tail model takes 3 micro-steps an iteration, 4 around the cycle, the start's own among them, and `tail` after it (measured 2026-12-12 by moving the bound one micro-step either way; 5 around the cycle before the begin pipeline, R-69, opened the instance's Event Sub-Process starts in the start Event's begin), so its two schedules are one unit apart across the bound. They were re-cut from `tail` 0 and 1 on 2026-12-20, when the bound came to count the units after the input's own micro-step and to refuse only a unit about to run: the kernel had refused a closure ending at rest one unit early (measured the same day by moving the bound one unit either way). The work bound pair is the boundary between two iteration counts, since one iteration adds a growing number of scanned entries. The work bound pair carries retained CIB evidence (Verify run 43370273960): the at-bound schedule agrees, and CIB commits the beyond-bound one, which [CIB-LIM-0016](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-lim-0016-pinned-cib-runs-an-automatic-burst-beyond-the-kernels-closure-limit) owns. The tail pair's retained evidence answers the schedules before the 2026-12-20 re-cut (Verify run 49036648641), where CIB commits both, so the at-bound schedule agrees and CIB-LIM-0016 owns the beyond-bound one; it is retaken for the re-cut schedules by a `replace_cib_evidence` Verify run.

The schedules carry no expected state; the retained CIB evidence is the answer.
