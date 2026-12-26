# Event Sub-Process `asyncBefore` jobs

Answer-free witnesses for an Event Sub-Process's own `asyncBefore` mark (R-06) of the [conformance risk register](../../../docs/kernel/CONFORMANCE-RISK-REGISTER.md), under the asynchronous-continuation row [PC-AUTO-03](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list). Each model marks an Event Sub-Process with `camunda:asyncBefore`; each schedule fires its start, runs the Event Sub-Process's job with a `timerFire` stimulus of `role: "job"` keyed on the Event Sub-Process, and completes the work behind it. Every schedule asks what the firing commits before the job runs, and what can happen while the job waits. No model carries a payload: the triggered-scope payload under this mark is [event-subprocess-async-payload](../event-subprocess-async-payload/README.md)'s question. The schedules carry no expected state; the retained CIB evidence is the answer. The models are project-authored MIT source under the `cibseven-2.2.0` profile with no source overlay.

## Models

| Model | What it holds |
|---|---|
| [interrupting-message](interrupting-message.bpmn) | A None Start, the Human Task `Register` and a None End, and the Event Sub-Process `Amend` marked `asyncBefore`, whose interrupting Message start `Start_Amended` (`order-amended`) leads to the Human Task `Revise`. |
| [non-interrupting-message](non-interrupting-message.bpmn) | The same with the non-interrupting Message start `Start_Amended`. |
| [interrupting-timer](interrupting-timer.bpmn) | A None Start, `Register` and a None End, and the Event Sub-Process `Expire` marked `asyncBefore`, whose interrupting Timer start `Start_Expired` (`PT1H`) leads to the Human Task `Chase`. |
| [nested-host-boundary](nested-host-boundary.bpmn) | The Sub-Process `Stage` holding `Register` and the interrupting `Amend` of interrupting-message, with the interrupting Message boundary `Boundary_Cancelled` (`stage-cancelled`) on `Stage`. |
| [second-interrupting](second-interrupting.bpmn) | The non-interrupting `Amend` of non-interrupting-message beside the unmarked Event Sub-Process `Cancel`, whose interrupting Message start `Start_Cancelled` (`order-cancelled`) leads to the Human Task `Close`. |
| [both-marked](both-marked.bpmn) | interrupting-message with its start `Start_Amended` marked `asyncBefore` as well. |
| [non-interrupting-timer](non-interrupting-timer.bpmn) | A None Start, `Register` and a None End, and the Event Sub-Process `Remind` marked `asyncBefore`, whose non-interrupting Timer start `Start_Reminded` (`R2/PT1H`) leads to the Human Task `Nudge`. |
| [error-marked](error-marked.bpmn) | The None Start, `Register` and the Error End `End_Rejected` (`rejected`), and the Event Sub-Process `Recover` marked `asyncBefore`, whose interrupting Error start `Start_Recovering` catches `rejected` and leads to the Human Task `Repair`. |
| [thrown-by-end](thrown-by-end.bpmn) | A None Start, `Register` and the Signal End `End_Amended` (`order-amended`), and the Event Sub-Process `Amend` marked `asyncBefore`, whose interrupting Signal start `Start_Amended` catches `order-amended` and leads to the Human Task `Revise`. |
| [thrown-by-end-unmarked](thrown-by-end-unmarked.bpmn) | thrown-by-end without the mark on `Amend`. |
| [thrown-before-work](thrown-before-work.bpmn) | thrown-by-end with the Intermediate Signal throw `Throw_Amended` in the End's place, followed by the Human Task `Ship` and a None End. |
| [thrown-in-stage](thrown-in-stage.bpmn) | The Sub-Process `Stage` holding `Register` and `End_Amended`, then `Ship` and a None End, with thrown-by-end's marked `Amend` in the Process. |
| [thrown-beside-handler-in-stage](thrown-beside-handler-in-stage.bpmn) | thrown-in-stage with the marked `Amend` inside `Stage`. |

## Schedules

| Schedule | Model | Question |
|---|---|---|
| [interrupting-message](interrupting-message.scenario.json) | interrupting-message | `order-amended` is delivered: is `Register` gone before the job runs, and does `Revise` stand only after it. `Revise` is then completed. |
| [non-interrupting-message-twice](non-interrupting-message-twice.scenario.json) | non-interrupting-message | `order-amended` is delivered twice: does each delivery stand its own job beside `Register`, activations 1 and 2. Both jobs run, then both `Revise` and `Register` are completed. |
| [interrupting-timer](interrupting-timer.scenario.json) | interrupting-timer | `Start_Expired` fires at one hour: is `Register` gone before the job runs. The job runs and `Chase` is completed. |
| [nested-host-boundary](nested-host-boundary.scenario.json) | nested-host-boundary | `order-amended` is delivered inside `Stage`, then `stage-cancelled` to `Stage`'s boundary while the job waits: does the boundary still fire. A run of the job is attempted and `Revise` completed. After the first delivery the only open wait is `Amend`'s job, and the delivery to the boundary is `rejected`, which answers the question. Which End the Process reaches is not carried. |
| [second-interrupting](second-interrupting.scenario.json) | second-interrupting | `order-amended` stands `Amend`'s job, then `order-cancelled` fires `Cancel`: is the waiting job gone. A run of `Amend`'s job is attempted and `Close` completed. |
| [both-marked](both-marked.scenario.json) | both-marked | `order-amended` is delivered: does the Event Sub-Process's job stand first and the start's only after it ran. Both jobs run in that order and `Revise` is completed. |
| [non-interrupting-timer](non-interrupting-timer.scenario.json) | non-interrupting-timer | `Start_Reminded` fires at one hour and again at two, each firing's job of `Remind` run after it: does each firing stand one job beside `Register`, the first while the Timer's last cycle stays armed. Both `Nudge` and `Register` are then completed. |
| [error-marked](error-marked.scenario.json) | error-marked | Completing `Register` throws `rejected`: does `Recover`'s job stand in the process instance, `Register`'s path gone. The job runs and `Repair` is completed. |
| [thrown-by-end](thrown-by-end.scenario.json) | thrown-by-end | Completing `Register` reaches the End that throws `order-amended`: does `Amend`'s job stand after the command, or has the thrower's end ended the Process. A run of the job is attempted and `Revise` completed. |
| [thrown-by-end-unmarked](thrown-by-end-unmarked.scenario.json) | thrown-by-end-unmarked | The control: does `Revise` stand after the command that threw. It is then completed. |
| [thrown-before-work](thrown-before-work.scenario.json) | thrown-before-work | Completing `Register` reaches the throw: is `Ship` ever entered, and does `Amend`'s job stand. A run of the job is attempted and `Revise` completed. |
| [thrown-in-stage](thrown-in-stage.scenario.json) | thrown-in-stage | Completing `Register` throws from inside `Stage` to the Process's `Amend`: is `Stage` gone with `Ship` never entered, and does the job stand. The job runs and `Revise` is completed. |
| [thrown-beside-handler-in-stage](thrown-beside-handler-in-stage.scenario.json) | thrown-beside-handler-in-stage | Completing `Register` throws inside `Stage`: does `Amend`'s job stand in `Stage`, or does `Stage` leave to `Ship` at once. A run of the job is attempted, then `Revise` and `Ship` completed. |

## Notes for the target runners

- The job stimulus is a `timerFire` of `role: "job"` on the Event Sub-Process, at the logical time of the firing, as the [start jobs](../start-before-job/README.md) key theirs. A stimulus the run rejects is evidence too.
- The CIB runner publishes a Message, Signal, Conditional or Timer Event Sub-Process's `asyncBefore` job as a job wait (`CibSevenOpenWaitProjector#continuation`). The kernel cancels the reservation of a non-interrupting Timer whose firing closes the Timer, as for a start's and a boundary's mark (R-37), and refuses an Error Event Sub-Process's mark at admission (`job.asynchronous.eventSubProcess`); CIB's answers record what a later admission must stand.
- The CIB runner publishes an Event Sub-Process's start Event's `asyncBefore` job as a job wait too (R-37, 2026-12-19). both-marked's retained answer, taken while the runner still crossed that mark and released the start's job inside the command that stood it, was dropped with that change and retaken by Verify run 50456650943, where the kernel agrees with CIB.
- In the five thrown models the Process throws the Signal its own handler catches. A schedule goes on past a point where the Process may have ended, so that either course is recorded.
