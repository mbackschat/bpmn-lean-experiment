# Start Event jobs

Answer-free witnesses for a start Event's `asyncBefore` and `asyncAfter` marks (R-37) of the [conformance risk register](../../../docs/kernel/CONFORMANCE-RISK-REGISTER.md), under the asynchronous-continuation row [PC-AUTO-03](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list). Each model marks a start Event with `camunda:asyncBefore`, the start of the instance a scenario starts, a Sub-Process's start or a called process's start, or with `camunda:asyncAfter` (after-marked). Each schedule starts the instance, runs the start's job with a `timerFire` stimulus of `role: "job"` keyed on the start, and completes the work behind it. Every schedule asks one question about what stands, or can happen, while the start's job waits. The schedules carry no expected state; the retained CIB evidence is the answer. The models are project-authored MIT source under the `cibseven-2.2.0` profile with no source overlay.

## Models

| Model | What it holds |
|---|---|
| [none-start](none-start.bpmn) | The None Start `Start_Received` marked `asyncBefore`, the Human Task `Register` and a None End. |
| [message-start](message-start.bpmn) | The Message start `Start_OrderPlaced` (`order-placed`) marked `asyncBefore`, the Human Task `Register` and a None End. |
| [esp-non-interrupting](esp-non-interrupting.bpmn) | The None Start `Start_Received` marked `asyncBefore`, `Register` and a None End, and the Event Sub-Process `Amend` whose non-interrupting Message start `Start_Amended` (`order-amended`) leads to the Human Task `Revise`. |
| [esp-interrupting](esp-interrupting.bpmn) | The same with the interrupting Message start `Start_Amended`. |
| [esp-conditional](esp-conditional.bpmn) | The None Start `Start_Received` marked `asyncBefore`, `Register` and a None End, and the Event Sub-Process `Escalate` whose non-interrupting Conditional start `Start_Overdue` (`${overdue == true}`, variable `overdue`) leads to the Human Task `Chase`. |
| [esp-conditional-interrupting](esp-conditional-interrupting.bpmn) | The same with the interrupting Conditional start `Start_Overdue`. |
| [esp-timer](esp-timer.bpmn) | The None Start `Start_Received` marked `asyncBefore`, `Register` and a None End, and the Event Sub-Process `Remind` whose non-interrupting Timer start `Start_Reminded` (`PT1H`) leads to the Human Task `Nudge`. |
| [esp-signal](esp-signal.bpmn) | The same with the Event Sub-Process `Recall`, whose non-interrupting Signal start `Start_Recalled` (`order-recall`) leads to the Human Task `Check`. |
| [subprocess-start](subprocess-start.bpmn) | A None Start, the embedded Sub-Process `Handle` whose None Start `Start_Handled` is marked `asyncBefore` and leads to the Human Task `Register`, then the Human Task `Confirm` and a None End. |
| [after-marked](after-marked.bpmn) | The None Start `Start_Received` marked `asyncAfter`, the Human Task `Register` and a None End. |
| [called-start](called-start.bpmn) | A None Start, the Call Activity `Check` calling `Process_CalledStartCallee`, then `Register` and a None End; the called process's None Start `Start_Assessing` is marked `asyncBefore` and leads to the Human Task `Assess`. |

## Schedules

| Schedule | Model | Question |
|---|---|---|
| [none-start](none-start.scenario.json) | none-start | Which waits stand after the start, and which after the job ran. `Register` is then completed. |
| [none-start-variables](none-start-variables.scenario.json) | none-start | The start gives `orderNumber` and `express`: are they visible while the job waits. |
| [message-start-variables](message-start-variables.scenario.json) | message-start | The start by `order-placed` carries `orderNumber`: is it visible while the job waits. |
| [esp-non-interrupting](esp-non-interrupting.scenario.json) | esp-non-interrupting | `order-amended` is delivered to `Start_Amended` while the job waits, then the job runs: can the Event Sub-Process fire while the job waits, and does the job still run afterwards. `Revise` and `Register` are then completed. |
| [esp-interrupting](esp-interrupting.scenario.json) | esp-interrupting | The same delivery to the interrupting start, then a run of the job is attempted: is the job gone afterwards. `Revise` is then completed. |
| [esp-conditional](esp-conditional.scenario.json) | esp-conditional | The start gives `overdue` as true, which the Conditional start already satisfies: does the Event Sub-Process start at the start or only when the job runs. `Chase` and `Register` are then completed. |
| [esp-conditional-interrupting](esp-conditional-interrupting.scenario.json) | esp-conditional-interrupting | The same start: does the job's run interrupt the root before `Start_Received` begins, so that `Register` never opens. `Chase` is then completed. |
| [esp-timer](esp-timer.scenario.json) | esp-timer | `Start_Reminded` fires at one hour while the job waits, then the job runs: does the Timer stand beside the job and fire before it ran. `Nudge` and `Register` are then completed. |
| [esp-signal](esp-signal.scenario.json) | esp-signal | `order-recall` is delivered to `Start_Recalled` while the job waits, then the job runs: does the Signal subscription stand beside the job. `Check` and `Register` are then completed. |
| [subprocess-start](subprocess-start.scenario.json) | subprocess-start | Which waits stand once `Handle` is entered: does `Start_Handled`'s job stand inside it, and does its run open `Register`. `Register` and `Confirm` are then completed. |
| [after-marked](after-marked.scenario.json) | after-marked | Which waits stand after the start: does the start's `after` job stand on its flow, the start completed, and does its run open `Register`. `Register` is then completed. |
| [called-start](called-start.scenario.json) | called-start | Which waits stand once `Check` called the process: does `Start_Assessing`'s job stand in the called instance, and does its run open `Assess`. `Assess` and `Register` are then completed. |

## Notes for the target runners

- The job stimulus is a `timerFire` of `role: "job"` on the start, activation 1, at logical time 0, as the [boundary jobs](../boundary-before-jobs/README.md) key theirs. A stimulus the run rejects is evidence too.
- The CIB runner publishes every start Event's `asyncBefore` and `asyncAfter` job as a job wait (`CibSevenOpenWaitProjector#continuation`), a Sub-Process's, an Event Sub-Process's and a called process's since R-37's admission (2026-12-19). The called instance of called-start is `call:10:Instance_1:5:Check:1`, as the runner names an instance its Call started.
- A Message start's variables travel as the `variables` of the `start` stimulus, which CIB's correlation carries into the instance (`CibSevenStarts`); a payload would have no CIB form.
- The kernel admits the `asyncBefore` mark but on a called process's start (`job.asynchronous.calledStart`) and refuses every `asyncAfter` (`job.asynchronous.start`), whose jobs' placement no proof covers yet; ten of the twelve schedules with retained evidence agree with it, and `after-marked` and `called-start` are ledgered as its refusals (2026-12-19).
