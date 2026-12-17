# Process start `asyncBefore` jobs

Answer-free witnesses for the process start's `asyncBefore` mark (R-37) of the [conformance risk register](../../../docs/kernel/CONFORMANCE-RISK-REGISTER.md), under the asynchronous-continuation row [PC-AUTO-03](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list). Each model marks the start Event of the instance a scenario starts with `camunda:asyncBefore`, and each schedule starts the instance, runs the start's job with a `timerFire` stimulus of `role: "job"` keyed on the start, and completes the work behind it. Every schedule asks one question about what stands, or can happen, while the start's job waits. The schedules carry no expected state; the retained CIB evidence is the answer. The models are project-authored MIT source under the `cibseven-2.2.0` profile with no source overlay.

## Models

| Model | What it holds |
|---|---|
| [none-start](none-start.bpmn) | The None Start `Start_Received` marked `asyncBefore`, the Human Task `Register` and a None End. |
| [message-start](message-start.bpmn) | The Message start `Start_OrderPlaced` (`order-placed`) marked `asyncBefore`, the Human Task `Register` and a None End. |
| [esp-non-interrupting](esp-non-interrupting.bpmn) | The None Start `Start_Received` marked `asyncBefore`, `Register` and a None End, and the Event Sub-Process `Amend` whose non-interrupting Message start `Start_Amended` (`order-amended`) leads to the Human Task `Revise`. |
| [esp-interrupting](esp-interrupting.bpmn) | The same with the interrupting Message start `Start_Amended`. |
| [esp-conditional](esp-conditional.bpmn) | The None Start `Start_Received` marked `asyncBefore`, `Register` and a None End, and the Event Sub-Process `Escalate` whose non-interrupting Conditional start `Start_Overdue` (`${overdue == true}`, variable `overdue`) leads to the Human Task `Chase`. |

## Schedules

| Schedule | Model | Question |
|---|---|---|
| [none-start](none-start.scenario.json) | none-start | Which waits stand after the start, and which after the job ran. `Register` is then completed. |
| [none-start-variables](none-start-variables.scenario.json) | none-start | The start gives `orderNumber` and `express`: are they visible while the job waits. |
| [message-start-variables](message-start-variables.scenario.json) | message-start | The start by `order-placed` carries `orderNumber`: is it visible while the job waits. |
| [esp-non-interrupting](esp-non-interrupting.scenario.json) | esp-non-interrupting | `order-amended` is delivered to `Start_Amended` while the job waits, then the job runs: can the Event Sub-Process fire while the job waits, and does the job still run afterwards. `Revise` and `Register` are then completed. |
| [esp-interrupting](esp-interrupting.scenario.json) | esp-interrupting | The same delivery to the interrupting start, then a run of the job is attempted: is the job gone afterwards. `Revise` is then completed. |
| [esp-conditional](esp-conditional.scenario.json) | esp-conditional | The start gives `overdue` as true, which the Conditional start already satisfies: does the Event Sub-Process start at the start or only when the job runs. `Chase` and `Register` are then completed. |

## Notes for the target runners

- The job stimulus is a `timerFire` of `role: "job"` on the start, activation 1, at logical time 0, as the [boundary jobs](../boundary-before-jobs/README.md) key theirs. A stimulus the run rejects is evidence too.
- The CIB runner publishes the job of the root instance's start as a job wait (`CibSevenOpenWaitProjector#continuation`); it still crosses an Event Sub-Process's start, a Sub-Process's and a called process's, which the kernel begins without a job, so no schedule here asks about a called process's start.
- A Message start's variables travel as the `variables` of the `start` stimulus, which CIB's correlation carries into the instance (`CibSevenStarts`); a payload would have no CIB form.
- The kernel refuses the mark under every profile (`job.asynchronous.start`), so no schedule here carries a kernel answer.
