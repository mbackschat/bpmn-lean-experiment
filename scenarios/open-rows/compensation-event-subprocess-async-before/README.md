# Compensation Event Sub-Processes marked asyncBefore

Answer-free witnesses for risk row R-07 of the [conformance risk register](../../../docs/kernel/CONFORMANCE-RISK-REGISTER.md), under the asynchronous-continuation row [PC-AUTO-03](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list) and the Compensation Event Sub-Process row [PC-COMPENSATION-05](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list): a Compensation Event Sub-Process's `camunda:asyncBefore`. CIB starts such a handler by `executeActivity` (`CompensationEventHandler.java:70-71`), whose create-scope step is asynchronous where the activity is (`PvmAtomicOperationActivityStartCreateScope.java:30`), so the compensating execution waits for a job before the Event Sub-Process's scope exists, unlike a Compensation Activity's handler, whose marks CIB ignores ([CIB-LIM-0042](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-lim-0042--cib-ignores-the-asynchronous-continuation-of-a-boundary-compensation-handler)). The kernel stands that job in the handler's context, on the Event Sub-Process's job counter, and begins the handler when the job runs (`State.openHandlerJob`, `JobPhase.handler`). The schedules carry no expected state and no expected key; the retained CIB evidence is the answer. A stimulus the run rejects is evidence too. The models are project-authored MIT source under the `cibseven-2.2.0` profile with no source overlay.

## Models

| Model | Shape |
|---|---|
| [handler-job](handler-job.bpmn) | The Sub-Process `SubProcess_Group` runs `UserTask_Task` and holds the Compensation Event Sub-Process `EventSubProcess_Undo`, marked `camunda:asyncBefore`, which runs `UserTask_Undo`. After the group, `UserTask_Pause` leads to the untargeted throw `IntermediateThrow_First`, then `UserTask_Between` to a second untargeted throw `IntermediateThrow_Second`, then `UserTask_After`. |
| [handler-job-interrupted](handler-job-interrupted.bpmn) | The group and an untargeted throw inside the Sub-Process `SubProcess_Outer`, whose interrupting `PT1H` Timer boundary `Timer_Outer` leads to `UserTask_Interrupted`. |
| [handler-job-failure](handler-job-failure.bpmn) | As `handler-job` with one throw, but the Event Sub-Process meets the Exclusive Gateway `Gateway_Route`, whose two conditions are `${false}` and which has no default. |
| [handler-job-twice](handler-job-twice.bpmn) | After the group, `UserTask_Decide` leads to `Gateway_Again`, whose flow `${again}` runs the group again and whose default leads to one untargeted throw and `UserTask_After`. |

## Schedules

| Schedule | Model | Journey | Question it separates |
|---|---|---|---|
| [job-runs-handler](job-runs-handler.scenario.json) | handler-job | `UserTask_Task` and `UserTask_Pause` complete; `UserTask_Undo` is attempted before the job runs; the Event Sub-Process's job runs as activation 1; then `UserTask_Undo`, `UserTask_Between` and `UserTask_After` complete. | Does the throw leave a job in place of the handler, does the handler begin only in the job's run, and does the second throw find nothing left to compensate? |
| [job-interrupted](job-interrupted.scenario.json) | handler-job-interrupted | `UserTask_Task` completes, so the throw leaves the job; `Timer_Outer` fires at one hour; then `UserTask_Interrupted` completes. | Does the interruption remove the waiting job with the throw it serves, before the handler begins? |
| [job-failure](job-failure.scenario.json) | handler-job-failure | `UserTask_Task` completes; the job runs three times. The scenario's incidents are cancellable. | Does the handler's failure in the job's run fail the job, its retries counting down and its incident opening at zero? |
| [two-records](two-records.scenario.json) | handler-job-twice | The group runs twice (`again` true, then false), so one throw meets two records; each job is run as activation 1, then 2, each followed by its `UserTask_Undo`, then `UserTask_After`. | How many jobs stand at once for two records of one Event Sub-Process, and in which order are they numbered and run? |

## Notes for target runners

- The handler's job publishes the side `before` and no flow. Its wait's identity is `role: job` on the Event Sub-Process's element, so a `timerFire` addresses it with `role: job`.
- `two-records` addresses the jobs in the order the kernel stands them, one at a time. CIB stands both records' jobs in the throwing command ([CIB-DEV-0011](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-dev-0011--cib-starts-every-compensation-handler-of-one-trigger-at-once)), so its answer is expected to differ first after `s05`, two job waits where the kernel publishes one.
- CIB's answer decides which waits stand, under which identity, and which stimuli are rejected; the schedules encode neither.
