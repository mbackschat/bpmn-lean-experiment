# Multi-Instance instances counted by their own asyncAfter jobs

Answer-free witnesses for risk row R-04 of the [conformance risk register](../../../docs/kernel/CONFORMANCE-RISK-REGISTER.md), under the asynchronous-continuation row [PC-AUTO-03](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list): a Multi-Instance loop's `camunda:asyncAfter`, which CIB puts on the inner activity `<id>` rather than on its body `<id>#multiInstanceBody` (`BpmnParse.java:2412-2426`). The inner activity has no transition of its own, so its completion defers `ACTIVITY_END` to a job (`PvmAtomicOperationActivityEnd.java:41-43`), whose run ends the instance in its body: the body counts it, evaluates the completion condition and, for a sequential loop, starts the next instance (`ParallelMultiInstanceActivityBehavior.java`, `SequentialMultiInstanceActivityBehavior.java:47-59`). The kernel stands that job on an anchor on the element's job counter in the instance's scope occurrence, which the body's own jobs share (R-02). The schedules carry no expected state and no expected key; the retained CIB evidence is the answer. A stimulus the run rejects is evidence too. The models are project-authored MIT source under the `cibseven-2.2.0` profile with no source overlay.

## Models

| Model | Loop | Beyond the loop |
|---|---|---|
| [parallel-user](parallel-user.bpmn) | parallel User Task `UserTask_Review`, `loopCardinality` `${count}`, loop `camunda:asyncAfter` | completion condition `${nrOfCompletedInstances >= quorum}`; then the User Task `UserTask_Publish` |
| [sequential-user](sequential-user.bpmn) | the same, sequential | the same |
| [body-and-instance](body-and-instance.bpmn) | as parallel-user | `camunda:asyncAfter` on `UserTask_Review` itself too, which CIB puts on the body |
| [parallel-sub-process](parallel-sub-process.bpmn) | parallel embedded Sub-Process `SubProcess_Item`, `loopCardinality` `${count}`, loop `camunda:asyncAfter` | its User Task `UserTask_Inspect`; no completion condition |
| [collection-user](collection-user.bpmn) | parallel `UserTask_Review` over the collection `items`, element variable `item`, loop `camunda:asyncAfter` | completion condition `${ok}` |
| [parallel-service](parallel-service.bpmn) | parallel Service Task `ServiceTask_Notify` (the probe effect), `loopCardinality` `${count}`, loop `camunda:asyncAfter` | then `UserTask_Publish` |
| [parallel-call](parallel-call.bpmn) | parallel Call Activity `CallActivity_Review` of `Process_Review`, whose User Task is `UserTask_Check`, `loopCardinality` `${count}`, loop `camunda:asyncAfter` | then `UserTask_Publish` |
| [parallel-boundary](parallel-boundary.bpmn) | as parallel-user, without a completion condition | an interrupting Message boundary `BoundaryEvent_Quit` on `UserTask_Review`, leading to `UserTask_Handle` |

## Schedules

| Schedule | Model | Case it exercises |
|---|---|---|
| [parallel-out-of-order](parallel-out-of-order.scenario.json) | parallel-user | `count = 3`, `quorum = 3`: instances 3 and 1 are completed, then the jobs are run as activations 2 and 1, instance 2 completed and its job, activation 3, run |
| [parallel-withdrawn-by-condition](parallel-withdrawn-by-condition.scenario.json) | parallel-user | `count = 3`, `quorum = 1`: instances 2 and 1 are completed and activation 2's job is run, which satisfies the condition while activation 1's job waits; then activation 1's job is run and instance 3 completed |
| [sequential-in-order](sequential-in-order.scenario.json) | sequential-user | `count = 3`, `quorum = 3`: each instance is completed and its job run in turn |
| [sequential-early-stop](sequential-early-stop.scenario.json) | sequential-user | `count = 3`, `quorum = 1`: the first instance's job satisfies the condition; then instance 2 is completed |
| [body-then-instances](body-then-instances.scenario.json) | body-and-instance | `count = 2`, `quorum = 2`: instances 2 and 1 are completed, their jobs run as activations 2 and 1, then the body's job as activation 3 |
| [sub-process-out-of-order](sub-process-out-of-order.scenario.json) | parallel-sub-process | `count = 3`: the instances' `UserTask_Inspect` are completed as activations 2, 3, then 1, and the instances' jobs run as activations 3, 1, then 2 |
| [collection-in-order](collection-in-order.scenario.json) | collection-user | `items = [a, b]`, `ok = false`: instances 2 and 1 are completed, their jobs run as activations 1 and 2 |
| [instance-job-failure](instance-job-failure.scenario.json) | collection-user | `items = [a, b]`, `ok` the String `maybe`, so the completion condition yields no Boolean: instance 1 is completed and its job run three times, then instance 2 completed and its job run twice; the scenario's incidents are cancellable |
| [service-out-of-order](service-out-of-order.scenario.json) | parallel-service | `count = 2`: the effects of instances 2 and 1 succeed, then the jobs are run as activations 2 and 1 |
| [call-out-of-order](call-out-of-order.scenario.json) | parallel-call | `count = 2`: the called instances' `UserTask_Check` are completed for instances 2 and 1, then the jobs are run as activations 2 and 1 |
| [boundary-while-jobs-wait](boundary-while-jobs-wait.scenario.json) | parallel-boundary | `count = 3`: instances 2 and 1 are completed, so two jobs wait beside instance 3; the boundary's Message interrupts the loop, then activation 1's job is run and `UserTask_Handle` completed |

## Notes for target runners

- An instance's job publishes no flow and the side `instanceAfter`. Its wait's identity is `role: job` on the element's job counter, numbered in the order the jobs were created, which the body's own jobs share (`body-then-instances`), so a `timerFire` addresses it with `role: job`.
- `parallel-out-of-order` and `sub-process-out-of-order` separate a numbering by creation from one by item order: the first job is the third instance's in the first and the second instance's in the second.
- `parallel-withdrawn-by-condition` and `sequential-early-stop` show whether the completion condition is read only when the job runs: an instance completed before the condition holds keeps its job until then.
- `service-out-of-order` and `call-out-of-order` stand the job after an effect host's and a Call's instance; the called instances are addressed by the kernel's identity, as in [multi-instance-call-activity](../multi-instance-call-activity/README.md).
- `boundary-while-jobs-wait` shows whether an interruption of the body withdraws the instances' waiting jobs with it.
- CIB's answer decides which waits stand, under which identity, and which stimuli are rejected; the schedules encode neither.
