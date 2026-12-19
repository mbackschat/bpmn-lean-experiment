# Multi-Instance instances that wait behind their own asyncBefore jobs

Answer-free witnesses for risk row R-01 of the [conformance risk register](../../../docs/kernel/CONFORMANCE-RISK-REGISTER.md), under the asynchronous-continuation row [PC-AUTO-03](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list): a Multi-Instance loop's `camunda:asyncBefore`, which CIB puts on the inner activity `<id>` rather than on its body `<id>#multiInstanceBody` (`BpmnParse.java:2412-2426`). The body sets each instance's `loopCounter` and starts it (`MultiInstanceActivityBehavior.java:76-82`), a parallel body all of them at its entry (`ParallelMultiInstanceActivityBehavior.java:41-62`), a sequential one the next at each completion (`SequentialMultiInstanceActivityBehavior.java:47-59`); the inner activity's start stops at its `asyncBefore` and leaves a job (`PvmAtomicOperationActivityStartCreateScope.java:28-44`), whose run begins the instance (`AsyncContinuationJobHandler.java:47-80`). An instance's job wait and the instance its run begins carry one identity, the instance's place in item order (CIB-OP-0008), whichever job runs first. The schedules carry no expected state and no expected key; the retained CIB evidence is the answer. A stimulus the run rejects is evidence too. The models are project-authored MIT source under the `cibseven-2.2.0` profile with no source overlay.

## Models

| Model | Loop | Beyond the loop |
|---|---|---|
| [parallel-user](parallel-user.bpmn) | parallel User Task `UserTask_Review`, `loopCardinality` `${count}`, loop `camunda:asyncBefore` | completion condition `${nrOfCompletedInstances >= quorum}`; then the User Task `UserTask_Publish` |
| [sequential-user](sequential-user.bpmn) | the same, sequential | the same |
| [body-and-instance](body-and-instance.bpmn) | as parallel-user | `camunda:asyncBefore` on `UserTask_Review` itself too, which CIB puts on the body |
| [parallel-boundary](parallel-boundary.bpmn) | parallel `UserTask_Review`, no completion condition | the interrupting Message boundary `BoundaryEvent_Quit` (`quit`) on the loop, routed to the User Task `UserTask_Handle` |
| [parallel-sub-process](parallel-sub-process.bpmn) | parallel embedded Sub-Process `SubProcess_Item` | its User Task `UserTask_Inspect` publishes `position` (`${loopCounter}`) |
| [sub-process-failure](sub-process-failure.bpmn) | as parallel-sub-process | the Sub-Process begins at the Exclusive Gateway `Gateway_Check`, whose condition `${ok}` leads to `UserTask_Inspect` and whose default ends |
| [effect-host-beside](effect-host-beside.bpmn) | a parallel Service Task `ServiceTask_Notify` (the runner's probe effect) and a parallel `UserTask_Review`, each loop marked `camunda:asyncBefore` | the two on the branches of a Parallel Gateway, joined before `UserTask_Publish` |

## Schedules

| Schedule | Model | Case it exercises |
|---|---|---|
| [parallel-out-of-order](parallel-out-of-order.scenario.json) | parallel-user | `count = 3`, `quorum = 3`: the instance jobs are run as activations 3, 1, then 2, each instance completed after its run |
| [parallel-withdrawn-by-condition](parallel-withdrawn-by-condition.scenario.json) | parallel-user | `count = 3`, `quorum = 1`: activation 2's job is run and its instance completed, which satisfies the condition while the other two jobs wait; then activation 1's job is run again |
| [sequential-in-order](sequential-in-order.scenario.json) | sequential-user | `count = 3`, `quorum = 3`: each job is run and its instance completed in turn |
| [sequential-early-stop](sequential-early-stop.scenario.json) | sequential-user | `count = 3`, `quorum = 1`: the first instance's completion satisfies the condition; then activation 2's job is run |
| [parallel-boundary-while-waiting](parallel-boundary-while-waiting.scenario.json) | parallel-boundary | `count = 3`: `quit` is delivered while all three jobs wait; then activation 1's job is run |
| [body-then-instances](body-then-instances.scenario.json) | body-and-instance | `count = 3`, `quorum = 3`: the body's job (`role: job`, activation 1) is run, then the instance jobs as activations 2, 1, then 3 |
| [sub-process-out-of-order](sub-process-out-of-order.scenario.json) | parallel-sub-process | `count = 3`: the instance jobs are run as activations 3, 1, then 2, each instance's `UserTask_Inspect` completed after its run in begin order |
| [instance-job-failure](instance-job-failure.scenario.json) | sub-process-failure | `count = 2`, `ok` the String `maybe`, so the Gateway's condition yields no Boolean: activation 1's job is run three times, then activation 2's once; the scenario's incidents are cancellable |
| [effect-host-beside-staged](effect-host-beside-staged.scenario.json) | effect-host-beside | `count = 2`: the effects and the instance jobs are answered and run interleaved, activation 2 before 1 on each side |

## Notes for target runners

- An instance's job publishes no flow. Its wait's identity is the instance's own, `role: element`, as an effect host's waiting instance's is, so a `timerFire` addresses it without `role: job`; the body's job (`body-then-instances`) keeps `role: job` on the element's job counter.
- `parallel-out-of-order` and `sub-process-out-of-order` separate a numbering by item order from one by begin order: the instance the first run begins is activation 3 by the first and 1 by the second.
- `effect-host-beside-staged` is the control: a Service Task's instances wait as its effects (CIB-EXT-0001), not as jobs of their own.
- CIB's answer decides which waits stand, under which identity, and which stimuli are rejected; the schedules encode neither.
