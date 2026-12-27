# What a Service Task's later runs do again

This directory serves [PC-AUTO-03](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list), whose technical failure, retry and incident the [work semantics](../../../docs/kernel/semantics/WORK-SEMANTICS-SPEC.md#incidents) own: what CIB Seven `2.2.0` evaluates, arms and calls again when an `asyncBefore` Service Task's job runs a second time after a failed run was rolled back, and what an interruption meets between two runs. It widens [CibSevenRetryReadTimeTest](../../../runners/cibseven/src/test/java/org/bpmnlean/cibseven/CibSevenRetryReadTimeTest.java), which holds that each run evaluates the input mapping and reads the scope anew ([CIB-OP-0013](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-op-0013--the-arguments-of-an-asynchronous-effect-wait-are-not-observable-through-cibs-public-api-before-its-job-runs)), and it feeds the later-run part of R-23 in the [conformance risk register](../../../docs/kernel/CONFORMANCE-RISK-REGISTER.md#verdicts). The schedules are answer-free: the retained CIB answer supplies every expected result. The profile is `cibseven-2.2.0` with no source overlay.

In every model `ServiceTask_Charge` is the task whose job runs more than once, and `UserTask_Close` follows it, so that its completion is a visible wait. An output parameter shows what the task's own scope held as it left: `y` copies the mapped `k`, and `z` copies `x`.

| Model | What it holds |
|---|---|
| [mapped-exit](mapped-exit.bpmn) | the input `k` from `${x}` and the output `y` from `${k}` |
| [start-listener-writes](start-listener-writes.bpmn) | the same, the output `z` from `${x}`, and a start listener that adds 10 to `x` |
| [start-listener-raises](start-listener-raises.bpmn) | a start listener that throws an ordinary exception when `mode` is `fail` and a BPMN Error when it is `raise`, and an Error boundary for that code to `UserTask_Recover` |
| [mapping-raises](mapping-raises.bpmn) | the same script as the source of the input `k`, with the same boundary |
| [conditional-boundary](conditional-boundary.bpmn) | an interrupting Conditional boundary `${x == 'stop'}` to `UserTask_Stopped` |
| [interrupting-event-subprocess](interrupting-event-subprocess.bpmn) | `mapped-exit` in a Process with an interrupting Message Event Sub-Process whose handler is `UserTask_Stopped` |
| [end-listener-alone](end-listener-alone.bpmn), [end-listener-beside](end-listener-beside.bpmn) | the same Event Sub-Process and an end listener on the task that sets `ended`, once as the Process's only work and once beside `UserTask_Beside` |
| [compensated-pair](compensated-pair.bpmn) | the task, which reads `x`, beside `UserTask_Price`, which writes it; once both are done a throw compensates both, and each handler appends its letter to `undone` |
| [loop-instance-job](loop-instance-job.bpmn) | a sequential loop over `items` with `camunda:asyncBefore` on the loop, so each instance is a job, and an end listener that appends the element to `seen` |
| [loop-body-job](loop-body-job.bpmn) | the same loop with `camunda:asyncBefore` on the task, so its body is one job, beside `UserTask_Correct`, which writes `items` |

| Schedule | Model | What it separates |
|---|---|---|
| [source-corrected-under-an-outer-name](source-corrected-under-an-outer-name.scenario.json) | mapped-exit | `x` changes between a failed and a successful run while the Process holds a `k` of its own: `y` tells a renewed local from the first run's and from the Process's |
| [source-removed-then-restored](source-removed-then-restored.scenario.json) | mapped-exit | `x` is removed between two runs, restored during the incident and the incident retried: a mapping that fails in a later run against one evaluated once |
| [listener-writes-in-each-run](listener-writes-in-each-run.scenario.json) | start-listener-writes | whether the first run's listener write survives the failure, and which of the mapping, the listener and the task reads the older `x` |
| [listener-fails-then-raises](listener-fails-then-raises.scenario.json) | start-listener-raises | a listener that fails in the second run and raises in the third |
| [mapping-fails-then-raises](mapping-fails-then-raises.scenario.json) | mapping-raises | the same failure and the same BPMN Error out of the mapping, then a repair |
| [condition-true-between-runs](condition-true-between-runs.scenario.json) | conditional-boundary | a condition that becomes true between two runs: whether the write or the next run fires the boundary |
| [interrupted-at-the-incident](interrupted-at-the-incident.scenario.json) | interrupting-event-subprocess | an interruption at zero retries, then the incident's retry: what remains of the incident, and whether the output mapping writes |
| [end-listener-interrupted-alone](end-listener-interrupted-alone.scenario.json), [end-listener-interrupted-beside](end-listener-interrupted-beside.scenario.json) | end-listener-alone, end-listener-beside | an interruption between two runs, where the only difference is a second token: whether a task that waits for its job runs its end listener |
| [compensated-after-a-later-run](compensated-after-a-later-run.scenario.json) | compensated-pair | the task runs and fails first, `UserTask_Price` completes, the task's second run completes: whether the first run or the completion orders the undo |
| [loop-instance-corrected-collection](loop-instance-corrected-collection.scenario.json) | loop-instance-job | `items` changes between two runs of the first instance: which element each instance sees |
| [loop-body-corrected-collection](loop-body-corrected-collection.scenario.json) | loop-body-job | the second instance fails and `items` changes before the body's job runs again: which instances and elements run again |

Notes for the target runners:

- Several schedules answer a run with a `success` that the run may never reach, because its mapping or listener fails first; the run's outcome is the answer.
- In `loop-body-corrected-collection` the body's job calls the delegate inside a `timerFire`, so CIB consumes the four results in document order there. A target that stands an effect per instance takes them as separate inputs.
- An external task's later attempts are not here: the runner refuses a worker's technical failure, whose retry count the scenario form does not state.
