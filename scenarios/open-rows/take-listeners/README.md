# Take listeners on Sequence Flows

Answer-free witnesses for [PC-ERROR-01](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list), [PC-CONDITION-04](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list) and [PC-AUTO-03](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list), owned by R-65 of the [conformance risk register](../../../docs/kernel/CONFORMANCE-RISK-REGISTER.md#verdicts), and R-18 for a Multi-Instance source: who catches a BPMN Error a `take` listener raises, whether the end listeners of the flow's source run again when nobody does, what the listener's write reaches before the flow's target begins, and how two flows' listeners and targets interleave. A raising listener is a `camunda:script` in JavaScript that throws `org.cibseven.bpm.engine.delegate.BpmnError`, since a JUEL expression cannot throw one. Where an end listener counts its calls, it appends `x` to the process variable `runs`. All models are project-authored MIT source for the `cibseven-2.2.0` profile with no source overlay; every schedule is answer-free.

## Models

| Model | What it holds |
|---|---|
| [take-raise-source-boundary](take-raise-source-boundary.bpmn) | The Sub-Process `Region` with the Human Task `Work`, whose end listener counts, and the Human Task `Next`; the flow between them has a take listener raising `RAISED`. `Work` has the Error boundary `Caught_Work` to `Handler_Work`, and `Region` the Error boundary `Caught_Region` to `Handler_Region`. |
| [take-raise-uncaught](take-raise-uncaught.bpmn) | A Parallel split into `Work` (with the counting end listener), whose flow to `Next` has the raising take listener, and the Human Task `Side`, which keeps the instance running. No Error catcher. |
| [take-raise-async-after](take-raise-async-after.bpmn) | The first model without `Caught_Work`, and with `camunda:asyncAfter` on `Work`. |
| [take-raise-boundary-async-after](take-raise-boundary-async-after.bpmn) | `Region` with the Human Task `Work` and its interrupting Timer boundary `Late` (10 seconds), marked `camunda:asyncAfter`, whose flow to the Human Task `Handle_Late` has the raising take listener; `Region` has the Error boundary `Caught_Region` to `Handler_Region`. |
| [take-write-conditional](take-write-conditional.bpmn) | `Region` with `Work` and `Next`; the flow between them has a take listener that sets `flag` to the start variable `go`, `Next` a start listener that sets `entered` to `yes`, and `Region` the interrupting Conditional boundary `Ready` (`${flag == true}`) to `Handler_Ready`. |
| [take-fork-async-before](take-fork-async-before.bpmn) | The Human Task `Work` leaves by two flows, first to the Human Task `Plain` and then to the Human Task `Queued`, which is `camunda:asyncBefore`. The flows' take listeners append `1` and `2` to `trace`, the tasks' start listeners `p` and `q`. |
| [take-fork-three](take-fork-three.bpmn) | The Human Task `Work` leaves by three flows to the Human Tasks `Task_A`, `Task_B` and `Task_C`, declared and listed in its `outgoing` elements in that order. The flows' take listeners append `1`, `2` and `3` to `trace`, the tasks' start listeners `a`, `b` and `c`. |
| [take-fork-three-pass-through](take-fork-three-pass-through.bpmn) | The same fork from the None Task `Pass`, which `Work` leads to, so the fork runs inside the command that completes `Work`. |
| [take-fork-three-reordered](take-fork-three-reordered.bpmn) | The first fork with `Work`'s `outgoing` elements listing the flows in reverse, `Task_C` first, while the Sequence Flows stay declared `Task_A` first. |
| [take-multi-instance](take-multi-instance.bpmn) | The sequential Multi-Instance Human Task `Work` with a cardinality of 2 and an end listener appending `e` to `trace`, whose flow to the Human Task `Next` has a take listener appending `t`; `Next`'s start listener appends `n`. |
| [take-multi-instance-raise](take-multi-instance-raise.bpmn) | The first model with `Work` a sequential Multi-Instance Human Task with a cardinality of 2 and no end listener. |
| [take-write-raise-uncaught-conditional](take-write-raise-uncaught-conditional.bpmn) | A Parallel split to the Human Task `Work` and to the Conditional catch `Waiting` (`${flag == true}`) before the Human Task `Fired`. The take listener of the flow from `Work` to the Human Task `Next` appends `w` to `runs`, sets `flag` to true and raises `RAISED` when `raise` is true. No Error catcher. |

## Schedules

| Schedule | Model | Question |
|---|---|---|
| [take-raise-source-boundary](take-raise-source-boundary.scenario.json) | take-raise-source-boundary | `Work`, `Handler_Region` and `Handler_Work` are completed: which boundary caught the Error, and how often the end listener ran. |
| [take-raise-uncaught](take-raise-uncaught.scenario.json) | take-raise-uncaught | `Work`, `Next` and `Side` are completed: whether the Error ends only the path, and whether the end listener of `Work` runs a second time, as the source suggests. |
| [take-raise-async-after](take-raise-async-after.scenario.json) | take-raise-async-after | `Work` is completed, its job is run and `Handler_Region` is completed: whether the listener runs in the job and who catches its Error. |
| [take-raise-boundary-async-after](take-raise-boundary-async-after.scenario.json) | take-raise-boundary-async-after | `Late` fires, its job is run and `Handler_Region` is completed: whether a boundary Event source's take listener runs in its job, as an Activity's does, and who catches its Error. |
| [take-write-conditional-true](take-write-conditional-true.scenario.json) | take-write-conditional | `go` is true; `Work`, `Handler_Ready` and `Next` are completed: whether the boundary fires before `Next` begins. |
| [take-write-conditional-false](take-write-conditional-false.scenario.json) | take-write-conditional | The same stimuli with `go` false, the comparison for the one above. |
| [take-fork-async-before](take-fork-async-before.scenario.json) | take-fork-async-before | `Work` is completed, the job of `Queued` is run and both tasks are completed: the order of the two take listeners and the two starts. |
| [take-fork-three](take-fork-three.scenario.json) | take-fork-three | `Work` and the three tasks are completed: whether each take runs its branch to its wait before the next take, and in which order, when a completed Human Task forks. |
| [take-fork-three-pass-through](take-fork-three-pass-through.scenario.json) | take-fork-three-pass-through | The same stimuli: the same question when the fork's takes run inside the operation loop the completion opened. |
| [take-fork-three-reordered](take-fork-three-reordered.scenario.json) | take-fork-three-reordered | The same stimuli: whether CIB orders the takes by the Sequence Flows' declaration or by the source's `outgoing` elements. |
| [take-multi-instance-count](take-multi-instance-count.scenario.json) | take-multi-instance | `trace` is empty; `Work` is completed at activations 1 and 2, then `Next`: whether the take listener runs once, after the last instance and its end listener, or per instance. |
| [take-multi-instance-raise](take-multi-instance-raise.scenario.json) | take-multi-instance-raise | `Work` is completed at activations 1 and 2, then `Handler_Region` and `Handler_Work`: whether the raise follows the last instance, and which boundary catches it. |
| [take-write-raise-uncaught-conditional](take-write-raise-uncaught-conditional.scenario.json) | take-write-raise-uncaught-conditional | `flag` is false and `raise` true; `Work`, `Fired` and `Next` are completed: whether the completion commits, whether `flag` stays written and whether `Fired` opens. |
| [take-write-waiting-conditional-no-raise](take-write-waiting-conditional-no-raise.scenario.json) | take-write-raise-uncaught-conditional | The same with `raise` false, the comparison for the one above. |

The schedules carry no expected waits or variables; the retained CIB evidence is the answer. A completion addressed to a Human Task that is not open is a rejected command, which is itself an answer. No schedule here carries a kernel answer: the kernel refuses listeners.
