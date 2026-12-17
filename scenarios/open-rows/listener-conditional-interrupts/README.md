# Listener writes and interrupting Conditional boundaries

Answer-free witnesses for [PC-CONDITION-04](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list), owned by R-69 and R-18 of the [conformance risk register](../../../docs/kernel/CONFORMANCE-RISK-REGISTER.md#verdicts): a listener writes the variable an interrupting Conditional boundary reads, either the boundary of the listener's own Human Task (a `create` task listener, with a start listener beside it) or the boundary of an enclosing Sub-Process (an `end` listener), and each schedule asks whether the boundary fires in that command and what the element still does. Three schedules are controls that share a model with a witness and differ only in a start variable, or in the listener's event. All models are project-authored MIT source for the `cibseven-2.2.0` profile with no source overlay; every schedule is answer-free.

## Models

| Model | What it holds |
|---|---|
| [create-listener-true](create-listener-true.bpmn) | The Human Task `Host_Work` with a `create` task listener that sets `ready` to true and the interrupting Conditional boundary `Ready` (`${ready == true}`) to the Human Task `Handler_Ready`; the normal flow leads to a None End. |
| [start-listener-true](start-listener-true.bpmn) | The same with a start execution listener in place of the `create` listener. |
| [true-at-begin-create-listener](true-at-begin-create-listener.bpmn) | The Human Task `Host_Work` with a `create` task listener that sets `touched` to `yes` and the interrupting Conditional boundary `Ready` (`${ready == true}`) to the Human Task `Handler_Ready`. |
| [end-listener-true-outputs](end-listener-true-outputs.bpmn) | The Sub-Process `Region` holding the Human Task `Work`, followed by the Human Task `After`, with the interrupting Conditional boundary `Ready` (`${flag == true}`) on `Region` to the Human Task `Handler_Ready`. `Work` has two end execution listeners, one setting `flag` to the start variable `go` and one appending `x` to `runs`, and two output parameters, `mapruns` (`${mapruns.concat('m')}`) and `cancelled` (`${execution.isCanceled()}`). |

## Schedules

| Schedule | Model | Question |
|---|---|---|
| [create-listener-true](create-listener-true.scenario.json) | create-listener-true | The instance starts with `ready` false; `ready` is then set to false and to true on `Host_Work`, and `Handler_Ready` and `Host_Work` are completed: whether the boundary fires in the starting command or at a later evaluation. |
| [start-listener-true](start-listener-true.scenario.json) | start-listener-true | The same schedule over the start listener, the comparison for the one above. |
| [true-at-begin-with-create-listener](true-at-begin-with-create-listener.scenario.json) | true-at-begin-create-listener | The instance starts with `ready` true; `Handler_Ready` and `Host_Work` are completed: whether the task exists and whether its `create` listener wrote `touched`. |
| [false-at-begin-with-create-listener](false-at-begin-with-create-listener.scenario.json) | true-at-begin-create-listener | The same stimuli with `ready` false, the comparison for the one above. |
| [end-listener-true-outputs](end-listener-true-outputs.scenario.json) | end-listener-true-outputs | The instance starts with `flag` false, `go` true and the two counters empty; `Work`, `Handler_Ready` and `After` are completed: whether the boundary fires on the end listener's write and what the listeners and the output mapping of `Work` did. |
| [end-listener-false-outputs](end-listener-false-outputs.scenario.json) | end-listener-true-outputs | The same stimuli with `go` false, the comparison for the one above. |

The schedules carry no expected waits or variables; the retained CIB evidence is the answer. A completion addressed to a Human Task that is not open is a rejected command, which is itself an answer.
