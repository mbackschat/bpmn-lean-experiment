# BPMN Errors raised by listeners

Answer-free witnesses for [PC-ERROR-01](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list) and [PC-TIMER-06](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list), owned by R-18 and R-69 of the [conformance risk register](../../../docs/kernel/CONFORMANCE-RISK-REGISTER.md#verdicts): how often an end listener runs when the BPMN Error it raises is caught by the boundary of its own element, and what number the Timer boundary of a host takes when a start listener inside it raised into the host's Error boundary and the host is entered again. A JUEL expression has no construct that constructs or throws a `BpmnError`, so the raising listeners here are `camunda:script` listeners in JavaScript, which the CIB runner already evaluates (GraalJS), throwing `org.cibseven.bpm.engine.delegate.BpmnError` through `Java.type`. All models are project-authored MIT source for the `cibseven-2.2.0` profile with no source overlay; every schedule is answer-free.

## Models

| Model | What it holds |
|---|---|
| [end-listener-raise-own-boundary](end-listener-raise-own-boundary.bpmn) | The Human Task `Work` with two end execution listeners, an expression appending `x` to `runs` and a script raising the Error `RAISED`, and the Error boundary `Caught` on `RAISED` to the Human Task `Handler_Caught`; the normal flow leads through the Human Task `After` to a None End. |
| [start-listener-raise-reentered-host](start-listener-raise-reentered-host.bpmn) | An Exclusive merge `Merge` before the Sub-Process `Host`, which holds the Human Task `Inner_Work`; its start listener is a script that, while `raised` is unset, sets it and raises `RAISED`. `Host` has the Error boundary `Caught` on `RAISED` to the Human Task `Handler_Caught`, which returns to `Merge`, and the interrupting Timer boundary `Expire` (`PT1H`) to the Human Task `Handler_Expired`. After `Host` an Exclusive gateway `Check` returns to `Merge` when `${again == true}` and otherwise ends. |

## Schedules

| Schedule | Model | Question |
|---|---|---|
| [end-listener-raise-own-boundary](end-listener-raise-own-boundary.scenario.json) | end-listener-raise-own-boundary | The instance starts with `runs` empty; `Work`, `Handler_Caught` and `After` are completed: how many times the listener list ran and which flow continued. |
| [start-listener-raise-reentered-host](start-listener-raise-reentered-host.scenario.json) | start-listener-raise-reentered-host | The instance starts with `again` false; `Handler_Caught` is completed and `Inner_Work` is completed at activations 1 and 2: what the raise did in the starting command, which activation number the second `Expire` Timer and the second `Inner_Work` take. The activations are a guess; a rejected completion is an answer. |
| [start-listener-no-raise-reentered-host](start-listener-no-raise-reentered-host.scenario.json) | start-listener-raise-reentered-host | The instance starts with `again` true and `raised` true, so the listener never raises; `Inner_Work` is completed at activation 1 and again at activation 2 with `again` false: the numbers the Timer and the task take on re-entry with no raise, the comparison for the one above. |

The schedules carry no expected waits or variables; the retained CIB evidence is the answer. No schedule here carries a kernel answer: the kernel and the source reader refuse listeners.
