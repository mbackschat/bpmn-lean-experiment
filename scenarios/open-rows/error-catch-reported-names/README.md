# A reported value that has the name of a catch variable

This directory serves [PC-ERROR-01](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list), whose catch code and message variables the [propagation semantics](../../../docs/kernel/semantics/PROPAGATION-SEMANTICS-SPEC.md#finding-the-catcher) define ([CIB-EXT-0028](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-ext-0028--an-error-catcher-writes-the-caught-code-and-message-to-named-variables)): what remains when a failing Service Task reports a value under the very name its catcher writes the code or the message to. [error-catch-variables](../error-catch-variables/README.md) and [error-esp-catch-variables](../error-esp-catch-variables/README.md) cover catchers whose task reports nothing. The seven models are project-authored MIT source for the `cibseven-2.2.0` profile; every schedule is answer-free and CIB Seven `2.2.0` supplies the answer.

In every model `ServiceTask_Charge` fails with the code `CHARGE_FAILED` and the message `Card declined`, and an exact catcher writes them to `failCode` and `failMessage`. In the four models without a loop the task's output parameters copy both names as the task leaves, `taskSawCode` from `${failCode}` and `taskSawMessage` from `${failMessage}`, so the state shows what the task's own scope held beside what the Process holds.

| Model | Who reports | Catcher |
|---|---|---|
| [handler-boundary](handler-boundary.bpmn) | a delegate, whose values the runner sets as locals of the task | the interrupting Error boundary of the task, which leads to `UserTask_Recover` |
| [worker-boundary](worker-boundary.bpmn) | the worker of an external task, whose values CIB sets outward from the task | the same boundary |
| [handler-event-subprocess](handler-event-subprocess.bpmn) | a delegate | an interrupting Error Event Sub-Process inside `SubProcess_Order`, which declares the local `failCode` with the value `inner`; the handler's `UserTask_Recover` copies both names into the inputs `handlerSawCode` and `handlerSawMessage` |
| [worker-event-subprocess](worker-event-subprocess.bpmn) | the worker of an external task | the same Event Sub-Process |
| [sequential-loop](sequential-loop.bpmn), [parallel-loop](parallel-loop.bpmn) | a delegate in one of two instances of a sequential or a parallel Multi-Instance task | the interrupting Error boundary of the loop, which leads to `UserTask_Recover` |
| [sequential-loop-input](sequential-loop-input.bpmn) | nobody; the task declares the input parameter `failCode` with the value `inner` | the boundary of the sequential loop |

Each case without a loop runs once per reporter; every reported value is the String `reported`.

| Case | Delegate | Worker | What it separates |
|---|---|---|---|
| The code variable's name | [handler-boundary-code](handler-boundary-code.scenario.json) | [worker-boundary-code](worker-boundary-code.scenario.json) | the caught code against a reported `failCode` that no outer scope holds |
| The message variable's name | [handler-boundary-message](handler-boundary-message.scenario.json) | [worker-boundary-message](worker-boundary-message.scenario.json) | the caught message against a reported `failMessage` |
| The code variable's name, also held by the Process | [handler-boundary-code-over-process-variable](handler-boundary-code-over-process-variable.scenario.json) | [worker-boundary-code-over-process-variable](worker-boundary-code-over-process-variable.scenario.json) | the task's scope against the Process, which starts with `failCode` `outer` |
| Both names, caught by the Event Sub-Process | [handler-event-subprocess-both](handler-event-subprocess-both.scenario.json) | [worker-event-subprocess-both](worker-event-subprocess-both.scenario.json) | the task's scope, the Sub-Process's local and the Process variable `failCode` `outer` |
| Another name, at the boundary | [handler-boundary-other-name](handler-boundary-other-name.scenario.json) | [worker-boundary-other-name](worker-boundary-other-name.scenario.json) | the control: the task reports `note` only |
| Another name, at the Event Sub-Process | [handler-event-subprocess-other-name](handler-event-subprocess-other-name.scenario.json) | [worker-event-subprocess-other-name](worker-event-subprocess-other-name.scenario.json) | the control for the Event Sub-Process |

In the loop models the first instance fails. They ask in which scope CIB holds an instance's values when the loop's boundary writes the code: the Multi-Instance body, which is the boundary's event scope, or one of the instance's own. The loop marks `camunda:asyncBefore`, so each instance is a wait of its own, and the task has no output parameter, which CIB refuses on a loop (`BpmnParse.java:4855-4857`). `failMessage`, which no instance holds, is the control in each. CIB loses the code in both sequential schedules and publishes it in the parallel one, where the kernel publishes it in all three ([CIB-LIM-0207](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-lim-0207--a-sequential-multi-instance-loses-a-caught-code-or-message-its-running-instance-holds-a-value-under)).

| Case | Schedule | What it separates |
|---|---|---|
| A report in a sequential loop | [sequential-loop-code](sequential-loop-code.scenario.json) | the caught code against a `failCode` the running instance reported |
| A report in a parallel loop | [parallel-loop-code](parallel-loop-code.scenario.json) | the same while the second instance runs beside it |
| An input parameter in a sequential loop | [sequential-loop-input-parameter](sequential-loop-input-parameter.scenario.json) | the caught code against the instance's own input, with nothing reported |

The scenario form cannot state three neighbouring cases: an external task report with local variables, a business Error or an Escalation raised at a Human Task, and an Escalation from a Service Task, which CIB offers no way to report. The schedules carry no expected variables, route or Process state.
