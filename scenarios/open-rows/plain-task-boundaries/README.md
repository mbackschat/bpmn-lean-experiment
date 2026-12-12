# Boundaries on a Task that completes at once

Answer-free witnesses for [PC-CONDITION-04](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list) and [PC-TIMER-06](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list), owned by R-69 of the [conformance risk register](../../../docs/kernel/CONFORMANCE-RISK-REGISTER.md#verdicts): a plain Task completes in the command that begins it, and the kernel arms no boundary of such an Activity, while CIB creates its boundaries' subscriptions when the Task begins, evaluates a Conditional boundary there, and deletes the subscriptions when the Task completes. Both models are project-authored MIT source for the `cibseven-2.2.0` profile with no source overlay; every schedule is answer-free.

## Models

| Model | What it holds |
|---|---|
| [plain-task-timer-boundary](plain-task-timer-boundary.bpmn) | The plain Task `Plain` with the interrupting Timer boundary `Expire` (`PT10S`) to `After`, and its normal flow to the next wait. |
| [plain-task-conditional-boundary](plain-task-conditional-boundary.bpmn) | A plain Task with an interrupting Conditional boundary whose condition already holds when the Task begins, leading to the Human Task `Early`; the normal flow leads to the Human Task `After`. |

## Schedules

| Schedule | Model | Case it exercises |
|---|---|---|
| [plain-task-timer-boundary](plain-task-timer-boundary.scenario.json) | plain-task-timer-boundary | The instance starts and the Timer is fired: whether its subscription outlived the Task. |
| [plain-task-conditional-boundary](plain-task-conditional-boundary.scenario.json) | plain-task-conditional-boundary | The instance starts, then `After` and `Early` are completed: which of them the start opened shows whether the Conditional boundary fired as the Task began. |

The schedules carry no expected waits or Process state; the retained CIB evidence is the answer.
