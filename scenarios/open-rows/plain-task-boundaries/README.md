# Boundaries on a Task that completes at once

Answer-free witnesses for [PC-CONDITION-04](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list) and [PC-TIMER-06](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list), owned by R-69 of the [conformance risk register](../../../docs/kernel/CONFORMANCE-RISK-REGISTER.md#verdicts): a plain Task completes in the command that begins it, and the kernel arms no boundary of such an Activity, while CIB creates its boundaries' subscriptions when the Task begins, evaluates a Conditional boundary there, and deletes the subscriptions when the Task completes. Both models are project-authored MIT source for the `cibseven-2.2.0` profile with no source overlay; every schedule is answer-free.

## Models

| Model | What it holds |
|---|---|
| [plain-task-timer-boundary](plain-task-timer-boundary.bpmn) | The plain Task `Plain` with the interrupting Timer boundary `Expire` (`PT10S`) to `After`, and its normal flow to the next wait. |
| [plain-task-conditional-boundary](plain-task-conditional-boundary.bpmn) | A plain Task with an interrupting Conditional boundary whose condition already holds when the Task begins, leading to the Human Task `Early`; the normal flow leads to the Human Task `After`. |
| [plain-task-malformed-timer](plain-task-malformed-timer.bpmn) | A plain Task with an interrupting Timer boundary `Expire` whose duration is `PT5`, which is malformed, to `TimerRoute`; the normal flow leads to the Human Task `After`. |
| [plain-task-reentered-timer](plain-task-reentered-timer.bpmn) | A plain Task `Plain` with an interrupting Timer boundary `Expire` (`PT1H`) to `TimerRoute` and a non-interrupting Message boundary `Ping` (`poke`) to `Pinged`; the normal flow leads to the Human Task `After` and an Exclusive Gateway that returns to `Plain` when `${again == true}`. |

## Schedules

| Schedule | Model | Case it exercises |
|---|---|---|
| [plain-task-timer-boundary](plain-task-timer-boundary.scenario.json) | plain-task-timer-boundary | The instance starts and the Timer is fired: whether its subscription outlived the Task. |
| [plain-task-conditional-boundary](plain-task-conditional-boundary.scenario.json) | plain-task-conditional-boundary | The instance starts, then `After` and `Early` are completed: which of them the start opened shows whether the Conditional boundary fired as the Task began. |
| [plain-task-malformed-timer](plain-task-malformed-timer.scenario.json) | plain-task-malformed-timer | The instance starts: whether the Task's malformed Timer duration fails the start. |
| [plain-task-reentered-timer](plain-task-reentered-timer.scenario.json) | plain-task-reentered-timer | The instance starts with `again` true; `poke` is delivered to `Ping` while the Task could hold it, `After` is completed with `again` true to loop back once, `poke` is delivered again and `After` is completed with `again` false: whether the first round's reservations outlive the Task. The activation numbers of the second round are a guess; a rejected delivery is an answer. |

The schedules carry no expected waits or Process state; the retained CIB evidence is the answer.
