# When a raise's own writes reach the Conditional subscriptions

This directory serves [PC-ERROR-01](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list), [CIB-EXT-0028](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-ext-0028--an-error-catcher-writes-the-caught-code-and-message-to-named-variables) and [CIB-EXT-0066](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-ext-0066--an-external-task-workers-report-beyond-its-outputs): values a failing Activity sets before its Error is raised (a Service Task delegate's business failure here, an external task worker's report in CIB-EXT-0066) are variable writes in the interrupted scope, and the Error catch, which interrupts that scope, may run before or after the Conditional subscriptions see them. [error-catch-conditional-order](../error-catch-conditional-order/README.md) separates when a catcher's own code variable reaches a Conditional; this model separates when the failing Activity's writes do. The model is project-authored MIT source for the `cibseven-2.2.0` profile; every schedule is answer-free and CIB Seven `2.2.0` supplies the retained answer.

The model starts with `err` and `flag` the Boolean `false`. The Service Task `W` is a synchronous effect with no boundary event of its own, so it is not a scope: the runner answers it from the schedule's `effectResult`, writing the outcome's outputs as locals of the task's execution, which is the execution of the enclosing Sub-Process `Q`, and then throwing the Error. Both boundary events sit on `Q`: the interrupting Conditional `QC` reads `${flag}` with `camunda:variableName="flag"`, and the Error boundary `QB` catches the code `E1` and leads to `QBE`.

| Model | Failing Activity | Boundary events on `Q` |
|---|---|---|
| [business-failure-enclosing](business-failure-enclosing.bpmn) | Service Task `W` in the Sub-Process `Q`, answered by `effectResult` | interrupting Conditional `QC` on `${flag}` (`QC → QCE`), then Error boundary `QB` on `E1` (`QB → QBE`) |

| Scenario | Model | Case it separates |
|---|---|---|
| [business-failure-enclosing](business-failure-enclosing.scenario.json) | business-failure-enclosing | Whether CIB dispatches the `flag` write of `W`'s business failure (`E1`, message `e`, `flag = true`) to `QC` before the Error catch on `QB` interrupts `Q`, or only at the catcher's activity start, after `QC` is gone. |

The schedule carries no expected variables, route or Process state; the retained CIB evidence is the answer.
