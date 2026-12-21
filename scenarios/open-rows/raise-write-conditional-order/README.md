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

A second model separates when the output mapping of an Activity that an Error interrupts reaches a Conditional on an outer scope. The Sub-Process `O` carries the interrupting Conditional `OB` on `${flag}` (`OB → BE`). Inside `O`, the Sub-Process `T` (`TS → ERR`, `ERR` an Error End Event throwing `C`) has the output parameter `flag = ${true}`, which the `cibseven-2.2.0` profile runs when an Error interrupts `T` (`errorPathOutputs: mapped`, CIB-EXT-0016), and the Error boundary `EB` on `T` catches `C` and leads to the User Task `Handle` (`Handle → HE`). The model starts with `flag` the Boolean `false`.

| Model | Interrupted Activity | Boundary events |
|---|---|---|
| [interrupted-outputs-outer-conditional](interrupted-outputs-outer-conditional.bpmn) | Sub-Process `T` in `O`, with the output parameter `flag = ${true}` | Error boundary `EB` on `T` (`EB → Handle → HE`), interrupting Conditional `OB` on `O` (`OB → BE`) |

| Scenario | Model | Case it separates |
|---|---|---|
| [interrupted-outputs-outer-conditional](interrupted-outputs-outer-conditional.scenario.json) | interrupted-outputs-outer-conditional | Whether CIB dispatches the `flag = true` that `T`'s output mapping writes as the Error interrupts `T` to `OB` before the catch on `EB` begins, or only at `EB`'s activity start, which decides whether `EB` ends completed or is cancelled with `O`. The schedule is the start alone. CIB's answer is not yet retained. |
