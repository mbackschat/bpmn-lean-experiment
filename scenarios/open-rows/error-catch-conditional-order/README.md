# When a catch variable reaches the Conditional subscriptions

This directory serves [PC-ERROR-01](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list) and [CIB-EXT-0028](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-ext-0028--an-error-catcher-writes-the-caught-code-and-message-to-named-variables): an interrupting catcher writes its code variable before it starts, but CIB Seven `2.2.0` dispatches that write to Conditional subscriptions only at the catcher's activity start, after the interrupt or cancel has deleted the interrupted scope's subscriptions. [error-catch-variables](../error-catch-variables/README.md) and [error-esp-catch-variables](../error-esp-catch-variables/README.md) cover where the variables land; these models separate when a Conditional reads them. The nine models are project-authored MIT source for the `cibseven-2.2.0` profile; every schedule is answer-free and CIB Seven `2.2.0` supplies the retained answer.

Every model starts with `tag` the Boolean `false`. Each Conditional reads `${tag}` with `camunda:variableName="tag"`, so a String `C` written to `tag` makes it non-Boolean wherever it is evaluated. The catcher leads to the User Task `Handle`, which each schedule completes. The two non-interrupting models throw `C` from the intermediate throw `TT` before the User Task `W`, so `T` and its Conditional survive the catch whatever its order, and their schedules complete `W` too: no equivalence is claimed for a non-interrupting catcher until their retained evidence separates where CIB dispatches its code variable.

| Model | Catcher of `C` | Conditional reading `${tag}` |
|---|---|---|
| [esp-sibling-code](esp-sibling-code.bpmn) | interrupting Error Event Sub-Process `X` in the Sub-Process `T`, code variable `tag` | non-interrupting Conditional Event Sub-Process `R` in `T` |
| [esp-sibling-nocode](esp-sibling-nocode.bpmn) | the same `X` without a code variable | the same `R` |
| [esp-boundary-code](esp-boundary-code.bpmn) | the same `X`, code variable `tag` | interrupting Conditional boundary `B` on `T` |
| [esp-outer-code](esp-outer-code.bpmn) | the same `X`, `T` inside the Sub-Process `O` | interrupting Conditional boundary `B` on `O` |
| [async-boundary-code](async-boundary-code.bpmn) | Error boundary `EB` on `T` with `camunda:asyncBefore`, code variable `tag` | interrupting Conditional boundary `B` on `T` |
| [escalation-sibling-code](escalation-sibling-code.bpmn) | interrupting Escalation Event Sub-Process `X` in `T`, `camunda:escalationCodeVariable="tag"`, thrown by an Escalation End | non-interrupting Conditional Event Sub-Process `R` in `T` |
| [task-boundary-code](task-boundary-code.bpmn) | Error boundary `EB` on the Service Task `T`, code variable `tag`, answered by `effectResult` | interrupting Conditional boundary `B` on `T` |
| [escalation-nonint-esp-code](escalation-nonint-esp-code.bpmn) | non-interrupting Escalation Event Sub-Process `X` in `T`, `camunda:escalationCodeVariable="tag"`, thrown by `TT` | non-interrupting Conditional Event Sub-Process `R` in `T` |
| [escalation-nonint-boundary-code](escalation-nonint-boundary-code.bpmn) | non-interrupting Escalation boundary `EB` on `T`, `camunda:escalationCodeVariable="tag"`, thrown by `TT` | non-interrupting Conditional Event Sub-Process `R` in `T` |

| Scenario | Model | Case it separates |
|---|---|---|
| [esp-sibling-code](esp-sibling-code.scenario.json) | esp-sibling-code | Whether `R`, which the interrupt of `T` removes, evaluates the caught code before it is removed. |
| [esp-sibling-nocode](esp-sibling-nocode.scenario.json) | esp-sibling-nocode | The control: no write reaches `R`, and the start commits with `Handle` open. |
| [esp-boundary-code](esp-boundary-code.scenario.json) | esp-boundary-code | Whether `B`, whose subscription lives on `T`'s scope execution, evaluates the caught code before the interrupt removes it. The start's command outcome answers it: `committed` with `Handle` open and `tag` `"C"`, where an evaluation of the non-Boolean `tag` would roll the start back, as in [esp-outer-code](esp-outer-code.scenario.json). Where `T` ends is not carried. |
| [esp-outer-code](esp-outer-code.scenario.json) | esp-outer-code | The positive control: `B` on `O` survives the interrupt, so it shows that the caught code is dispatched at all. |
| [async-boundary-code](async-boundary-code.scenario.json) | async-boundary-code | Whether the cancel of `T` and the dispatch of the caught code stand on either side of the catcher's job, which the second stimulus runs. |
| [escalation-sibling-code](escalation-sibling-code.scenario.json) | escalation-sibling-code | Whether an Escalation catcher orders its code variable against the interrupt as an Error catcher does. |
| [task-boundary-code](task-boundary-code.scenario.json) | task-boundary-code | Whether a raising Service Task's own boundary, whose catch variable CIB sets through the task's execution, orders it against the task's cancel alike. |
| [escalation-nonint-esp-code](escalation-nonint-esp-code.scenario.json) | escalation-nonint-esp-code | Whether a non-interrupting Escalation Event Sub-Process's code variable reaches `R`, which nothing removes, and in which micro-step: a dispatch makes `R` evaluate the String `C`. |
| [escalation-nonint-boundary-code](escalation-nonint-boundary-code.scenario.json) | escalation-nonint-boundary-code | The same for a non-interrupting Escalation boundary on `T`, whose code variable CIB sets from the execution of the boundary's flow scope, outside `T` (`EscalationHandler.java:84,90-96`). |

The schedules carry no expected variables, route or Process state; the retained CIB evidence is the answer.

## When a raise's own writes reach the Conditional subscriptions

The witnesses of this section serve [PC-ERROR-01](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list), [CIB-EXT-0028](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-ext-0028--an-error-catcher-writes-the-caught-code-and-message-to-named-variables) and [CIB-EXT-0066](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-ext-0066--an-external-task-workers-report-beyond-its-outputs): values a failing Activity sets before its Error is raised (a Service Task delegate's business failure here, an external task worker's report in CIB-EXT-0066) are variable writes in the interrupted scope, and the Error catch, which interrupts that scope, may run before or after the Conditional subscriptions see them. [error-catch-conditional-order](../error-catch-conditional-order/README.md) separates when a catcher's own code variable reaches a Conditional; this model separates when the failing Activity's writes do. The model is project-authored MIT source for the `cibseven-2.2.0` profile; every schedule is answer-free and CIB Seven `2.2.0` supplies the retained answer.

The model starts with `err` and `flag` the Boolean `false`. The Service Task `W` is a synchronous effect with no boundary event of its own, so it is not a scope: the runner answers it from the schedule's `effectResult`, writing the outcome's outputs as locals of the task's execution, which is the execution of the enclosing Sub-Process `Q`, and then throwing the Error. Both boundary events sit on `Q`: the interrupting Conditional `QC` reads `${flag}` with `camunda:variableName="flag"`, and the Error boundary `QB` catches the code `E1` and leads to `QBE`.

| Model | Failing Activity | Boundary events on `Q` |
|---|---|---|
| [business-failure-enclosing](business-failure-enclosing.bpmn) | Service Task `W` in the Sub-Process `Q`, answered by `effectResult` | interrupting Conditional `QC` on `${flag}` (`QC → QCW → QCE`, where the User Task `QCW` leaves the interrupt's path visible as an open wait), then Error boundary `QB` on `E1` (`QB → QBE`) |

| Scenario | Model | Case it separates |
|---|---|---|
| [business-failure-enclosing](business-failure-enclosing.scenario.json) | business-failure-enclosing | Whether CIB dispatches the `flag` write of `W`'s business failure (`E1`, message `e`, `flag = true`) to `QC` before the Error catch on `QB` interrupts `Q`, or only at the catcher's activity start, after `QC` is gone: `QCW` waits only if `QC` wins. The result does not separate the Error catch's end `QBE` from the ordinary end `QE`; the runner's throw rules out the latter. |

The schedule carries no expected variables, route or Process state; the retained CIB evidence is the answer.

A second model separates when the output mapping of an Activity that an Error interrupts reaches a Conditional on an outer scope. The Sub-Process `O` carries the interrupting Conditional `OB` on `${flag}` (`OB → BE`). Inside `O`, the Sub-Process `T` (`TS → ERR`, `ERR` an Error End Event throwing `C`) has the output parameter `flag = ${true}`, which the `cibseven-2.2.0` profile runs when an Error interrupts `T` (`errorPathOutputs: mapped`, CIB-EXT-0016), and the Error boundary `EB` on `T` catches `C` and leads to the User Task `Handle` (`Handle → HE`). The model starts with `flag` the Boolean `false`.

| Model | Interrupted Activity | Boundary events |
|---|---|---|
| [interrupted-outputs-outer-conditional](interrupted-outputs-outer-conditional.bpmn) | Sub-Process `T` in `O`, with the output parameter `flag = ${true}` | Error boundary `EB` on `T` (`EB → Handle → HE`), interrupting Conditional `OB` on `O` (`OB → BE`) |

| Scenario | Model | Case it separates |
|---|---|---|
| [interrupted-outputs-outer-conditional](interrupted-outputs-outer-conditional.scenario.json) | interrupted-outputs-outer-conditional | Whether CIB dispatches the `flag = true` that `T`'s output mapping writes as the Error interrupts `T` to `OB` before the catch on `EB` begins, or only at `EB`'s activity start, which decides whether `EB` ends completed or is cancelled with `O`. The schedule is the start alone. The canonical result does not separate the two: either way the Process ends with no wait, and `EB`'s end is history the result does not carry. |
