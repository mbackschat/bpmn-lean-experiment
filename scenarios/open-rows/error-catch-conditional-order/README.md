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
| [esp-boundary-code](esp-boundary-code.scenario.json) | esp-boundary-code | Whether `B`, whose subscription lives on `T`'s scope execution, evaluates the caught code before the interrupt removes it. |
| [esp-outer-code](esp-outer-code.scenario.json) | esp-outer-code | The positive control: `B` on `O` survives the interrupt, so it shows that the caught code is dispatched at all. |
| [async-boundary-code](async-boundary-code.scenario.json) | async-boundary-code | Whether the cancel of `T` and the dispatch of the caught code stand on either side of the catcher's job, which the second stimulus runs. |
| [escalation-sibling-code](escalation-sibling-code.scenario.json) | escalation-sibling-code | Whether an Escalation catcher orders its code variable against the interrupt as an Error catcher does. |
| [task-boundary-code](task-boundary-code.scenario.json) | task-boundary-code | Whether a raising Service Task's own boundary, whose catch variable CIB sets through the task's execution, orders it against the task's cancel alike. |
| [escalation-nonint-esp-code](escalation-nonint-esp-code.scenario.json) | escalation-nonint-esp-code | Whether a non-interrupting Escalation Event Sub-Process's code variable reaches `R`, which nothing removes, and in which micro-step: a dispatch makes `R` evaluate the String `C`. |
| [escalation-nonint-boundary-code](escalation-nonint-boundary-code.scenario.json) | escalation-nonint-boundary-code | The same for a non-interrupting Escalation boundary on `T`, whose code variable CIB sets from the execution of the boundary's flow scope, outside `T` (`EscalationHandler.java:84,90-96`). |

The schedules carry no expected variables, route or Process state; the retained CIB evidence is the answer.
