# What opens and evaluates as an Activity or Sub-Process begins

Answer-free witnesses for [PC-CONDITION-04](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list), [PC-CONDITION-05](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list) and [PC-TIMER-06](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list), owned by R-69 of the [conformance risk register](../../../docs/kernel/CONFORMANCE-RISK-REGISTER.md#verdicts): what an Event Sub-Process Conditional start does when its condition already holds as its scope begins, and whether a Multi-Instance body of zero instances still opens its boundaries. The sibling [plain-task-boundaries](../plain-task-boundaries/README.md) covers a plain Task. All models are project-authored MIT source for the `cibseven-2.2.0` profile with no source overlay; every schedule is answer-free.

## Models

| Model | What it holds |
|---|---|
| [esp-interrupting-at-entry](esp-interrupting-at-entry.bpmn) | The Sub-Process `Region` over the Human Task `Inner`, declaring an interrupting Conditional Event Sub-Process `ESP_Go` (`${go}`, variable `go`) whose handler is the Human Task `Handled`; `Region` is followed by the Human Task `After`. |
| [esp-non-interrupting-at-entry](esp-non-interrupting-at-entry.bpmn) | The same shape with a non-interrupting `ESP_Go`. |
| [mi-zero-parallel-user-timer](mi-zero-parallel-user-timer.bpmn) | The parallel Multi-Instance Human Task `Review` with `loopCardinality` 0 and an interrupting Timer boundary `Expire` (`PT10S`) to the Human Task `TimedOut`; the normal flow leads to the Human Task `After`. |
| [mi-zero-sequential-sub-process-conditional](mi-zero-sequential-sub-process-conditional.bpmn) | The sequential Multi-Instance Sub-Process `Region` over the collection `items` (element variable `item`) holding the Human Task `Inner`, with an interrupting Conditional boundary `Ready` (`${go}`, variable `go`) to the Human Task `Early`; the normal flow leads to the Human Task `After`. |
| [mi-zero-conditional-boundaries](mi-zero-conditional-boundaries.bpmn) | The parallel Multi-Instance Human Task `Each` with `loopCardinality` `${n}` and three boundaries: an interrupting Timer `Expire` (`PT1H`) to `TimerRoute`, a non-interrupting Message `Poke` (`poke`) to `MsgRoute` and an interrupting Conditional `Hit` (`${hit == true}`) to `CondRoute`; the normal flow leads to `After`. |
| [mi-zero-conditional-boundaries-non-interrupting](mi-zero-conditional-boundaries-non-interrupting.bpmn) | The same with a non-interrupting `Hit`. |
| [mi-count-fails-behind-conditional](mi-count-fails-behind-conditional.bpmn) | `Each` with `loopCardinality` `${missing.size()}`, a variable no schedule creates, and the interrupting Conditional `Hit` to `CondRoute`; the normal flow leads to `After`. |
| [mi-zero-malformed-timer](mi-zero-malformed-timer.bpmn) | The first model with the Timer duration `PT5`, which is malformed. |
| [mi-zero-reentered-timer](mi-zero-reentered-timer.bpmn) | The first model with `After` leading to an Exclusive Gateway that returns to `Each` when `${again == true}`. |

## Schedules

| Schedule | Model | Case it exercises |
|---|---|---|
| [esp-conditional-interrupting-true-at-entry](esp-conditional-interrupting-true-at-entry.scenario.json) | esp-interrupting-at-entry | The instance starts with `go` true; `Inner`, `Handled` and `After` are then completed in turn: which of them the start opened shows whether the Conditional start fired as `Region` began and interrupted it. |
| [esp-conditional-noninterrupting-true-at-entry](esp-conditional-noninterrupting-true-at-entry.scenario.json) | esp-non-interrupting-at-entry | The same with a non-interrupting start: whether `Handled` opens beside `Inner` at entry. |
| [mi-zero-parallel-user-boundaries](mi-zero-parallel-user-boundaries.scenario.json) | mi-zero-parallel-user-timer | The instance starts, `After` is completed if open, the Timer is fired at 10 s and `TimedOut` is completed: whether a body of zero instances opened and held its Timer boundary. |
| [mi-zero-sequential-subprocess-conditional](mi-zero-sequential-subprocess-conditional.scenario.json) | mi-zero-sequential-sub-process-conditional | The instance starts with `go` true and `items` empty; `After` and `Early` are completed: whether a zero-instance body evaluated its Conditional boundary. |
| [mi-zero-conditional-interrupting](mi-zero-conditional-interrupting.scenario.json) | mi-zero-conditional-boundaries | The instance starts with `n` 0 and `hit` true; `CondRoute` and `After` are completed: whether a zero-instance body evaluated its Conditional boundary before its zero-instance completion, and which route that opened. |
| [mi-zero-conditional-noninterrupting](mi-zero-conditional-noninterrupting.scenario.json) | mi-zero-conditional-boundaries-non-interrupting | The same start with a non-interrupting `Hit`; `CondRoute` and then `After` are completed: whether both open. |
| [mi-zero-plain](mi-zero-plain.scenario.json) | mi-zero-conditional-boundaries | The instance starts with `n` 0 and `hit` false; `poke` is delivered to `Poke` and `After` is completed: whether a zero-instance body left a Message subscription to find. |
| [mi-count-fails-behind-conditional](mi-count-fails-behind-conditional.scenario.json) | mi-count-fails-behind-conditional | The instance starts with `hit` true and no `missing` variable; `CondRoute` is completed: whether the Conditional boundary is evaluated before the cardinality, and what the failing cardinality then does. |
| [mi-zero-malformed-timer](mi-zero-malformed-timer.scenario.json) | mi-zero-malformed-timer | The instance starts with `n` 0 and `hit` false: whether a zero-instance body parses and arms its Timer, and so whether the malformed duration fails the start. |
| [mi-zero-reentered-timer](mi-zero-reentered-timer.scenario.json) | mi-zero-reentered-timer | The instance starts with `n` 0; `After` is completed with `n` 1 and `again` true, re-entering `Each` with one instance; the `Expire` Timer is fired past one hour for activations 1 and 2 and `TimerRoute` is completed for each: whether the zero-instance first round left a Timer subscription behind. The activation numbers of the second round are a guess; a rejected firing is an answer. |

The schedules carry no expected waits or Process state; the retained CIB evidence is the answer. A completion addressed to a Human Task that is not open is a rejected command, which is itself an answer.
