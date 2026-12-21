# When an instance's write interrupts its own Multi-Instance body

This directory serves [PC-MI-01](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list), [CIB-INT-0042](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-int-0042--cib-offers-a-tasks-submitted-variables-to-its-own-conditional-boundaries-before-it-leaves) and [CIB-OP-0016](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-op-0016--a-splits-branches-run-in-declaration-order-each-to-its-next-wait-join-or-end): an instance of a Multi-Instance Activity writes the Process variable that makes the body's interrupting Conditional boundary true, so the boundary's interrupt and the loop's own continuation (the instance's completion, the counter write, the next instance, the body's finish) both follow from one command. These models separate whether CIB completes or cancels the instance whose write fires the boundary, and whether the loop goes on before the boundary's interrupt. The models are project-authored MIT source for the `cibseven-2.2.0` profile; every schedule is answer-free and CIB Seven `2.2.0` supplies the retained answer.

## Models

Every model is `S → H → HE`, where `H` is a Multi-Instance Activity over the start variable `items` (`camunda:collection="${items}"`, element variable `item`) with the interrupting Conditional boundary `BC` on `${flag}` (`camunda:variableName="flag"`, `BC → BCE`). Every schedule starts with `flag` the Boolean `false` and `items` a list of Integers, whose length is the instance count; no expression reads `item`. Task completions address `H` by activation, so instance 1 is activation 1.

| Model | `H` | Mode | How the instance writes `flag` |
|---|---|---|---|
| [user-sequential](user-sequential.bpmn) | User Task | sequential | the completion's submitted values |
| [user-parallel](user-parallel.bpmn) | User Task | parallel | the completion's submitted values |
| [script-parallel](script-parallel.bpmn) | Script Task, `scriptFormat="javascript"`, script `true` | parallel | `camunda:resultVariable="flag"` |

The Script Task's result is recorded once by the host evaluator and folded into the start command, as in [script-task-javascript](../script-task-javascript/README.md), so the schedule has no input beyond the start. A Multi-Instance Business Rule Task has no witness here: admission refuses it (`activity.multiInstanceBody`).

## Schedules

| Scenario | Model | Items | Stimuli after the start | Case it separates |
|---|---|---|---|---|
| [sequential-only-instance](sequential-only-instance.scenario.json) | user-sequential | `[0]` | complete 1 with `flag = true` | Whether the only instance's write completes the instance and cancels the body, or lets the body finish first. |
| [parallel-last-instance](parallel-last-instance.scenario.json) | user-parallel | `[0, 1]` | complete 1 with no values, complete 2 with `flag = true` | Whether the last parallel instance's write completes the instance and cancels the body, or lets the body's finish run first. |
| [sequential-last-instance](sequential-last-instance.scenario.json) | user-sequential | `[0, 1]` | complete 1 with no values, complete 2 with `flag = true` | The same for the last sequential instance. |
| [parallel-first-instance](parallel-first-instance.scenario.json) | user-parallel | `[0, 1]` | complete 1 with `flag = true` | Whether the first parallel instance's write cancels the other instance with the body, and whether the counters are written before the interrupt. |
| [sequential-first-instance](sequential-first-instance.scenario.json) | user-sequential | `[0, 1]` | complete 1 with `flag = true` | Whether the first sequential instance's write begins the next instance before the interrupt. |
| [parallel-script-instance](parallel-script-instance.scenario.json) | script-parallel | `[0]` | none | Whether a Script instance's result variable that fires `BC` completes the instance and cancels the body, or lets the body finish. |

The schedules carry no expected variables, route or Process state; the retained CIB evidence is the answer.
