# When an instance's write interrupts its own Multi-Instance body

This directory serves [PC-MI-01](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list), [CIB-INT-0042](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-int-0042--cib-offers-a-tasks-submitted-variables-to-its-own-conditional-boundaries-before-it-leaves) and [CIB-OP-0016](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-op-0016--a-splits-branches-run-in-declaration-order-each-to-its-next-wait-join-or-end): an instance of a Multi-Instance Activity writes the Process variable that makes the body's interrupting Conditional boundary true, so the boundary's interrupt and the loop's own continuation (the instance's completion, the counter write, the next instance, the body's finish) both follow from one command. These models separate whether CIB completes or cancels the instance whose write fires the boundary, and whether the loop goes on before the boundary's interrupt. The models are project-authored MIT source for the `cibseven-2.2.0` profile; every schedule is answer-free and CIB Seven `2.2.0` supplies the retained answer.

## Models

Every model is `S → H → HE`, where `H` is a Multi-Instance Activity over the start variable `items` (`camunda:collection="${items}"`, element variable `item`) with the interrupting Conditional boundary `BC` on `${flag}` (`camunda:variableName="flag"`, `BC → BCE`). Every schedule starts with `flag` the Boolean `false` and `items` a list of Integers, whose length is the instance count; no expression reads `item`. Task completions address `H` by activation, so instance 1 is activation 1.

| Model | `H` | Mode | How the instance writes `flag` |
|---|---|---|---|
| [user-sequential](user-sequential.bpmn) | User Task | sequential | the completion's submitted values |
| [user-parallel](user-parallel.bpmn) | User Task | parallel | the completion's submitted values |
| [script-parallel](script-parallel.bpmn) | Script Task, `scriptFormat="javascript"`, script `true` | parallel | `camunda:resultVariable="flag"` |
| [call-sequential](call-sequential.bpmn) | Call Activity of the process `CS → CU → CE` (`CU` a User Task), `<camunda:out source="cv" target="flag" />` | sequential | the called instance's `cv`, written back by the Call's output mapping when the called instance ends |
| [call-parallel](call-parallel.bpmn) | the same Call Activity | parallel | the same |

The Call Activity models hold the called process in the same file; the called instances are `call:10:Instance_1:1:H:1` and `call:10:Instance_1:1:H:2`, whose `CU` is activation 1. The called instance's `cv` reaches `flag` only through the output mapping, so the write that fires `BC` happens in the calling instance after the called instance has ended.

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

| Scenario | Model | Items | Stimuli after the start | Case it separates |
|---|---|---|---|---|
| [call-sequential-first-instance](call-sequential-first-instance.scenario.json) | call-sequential | `[0, 1]` | complete `CU` of called instance 1 with `cv = true` | Whether the first sequential Call instance's output-mapping write of `flag` completes the instance and cancels the body, or lets the loop begin instance 2 and write its counters first. CIB's answer is not yet retained. |
| [call-sequential-last-instance](call-sequential-last-instance.scenario.json) | call-sequential | `[0, 1]` | complete `CU` of called instance 1 with `cv = false`, complete `CU` of called instance 2 with `cv = true` | The same for the last sequential Call instance, whose completion would otherwise finish the body. CIB's answer is not yet retained. |
| [call-parallel-first-instance](call-parallel-first-instance.scenario.json) | call-parallel | `[0, 1]` | complete `CU` of called instance 1 with `cv = true` | Whether the first parallel Call instance's write cancels the other instance and its called instance with the body, and whether the counters are written before the interrupt. CIB's answer is not yet retained. |
| [call-parallel-last-instance](call-parallel-last-instance.scenario.json) | call-parallel | `[0, 1]` | complete `CU` of called instance 1 with `cv = false`, complete `CU` of called instance 2 with `cv = true` | The same for the last parallel Call instance. CIB's answer is not yet retained. |
