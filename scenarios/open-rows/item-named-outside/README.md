# A Sub-Process's Property named from outside

These project-authored MIT models ask what CIB Seven `2.2.0` does when a Sub-Process declares a Property `x` and an element outside the Sub-Process reads `x`. BPMN 2.0.2 lets only the Sub-Process and its contents access the Property (§10.4.1), so the kernel reads the process's variable `x` outside and the Property inside. CIB reads a `bpmn:property` of a User Task only, so it knows one variable `x` ([CIB-LIM-0213](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-lim-0213--cib-ignores-a-sub-processs-property-or-data-object-so-a-variable-of-its-name-is-one-variable-in-cib-and-two-in-the-kernel)). The schedules carry no expected answer.

They are witnesses of [PC-DATA-04](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list).

In both models the Sub-Process `Region` holds the User Task `Fill`.

| Model | What reads `x` outside `Region` |
|---|---|
| [gateway-after-region](gateway-after-region.bpmn) | the condition `${x == 5}` of the gateway after `Region`, which leads to `Accept`; the default flow leads to `Reject` |
| [condition-beside-region](condition-beside-region.bpmn) | the Conditional catch `Wait` on a parallel branch, `${x == 5}`, before the User Task `Reached` |

| Schedule | Case it exercises | What CIB answered |
|---|---|---|
| [start-value-read-after-region](start-value-read-after-region.scenario.json) | the start brings `x = 5` and `Fill` completes without a value | only the outside writes, and both engines agree |
| [submitted-value-read-after-region](submitted-value-read-after-region.scenario.json) | the start brings `x = 1` and `Fill` submits `x = 5` | both sides write: the kernel decides on 1 (`Reject`), CIB on 5 (`Accept`) |
| [submitted-value-meets-condition](submitted-value-meets-condition.scenario.json) | the same while `Wait` is open | both sides write: `Wait` stays open in the kernel and fires in CIB |
| [caller-value-meets-condition](caller-value-meets-condition.scenario.json) | the start brings `x = 1` and a variable command at `Fill` sets `x = 5` while `Wait` is open | as before |
