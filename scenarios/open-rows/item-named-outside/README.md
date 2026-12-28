# A Sub-Process's Property named from outside

These project-authored MIT models ask what CIB Seven `2.2.0` does when a Sub-Process declares a Property `x` and an element outside the Sub-Process names `x`. BPMN 2.0.2 lets only the Sub-Process and its contents access the Property (§10.4.1); by its source, CIB reads a `bpmn:property` of a User Task only, so it should know one variable `x` ([CIB-LIM-0213](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-lim-0213--a-model-that-names-a-sub-processs-property-or-data-object-from-outside-the-sub-process-is-refused)). The kernel refuses both models at deployment (`data.itemNamedOutside`). The schedules carry no expected answer.

In both models the Sub-Process `Region` holds the User Task `Fill`.

| Model | What names `x` outside `Region` |
|---|---|
| [gateway-after-region](gateway-after-region.bpmn) | the condition `${x == 5}` of the gateway after `Region`, which leads to `Accept`; the default flow leads to `Reject` |
| [condition-beside-region](condition-beside-region.bpmn) | the Conditional catch `Wait` on a parallel branch, `${x == 5}`, before the User Task `Reached` |

| Schedule | Case it exercises |
|---|---|
| [start-value-read-after-region](start-value-read-after-region.scenario.json) | the start brings `x = 5` and `Fill` completes without a value |
| [submitted-value-read-after-region](submitted-value-read-after-region.scenario.json) | the start brings `x = 1` and `Fill` submits `x = 5` |
| [submitted-value-meets-condition](submitted-value-meets-condition.scenario.json) | the same while `Wait` is open |
| [caller-value-meets-condition](caller-value-meets-condition.scenario.json) | a variable command at `Fill` sets `x = 5` while `Wait` is open |
