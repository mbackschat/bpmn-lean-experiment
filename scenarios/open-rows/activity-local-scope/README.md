# Which execution an Activity's conditions and locals live on

These project-authored MIT models ask where CIB Seven `2.2.0` reads a condition and keeps a local variable when an Activity is left or a Multi-Instance instance completes: on a Call Activity's own execution, after its output copies ([CIB-INT-0011](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-int-0011--an-activitys-outgoing-conditions-evaluate-before-its-output-writes)), and on the instance's execution of a Multi-Instance User Task, which CIB makes no scope of its own (`BpmnParse.java:4803-4814`). R-49 of the [conformance risk register](../../../docs/kernel/CONFORMANCE-RISK-REGISTER.md) holds the rule these answers settle. The rows are [PC-CF-07](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list), [PC-SCOPE-04](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list), [PC-MI-04](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list) and [PC-MI-05](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list).

In the two Call models the Process `Process_Request` calls `Process_Check`, whose User Task `Assess` waits, and leaves the Call `Check` for `Accept` on a condition or for `Reject` by default. In the others a User Task `Review` runs once for each entry of `items`.

| Model | What its condition reads |
|---|---|
| [call-condition-caller-variable](call-condition-caller-variable.bpmn) | the caller's `eligible`, which no mapping names |
| [call-condition-copied-output](call-condition-copied-output.bpmn) | `approved`, which the Call's output copy writes from the called `verdict` |
| [parallel-own-input](parallel-own-input.bpmn) | the completion condition reads `halt`, an input parameter of the parallel instance |
| [sequential-own-input](sequential-own-input.bpmn) | the same, sequentially |
| [sequential-condition-item](sequential-condition-item.bpmn) | the outgoing condition reads `item`, the sequential loop's element variable, beside a default flow |
| [sequential-condition-item-without-default](sequential-condition-item-without-default.bpmn) | both outgoing conditions read `item`, and no flow is the default |
| [sequential-default-flow](sequential-default-flow.bpmn) | the outgoing condition reads the process's `eligible`, beside a default flow |

| Schedule | Case it exercises |
|---|---|
| [caller-variable](caller-variable.scenario.json) | the caller holds `eligible`, the called instance does not |
| [callee-holds-name](callee-holds-name.scenario.json) | both hold `eligible`, with opposite values |
| [copied-output](copied-output.scenario.json) | the called instance holds `verdict` and an `approved` of the opposite value |
| [parallel-input-condition](parallel-input-condition.scenario.json) | the process's `halt` and the instance's input differ when the first instance completes |
| [sequential-input-condition](sequential-input-condition.scenario.json) | the same, sequentially |
| [parallel-submission-names-input](parallel-submission-names-input.scenario.json) | the first completion submits `halt`, which names the instance's input |
| [sequential-item-condition](sequential-item-condition.scenario.json) | both instances complete, the last entry satisfying the condition |
| [sequential-item-without-default](sequential-item-without-default.scenario.json) | the same, without a default flow |
| [sequential-default-flow](sequential-default-flow.scenario.json) | both instances complete while `eligible` holds |

The schedules carry no expected variable or Process state; the retained CIB evidence is the answer.
