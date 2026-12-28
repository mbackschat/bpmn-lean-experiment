# Variable commands that name a process instance, and loop counters

These project-authored MIT models ask where CIB Seven `2.2.0` writes and removes a variable when the caller names the process instance instead of a step, and what a loop does when a caller changes its counters. The first question is `RuntimeService.setVariables` and `removeVariables` on the instance's own execution ([CIB-EXT-0079](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-ext-0079--a-callers-variable-command-counts-as-data-from-outside-the-process)); the second belongs to [CIB-LIM-0020](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-lim-0020-a-target-named-like-a-multi-instance-counter-inside-an-instance-is-refused). CIB's retained answers agree with the kernel on the first question. On the second they differ: the kernel refuses the command (`variable-loop-counter`) and CIB commits it. The rows are [PC-DATA-04](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list), [PC-MI-04](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list) and [PC-MI-05](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list).

| Model | What it holds |
|---|---|
| [hiding-region](hiding-region.bpmn) | The Sub-Process `Region` has input parameters `level` and `note`, which hide the process's variables of those names. A Conditional catch waits for `${level == 5}` inside `Region` and another one outside it. |
| [called-instance](called-instance.bpmn) | The Call `Check` copies `level` into the called process. A Conditional catch waits for `${level == 5}` in the called process and another one in the caller. |
| [sequential-loop](sequential-loop.bpmn), [parallel-loop](parallel-loop.bpmn) | The User Task `Review` runs three times, then `After`. |

| Schedule | Case it exercises |
|---|---|
| [set-at-instance-past-hiding-region](set-at-instance-past-hiding-region.scenario.json) | `level = 5` is set at the process instance |
| [set-inside-hiding-region](set-inside-hiding-region.scenario.json) | the same at the User Task inside `Region` |
| [remove-at-instance-past-hiding-region](remove-at-instance-past-hiding-region.scenario.json) | `note` is removed at the process instance, then at the User Task inside `Region` |
| [set-at-called-instance](set-at-called-instance.scenario.json) | `level = 5` is set at the called instance |
| [set-at-calling-instance](set-at-calling-instance.scenario.json) | the same at the calling instance |
| [unknown-and-ended-called-instance](unknown-and-ended-called-instance.scenario.json) | the command names an instance that never ran, then the called instance after its end |
| [sequential-loop-count-lowered](sequential-loop-count-lowered.scenario.json), [parallel-loop-count-lowered](parallel-loop-count-lowered.scenario.json) | `nrOfInstances = 1` is set at a running instance of `Review`, which then completes; CIB rolls the completion of the sequential loop back and commits that of the parallel one, whose other two instances stay open |
| [sequential-loop-count-removed](sequential-loop-count-removed.scenario.json) | `nrOfInstances` is removed there instead; CIB rolls the completion back |
