# Data arrows drawn in Camunda Modeler

These project-authored MIT models ask how CIB Seven `2.2.0` treats a data arrow drawn in Camunda Modeler. The Modeler stores an arrow into a task as a `property` named `__targetRef_placeholder` on the task plus a `dataInputAssociation` to it, and an arrow out of a task as a `dataOutputAssociation` without a `sourceRef`; neither has an `ioSpecification`. A `property` on a User Task makes CIB treat the task as a scope (`BpmnParse#parseProperty`, `activity.setScope(true)`), which can change where an input parameter lives in a loop. The kernel reads the bare `property` and ignores the arrow into the User Task as CIB does ([CIB-LIM-0202](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-lim-0202--a-data-arrow-drawn-into-a-user-task-is-ignored-and-its-property-makes-the-task-a-scope)); it refuses the arrow out of a task (`data.associationSources`, `data.store`) and the mapped `property` (`reader.unknownProperty`) at deployment. The rows are [PC-BASIC-04](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list) and [PC-DATA-04](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list).

The loop models are [sequential-own-input](../activity-local-scope/sequential-own-input.bpmn) and [parallel-own-input](../activity-local-scope/parallel-own-input.bpmn) with the named additions: a User Task `Review` runs once for each entry of `items`, has the input parameter `halt` read from `stopNow`, and its completion condition reads `halt`. Their controls without a `property` are the existing schedules [sequential-input-condition](../activity-local-scope/sequential-input-condition.scenario.json) and [parallel-input-condition](../activity-local-scope/parallel-input-condition.scenario.json), whose start variables and first completion the loop schedules here repeat. The parallel loop has no second property name: the name question is asked once, sequentially.

In the other models a User Task `Review` without a loop is followed by the User Task `Conclude`. The Data Object and its Reference are both named `request`, the Data Store and its Reference both `ledger`.

| Model | What it adds to `Review` |
|---|---|
| [sequential-property](sequential-property.bpmn) | sequential loop; a bare `property` named `__targetRef_placeholder` |
| [sequential-property-other-name](sequential-property-other-name.bpmn) | the same with the `property` named `note` |
| [sequential-input-arrow](sequential-input-arrow.bpmn) | sequential loop; the drawn input arrow from a Data Object Reference |
| [parallel-property](parallel-property.bpmn) | parallel loop; the bare placeholder `property` |
| [parallel-input-arrow](parallel-input-arrow.bpmn) | parallel loop; the drawn input arrow from a Data Object Reference |
| [plain-input-arrow](plain-input-arrow.bpmn) | the drawn input arrow from a Data Object Reference |
| [plain-input-arrow-store](plain-input-arrow-store.bpmn) | the drawn input arrow from a Data Store Reference |
| [plain-output-arrow](plain-output-arrow.bpmn) | the drawn output arrow to a Data Object Reference |
| [plain-output-arrow-store](plain-output-arrow-store.bpmn) | the drawn output arrow to a Data Store Reference |
| [declared-output](declared-output.bpmn) | the control: an `ioSpecification` with the Data Output `request` and an output arrow from it to the Data Object Reference |
| [sequential-property-unnamed](sequential-property-unnamed.bpmn) | sequential loop; a bare `property` without a name |
| [two-input-arrows](two-input-arrows.bpmn) | two drawn input arrows, from the references `request` and `policy`, into the one placeholder `property` |
| [async-after-property](async-after-property.bpmn) | `camunda:asyncAfter`, the bare placeholder `property` and no outgoing flow; no `Conclude` follows |
| [property-mapped](property-mapped.bpmn) | a `property` named `copy` with `camunda:src="original"` and `camunda:dst="returned"` |

| Schedule | Question |
|---|---|
| [sequential-property](sequential-property.scenario.json) | Does the loop end after the first completion as it does without the `property`, and which variables does the process hold? |
| [sequential-property-other-name](sequential-property-other-name.scenario.json) | The same: does the property's name matter? |
| [sequential-input-arrow](sequential-input-arrow.scenario.json) | The same with the whole drawn arrow. |
| [parallel-property](parallel-property.scenario.json) | The same question for the parallel loop. |
| [parallel-input-arrow](parallel-input-arrow.scenario.json) | The same with the whole drawn arrow. |
| [plain-input-arrow-absent](plain-input-arrow-absent.scenario.json) | No process variable `request`: does `Review` open and complete, and does any variable appear? |
| [plain-input-arrow-present](plain-input-arrow-present.scenario.json) | A process variable `request` is set: the same, and is it kept as it was? |
| [plain-input-arrow-store](plain-input-arrow-store.scenario.json) | Does the arrow from a Data Store deploy, and does any variable appear? |
| [plain-output-arrow](plain-output-arrow.scenario.json) | The completion submits `request` and `decision`: which of the two does the process hold? |
| [plain-output-arrow-store](plain-output-arrow-store.scenario.json) | The completion submits `ledger` and `decision`: the same question. |
| [declared-output](declared-output.scenario.json) | The completion submits `request` and `decision` to a declared Data Output: the same question. |
| [property-mapped](property-mapped.scenario.json) | `original` is set at the start: does the process hold `returned` while `Review` is open or after it completes? |

`BpmnParse` reads a `property` of a User Task only (`parseUserTask`), with the extension attributes `type`, `src`, `srcExpr`, `dst`, `dstExpr`, `link` and `linkExpr`, and `ExecutionEntity#initialize` applies the declarations when the task's scope starts.

The second group of questions was asked on 2026-12-27; a schedule without a `cibseven-evidence.json` beside it is not answered yet.

| Schedule | Question |
|---|---|
| [two-input-arrows](two-input-arrows.scenario.json) | Neither source is set: does the model deploy, does `Review` open and complete, and does any variable appear? The control is plain-input-arrow-absent, with one arrow. |
| [sequential-property-unnamed](sequential-property-unnamed.scenario.json) | Does the loop go on after the first completion as it does with the named `property` of sequential-property, the control? |
| [parallel-property-submits-input](parallel-property-submits-input.scenario.json) | On [parallel-property](parallel-property.bpmn), `halt` starts false for the process and for each instance's input, and the first completion submits `halt` as true: does the loop end, and does the process's `halt` change? |
| [parallel-submits-input](parallel-submits-input.scenario.json) | The control without a `property`: the same schedule on [parallel-own-input](../activity-local-scope/parallel-own-input.bpmn). |
| [async-after-property](async-after-property.scenario.json) | Does `Review` leave a job when it completes, and does the job's run end the instance? The kernel refuses the model (`job.asynchronous.noOutflowScope`), since CIB keeps the scope until that run; the control without a `property` is [finish-job-root](../continuation-job-failure/finish-job-root.scenario.json). |

The schedules carry no expected variable or Process state; the retained CIB evidence is the answer.
