# Decision files

Answer-free schedules for what a DMN 1.3 file holds beside its rules, and for what a file deployed again changes ([PC-AUTO-07](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list), [decision semantics](../../../docs/kernel/semantics/DECISION-SEMANTICS-SPEC.md#parser-and-source-binding)). The profile is `cibseven-2.2.0` with no source overlay. The [hit-policy schedules](../business-rule-hit-policies/README.md) own what a table's rules mean. CIB answered every schedule that has an evidence file beside it as the tables below say (Verify run 52355247828; the `nameless-output-*` schedules and `bound-by-version` run 52367662192).

[bonus.bpmn](bonus.bpmn) starts with the variable `customerClass`, evaluates `customerBonus` and waits at the User Task *Confirm the bonus*, where the variable `bonus` shows which rule answered. Unless the table says otherwise, a table gives 5 for `"gold"` and 1 for every other class, and the schedule starts with `gold`. Every file validates against `DMN13.xsd`, so a refusal is not one of the schema.

## Schedules of one instance

| Schedule | Files | Case it separates |
|---|---|---|
| [value-lists](value-lists.scenario.json) | [value-lists.dmn](value-lists.dmn) | The class `Gold` outside the list `"gold","silver"`, and the output 9 outside the list `1,2`. Predicted CIB answer: neither list is checked, and `bonus` is 9. |
| [default-output](default-output.scenario.json) | [default-output.dmn](default-output.dmn) | No rule matches, and the output states the default 5. Predicted CIB answer: `bonus` is null. The kernel refuses the file (`source.defaultOutputEntry`). |
| [as-the-editor-saves-it](as-the-editor-saves-it.scenario.json) | [as-the-editor-saves-it.dmn](as-the-editor-saves-it.dmn) | The table with everything the table editor of Camunda Modeler 5 adds: its own attributes, diagram, input data, knowledge source, comments, time to live and version tag. The file is written by hand in the editor's form. Predicted CIB answer: as `reduced-to-the-table`. |
| [reduced-to-the-table](reduced-to-the-table.scenario.json) | [reduced-to-the-table.dmn](reduced-to-the-table.dmn) | The same table alone. |
| [time-to-live-empty](time-to-live-empty.scenario.json) | [time-to-live-empty.dmn](time-to-live-empty.dmn) | A decision's `historyTimeToLive` is empty. CIB answer, against the prediction: deployed, since its DMN model reads an empty attribute as an absent one. On a process it refuses the empty value. |
| [time-to-live-negative](time-to-live-negative.scenario.json), [time-to-live-lowercase](time-to-live-lowercase.scenario.json) | [time-to-live-negative.dmn](time-to-live-negative.dmn), [time-to-live-lowercase.dmn](time-to-live-lowercase.dmn) | `-1` and `P5d`. Predicted CIB answer: the deployment is refused. |
| [time-to-live-days](time-to-live-days.scenario.json), [time-to-live-number](time-to-live-number.scenario.json) | [time-to-live-days.dmn](time-to-live-days.dmn), [time-to-live-number.dmn](time-to-live-number.dmn) | `P5D` and `5`. Predicted CIB answer: deployed. |
| [time-to-live-unused-decision](time-to-live-unused-decision.scenario.json) | [time-to-live-unused-decision.dmn](time-to-live-unused-decision.dmn) | `P5d` on a decision that no task names. Predicted CIB answer: the deployment is refused. |
| [time-to-live-process-namespace](time-to-live-process-namespace.scenario.json) | [time-to-live-process-namespace.dmn](time-to-live-process-namespace.dmn) | `P5d` in the namespace of the BPMN extensions, which is not that of the DMN extensions. Predicted CIB answer: deployed. The kernel refuses the attribute as unknown. |
| [without-definitions-id](without-definitions-id.scenario.json), [without-input-id](without-input-id.scenario.json), [without-output-id](without-output-id.scenario.json), [without-rule-id](without-rule-id.scenario.json) | [without-definitions-id.dmn](without-definitions-id.dmn), [without-input-id.dmn](without-input-id.dmn), [without-output-id.dmn](without-output-id.dmn), [without-rule-id.dmn](without-rule-id.dmn) | One `id` missing, which the schema allows. Predicted CIB answer: the deployment is refused. |
| [bound-by-version](bound-by-version.scenario.json) | [reduced-to-the-table.dmn](reduced-to-the-table.dmn) | The task of [bonus-by-version.bpmn](bonus-by-version.bpmn) names its decision with the binding `version` and the number 1. CIB answer: as `reduced-to-the-table`. The kernel refuses the binding (`work.rule.binding`). |
| [one-id-two-decisions-each](one-id-two-decisions-each.scenario.json) | [two-decisions.dmn](two-decisions.dmn), [two-other-decisions.dmn](two-other-decisions.dmn) | Two files with one definitions `id` and two decisions each. Predicted CIB answer: the deployment is refused. |
| [one-id-one-decision-each](one-id-one-decision-each.scenario.json) | [reduced-to-the-table.dmn](reduced-to-the-table.dmn), [one-other-decision.dmn](one-other-decision.dmn) | The same with one decision each. Predicted CIB answer: deployed. |

## A single output without a name

[nameless-output.dmn](nameless-output.dmn) is [reduced-to-the-table.dmn](reduced-to-the-table.dmn) without the `name` of its only output, as the table editor leaves it when nobody fills it in. CIB asks for a name only where a table has several outputs (`DefaultDmnTransform.java:300-315`), and keeps the value of a nameless one under the key `null`. Every schedule starts with `gold`. CIB answered all six as predicted (Verify run 52367662192). The kernel agrees with the first four answers and refuses the last two processes (`work.rule.outputName`).

| Schedule | Process | Case it separates |
|---|---|---|
| [nameless-output-single-entry](nameless-output-single-entry.scenario.json) | [bonus.bpmn](bonus.bpmn) | `singleEntry`. CIB answer: `bonus` is 5. |
| [nameless-output-collect-entries](nameless-output-collect-entries.scenario.json) | [bonus-collect-entries.bpmn](bonus-collect-entries.bpmn) | `collectEntries`. CIB answer: `bonus` is the list of the one value 5. |
| [nameless-output-collect-policy](nameless-output-collect-policy.scenario.json) | [bonus-collect-entries.bpmn](bonus-collect-entries.bpmn) | `collectEntries` over [nameless-output-collect-policy.dmn](nameless-output-collect-policy.dmn), the same table with the hit policy COLLECT, where both rules match. CIB answer: `bonus` is the list 5, 1. |
| [nameless-output-no-variable](nameless-output-no-variable.scenario.json) | [bonus-no-variable.bpmn](bonus-no-variable.bpmn) | Neither a result variable nor a mapping. CIB answer: the process waits at *Confirm the bonus*, and there is no variable `bonus`. |
| [nameless-output-single-result](nameless-output-single-result.scenario.json) | [bonus-single-result.bpmn](bonus-single-result.bpmn) | `singleResult`. CIB answer: `bonusText` is `Bonus: {null=5}`. |
| [nameless-output-result-list](nameless-output-result-list.scenario.json) | [bonus-result-list.bpmn](bonus-result-list.bpmn) | No `mapDecisionResult`, which means `resultList`. CIB answer: `bonusText` is `Bonus: [{null=5}]`. |

No observed value can hold a map whose key is `null`. So in the last two processes the result stays in a variable of the task, which its input parameter `bonus` creates, and an output parameter writes it into the text `bonusText`.

## Population schedules

[first-table.dmn](first-table.dmn) gives 1 and [second-table.dmn](second-table.dmn) gives 2 for the same key. Each process waits at *Register the customer* before it evaluates the decision.

| Schedule | Steps |
|---|---|
| [table-deployed-again-latest](table-deployed-again-latest.population-scenario.json) | Deploy [bonus-later](bonus-later.bpmn) and [bonus-elsewhere](bonus-elsewhere.bpmn) with the first table and start an instance; deploy bonus-later again with the second table; let the instance go on, then start one of the older version and one of the second process. Predicted CIB answer: all three get 2. The kernel gives each the table of its own deployment ([CIB-LIM-0015](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-lim-0015-a-latest-decision-reference-binds-at-program-assembly)). |
| [table-deployed-again-own-deployment](table-deployed-again-own-deployment.population-scenario.json) | The same with [bonus-later-own-deployment](bonus-later-own-deployment.bpmn), whose task has the binding `deployment`, and without a second process. Predicted CIB answer: both get 1, as in the kernel. |
