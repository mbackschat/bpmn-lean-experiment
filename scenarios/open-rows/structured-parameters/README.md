# Structured parameters

Answer-free schedules for [PC-DATA-05](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list): a `camunda:inputParameter` or `outputParameter` whose value is a `camunda:list` or `camunda:map`, which the kernel builds as CIB's parser-built value providers do ([CIB-EXT-0063](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-ext-0063--a-camundalist-or-camundamap-parameter-builds-its-value-at-its-document-position)). `packages/kernel/test/structured-parameters.test.ts` pins the kernel's answer to each case; the deployment cases are rows of `packages/kernel/test/admission-refusals-data.test.ts`.

Every schedule observes through a User Task's inputs or the root variables, never an effect's arguments, which no CIB evidence compares (CIB-OP-0013).

| Schedule | Model | Case it separates |
|---|---|---|
| [nested-kinds](nested-kinds.scenario.json) | [nested-kinds](nested-kinds.bpmn) | An input List of `a`, an empty value, a blank value, `${n}` (the Integer 3), the text `5`, a nested List of two equal Strings and a nested Map: empty and blank leaves are null, `5` stays a String, nested kinds keep their kind and duplicates, and the mixed root is a List. |
| [map-duplicates](map-duplicates.scenario.json) | [map-duplicates](map-duplicates.bpmn) | Map entries `b`, `a` → `${missing}`, `a` → `second` in document order: the start commits, since the earlier duplicate is never evaluated, and `a` holds `second`. |
| [failing-leaf](failing-leaf.scenario.json) | [failing-leaf](failing-leaf.bpmn) | A List leaf `${missing}` in the second of two input parameters, reached by completing the task before it: that completion rolls back and the first parameter's local is never installed (CIB-EXT-0024). |
| [structured-output](structured-output.scenario.json) | [structured-output](structured-output.bpmn) | Output parameters writing a Map with a leaf read from the submission and an all-String List to root variables: the Map's entries in key order, and the List observed as a root String list (CIB-OP-0015). |
| [position](position.scenario.json) | [position](position.bpmn) | Outputs `a`, a structured List, then the scalar `b` = `${a}`: the structured parameter runs at its document position and the later output reads it. |
| [nested-string-list](nested-string-list.scenario.json) | [nested-string-list](nested-string-list.bpmn) | The start variable `tags`, a root String list, nested as `[${tags}]`: the nested member is stored as a List of Strings. |
| [entry-without-key](entry-without-key.scenario.json) | [entry-without-key](entry-without-key.bpmn) | A Map entry without `key`: CIB refuses the deployment (`deployment.parameter.entryKey`). |
| [several-values](several-values.scenario.json) | [several-values](several-values.bpmn) | A parameter holding two child elements: CIB refuses the deployment (`deployment.parameter.severalValues`). |
| [script-without-format](script-without-format.scenario.json) | [script-without-format](script-without-format.bpmn) | A `camunda:script` value without `scriptFormat`: CIB refuses the deployment (`deployment.parameter.scriptFormat`). |

CIB's evaluation order of a Map's keys, the UTF-16 order of their texts, is not observable at the runner's boundary, which reads no failure code; it rests on the cited source and the kernel's unit test, and `map-duplicates` is its observable consequence.
