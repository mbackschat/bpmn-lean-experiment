# User Task field expressions

Answer-free schedules for [PC-HUM-02](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list) at the JUEL [Task fields level](../../../docs/kernel/semantics/EXPRESSION-SEMANTICS-SPEC.md#task-fields-level): a User Task whose name, assignee, candidates, dates or priority is an expression CIB evaluates when the task opens. The expression semantics own the meaning; `packages/kernel/test/work-user-task-field-expressions.test.ts` pins the kernel's answer to each case.

Each model holds one User Task, *Review request*, between a None Start and a None End. The start sets the variables the expressions read; a schedule that the opening commits completes the task without values.

| Schedule | Model | Case it separates |
|---|---|---|
| [assignee-local-input](assignee-local-input.scenario.json) | [assignee-local-input.bpmn](assignee-local-input.bpmn) | `camunda:assignee="${reviewer}"`, where `reviewer` is only the task's own input parameter `${requester}-lead`: the fields are evaluated after the input mappings, in the task's scope. |
| [candidate-null](candidate-null.scenario.json) | [candidate-null.bpmn](candidate-null.bpmn) | `camunda:candidateUsers="${reviewers}"` with `reviewers` set to `null`. |
| [candidate-list](candidate-list.scenario.json) | [candidate-list.bpmn](candidate-list.bpmn) | `camunda:candidateGroups="audit,${groups}"` with `groups` a List of two Strings: a literal entry beside one evaluated to a List. |
| [assignee-integer](assignee-integer.scenario.json) | [assignee-integer.bpmn](assignee-integer.bpmn) | `camunda:assignee="${rank}"` with `rank` the Integer 7, which is no String. |
| [priority-long](priority-long.scenario.json) | [priority-long.bpmn](priority-long.bpmn) | `camunda:priority="${weight}"` with `weight` the Integer 3000000000, outside Java's `int`. |
| [priority-negative](priority-negative.scenario.json) | [priority-long.bpmn](priority-long.bpmn) | the same expression with `weight` the Integer -5. |
| [priority-quotient](priority-quotient.scenario.json) | [priority-quotient.bpmn](priority-quotient.bpmn) | `camunda:priority="${weight / 10}"` with `weight` the Integer 29, so the Double 2.9. Predicted CIB answer: the priority 2. |
| [due-date-duration](due-date-duration.scenario.json) | [due-date-duration.bpmn](due-date-duration.bpmn) | `camunda:dueDate="${term}"` with `term` the String `P1D`, a duration rather than a UTC instant. |
| [fields-composite](fields-composite.scenario.json) | [fields-composite.bpmn](fields-composite.bpmn) | `name="Review ${caseId}"`, `camunda:candidateUsers="${team}"` with `team` = `amy , bo,cy`, `camunda:followUpDate="${followUp}"` with a UTC instant and `camunda:priority="${rank}"` with the String `042`: a composite name, a String split at commas with spaces, an instant and a priority parsed from text. |

Notes for the target runners:

- `candidate-null` and `assignee-integer` have an opening that can fail inside the start command; the runner must record it as the command outcome rather than as a harness failure.
- `priority-long` and `due-date-duration` are cases the kernel declares `unsupported`; a CIB answer there records CIB's behavior without a kernel claim.
