# User Task description

Answer-free schedules for [PC-HUM-02](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list): a User Task's `documentation`, which the cibseven profiles publish as the open task's description ([CIB-EXT-0050](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-ext-0050--a-user-tasks-documentation-is-the-tasks-published-description)), evaluated when the task opens at the JUEL [Task fields level](../../../docs/kernel/semantics/EXPRESSION-SEMANTICS-SPEC.md#task-fields-level). `packages/kernel/test/work-user-task-field-expressions.test.ts` pins the kernel's answer to each case.

Each model holds one User Task, *Review request*, between a None Start and a None End. The start sets the variables the description reads; a schedule whose opening commits completes the task without values.

| Schedule | Model | Case it separates |
|---|---|---|
| [description-literal](description-literal.scenario.json) | [description-literal.bpmn](description-literal.bpmn) | One literal `documentation` text, published as given. |
| [description-joined](description-joined.scenario.json) | [description-joined.bpmn](description-joined.bpmn) | Three texts, the first blank: CIB trims each and joins the non-empty ones with a blank line. |
| [description-expression](description-expression.scenario.json) | [description-expression.bpmn](description-expression.bpmn) | `Review ${caseId}`, where `caseId` is only the task's own input parameter: the description is evaluated after the input mappings, in the task's scope. |
| [description-null](description-null.scenario.json) | [description-null.bpmn](description-null.bpmn) | `${summary}` with `summary` set to `null`: no description is published. |
| [description-integer](description-integer.scenario.json) | [description-integer.bpmn](description-integer.bpmn) | `${count}` with `count` the Integer 3, which is no String: the start rolls back (`task-description-type`). |

Note for the target runners: `description-integer` has an opening that fails inside the start command; the runner must record it as the command outcome rather than as a harness failure.
