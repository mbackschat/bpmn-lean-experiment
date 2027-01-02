# Task listeners of a Human Task

Answer-free witnesses for [PC-HUM-01](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list), owned by R-18 and R-67 of the [conformance risk register](../../../docs/kernel/CONFORMANCE-RISK-REGISTER.md#verdicts): what a `camunda:taskListener` of a User Task writes when CIB Seven `2.2.0` runs it, which the kernel carries in the IL (`TaskListener`) and refuses at admission until a task listener has a body to run ([CIB-LIM-0178](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-lim-0178--execution-and-task-listeners-are-refused)). Both models are project-authored MIT source for the `cibseven-2.2.0` profile with no source overlay; every schedule is answer-free, and the retained CIB evidence is the answer.

## Models

| Model | What it holds |
|---|---|
| [create-listener](create-listener.bpmn) | The Human Task `Review_Order` with a `create` task listener whose `expression` sets `reviewOpened` to `yes` through `task`. The kernel refuses it as `listener.task.profile`. |
| [assignment-script-listener](assignment-script-listener.bpmn) | The Human Task `Review_Order`, assigned to `demo` by `camunda:assignee`, with an `assignment` task listener whose JavaScript `camunda:script` copies the task's assignee into `assignedTo`. The kernel refuses it as `listener.task.script`. |

## Schedules

| Schedule | Model | Question |
|---|---|---|
| [create-listener](create-listener.scenario.json) | create-listener | The instance starts and `Review_Order` is completed: whether the `create` listener's write is an instance variable when the task opens and after it completes. |
| [assignment-script-listener](assignment-script-listener.scenario.json) | assignment-script-listener | The instance starts and `Review_Order` is completed: whether a task created with an assignee runs its `assignment` listener, and what it records. |
