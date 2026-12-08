# Start forms

Answer-free schedules for [PC-HUM-02](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list): a form on a process's start, which CIB reads only on the initial start, its None or Timer start, else its only start, and which the cibseven profiles carry as passive definition metadata ([CIB-EXT-0060](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-ext-0060--the-initial-starts-form-is-carried-as-passive-metadata)). No observation carries a start form, so each schedule separates which start the kernel takes as initial by whether it admits the form there. The refusal rows in `packages/kernel/test/admission-refusals-starts.test.ts` pin the admission answers.

Each model's starts lead to their own User Task, *Review*, and None End; each form has a `camunda:formKey` and one `string` field.

| Schedule | Model | Case it separates |
|---|---|---|
| [initial-none](initial-none.scenario.json) | [initial-none.bpmn](initial-none.bpmn) | A Message start declared before a None start with the form; a start by definition opens `Task_FromNone`. |
| [initial-timer](initial-timer.scenario.json) | [initial-timer.bpmn](initial-timer.bpmn) | A Message start declared before a Timer start with the form; the Message start opens `Task_FromMessage`. |
| [initial-message-only](initial-message-only.scenario.json) | [initial-message-only.bpmn](initial-message-only.bpmn) | A lone Message start with the form, initial as the only start; it opens `Task_FromMessage`. |
| [not-initial](not-initial.scenario.json) | [not-initial.bpmn](not-initial.bpmn) | Forms on a Message start and on the None start beside it: CIB drops the Message start's form and starts at the None start, while the kernel refuses the deployment (`start.form.notInitial`). |

The CIB probes of 2026-12-07 that read CIB's `initialActivityId` for these three start layouts used models that were not kept; these models re-pose them as runs.
