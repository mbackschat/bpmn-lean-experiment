# A Compensation throw whose Event Sub-Process is interrupted

This directory serves [PC-COMPENSATION-02](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list). It asks what becomes of a running compensation handler when the scope of the throw that started it is interrupted. The [model](nested-esp.bpmn) is project-authored MIT source for the `cibseven-2.2.0` profile; every schedule is answer-free and CIB Seven `2.2.0` supplies the retained answer.

## Model

`UserTask_Task` completes in the Process and has the compensation handler `UserTask_UndoTask`. `UserTask_Fail` then ends in the Error `FAIL`, which the interrupting Event Sub-Process `EventSubProcess_E` catches. It forks to an untargeted Compensation throw, `IntermediateThrow_InE`, and to `UserTask_Fail2`, which ends in the Error `FAIL2`. The interrupting Event Sub-Process `EventSubProcess_E2` nested in `EventSubProcess_E` catches that Error and runs `UserTask_Handled`.

## Schedules

| Schedule | What it separates |
|---|---|
| [interrupted-while-undoing](interrupted-while-undoing.scenario.json) | `UserTask_Fail2` completes while `UserTask_UndoTask` is open; the open waits after that command, and the outcome of completing `UserTask_UndoTask` next, show whether the handler outlives its throw's scope |
| [undone-before-interruption](undone-before-interruption.scenario.json) | the control: `UserTask_UndoTask` completes first, so the interruption meets no running handler |

The schedules carry no expected answer.
