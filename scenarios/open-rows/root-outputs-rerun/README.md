# Output parameters at the end of an instance's last path

This directory serves [PC-DATA-06](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list): what happens when a flow node with `camunda:inputOutput` output parameters, running directly at its instance's root, leaves by no outgoing flow and so ends the last path there ([CIB-LIM-0006](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-lim-0006-ending-an-instances-last-path-rolls-back-when-the-ending-flow-node-has-output-parameters)). The models are project-authored MIT source for the `cibseven-2.2.0` profile; every schedule is answer-free and CIB Seven `2.2.0` supplies the retained answer. The uncaught-Error form of the same end is in [error-unhandled-outcomes](../error-unhandled-outcomes/README.md).

Every output parameter writes a literal, so it can always read its source.

| Model | Shape |
|---|---|
| [task-no-outflow](task-no-outflow.bpmn) | The Human Task `UserTask_Review`, with the output parameter `decision`, has no outgoing flow. |
| [subprocess-no-outflow](subprocess-no-outflow.bpmn) | The embedded Sub-Process `SubProcess_Batch`, with the output parameter `summary`, has no outgoing flow; inside it the Human Task `UserTask_Check` leads to a None End. |
| [terminate-in-subprocess](terminate-in-subprocess.bpmn) | The same Sub-Process forks inside into `UserTask_Check`, which leads to a Terminate End, and `UserTask_Label`. |
| [called-root-no-outflow](called-root-no-outflow.bpmn) | The root calls `Process_Review` from `CallActivity_Review`; the called root's `UserTask_Review`, with the output parameter `decision`, has no outgoing flow. |
| [fork-no-outflow](fork-no-outflow.bpmn) | A Parallel fork runs `UserTask_Review`, with the output parameter `decision` and no outgoing flow, beside `UserTask_Audit`, which leads to a None End. |
| [esp-in-subprocess-no-outflow](esp-in-subprocess-no-outflow.bpmn) | The same Sub-Process as subprocess-no-outflow, with an interrupting Message Event Sub-Process `EventSubProcess_Abort` inside it whose Human Task `UserTask_RecordAbort` leads to a None End. |

| Scenario | Model | Case it separates |
|---|---|---|
| [task-ends-last-path](task-ends-last-path.scenario.json) | task-no-outflow | Completing the Task ends the only path of the root. |
| [subprocess-ends-last-path](subprocess-ends-last-path.scenario.json) | subprocess-no-outflow | The Sub-Process completes and ends the only path of the root. |
| [terminate-ends-subprocess](terminate-ends-subprocess.scenario.json) | terminate-in-subprocess | The Terminate End ends the Sub-Process while `UserTask_Label` is open inside it, and the Sub-Process then ends the only path of the root. |
| [called-root-ends-last-path](called-root-ends-last-path.scenario.json) | called-root-no-outflow | Completing the Task ends the only path of the called root. |
| [sibling-ended-first](sibling-ended-first.scenario.json) | fork-no-outflow | `UserTask_Audit` completes first, so completing `UserTask_Review` ends the last path of the root. |
| [sibling-still-open](sibling-still-open.scenario.json) | fork-no-outflow | `UserTask_Review` completes while `UserTask_Audit` is open, then `UserTask_Audit` completes the instance. |
| [esp-ends-subprocess](esp-ends-subprocess.scenario.json) | esp-in-subprocess-no-outflow | The Message interrupts `UserTask_Check`; completing `UserTask_RecordAbort` ends the Event Sub-Process, which ends the Sub-Process and so the only path of the root. |

Called instances are addressed by the kernel's derived identifier. The schedules carry no expected outcome, route or Process state; the retained CIB evidence is the answer. A failure inside the command is a command outcome of the schedule, not a harness failure.
