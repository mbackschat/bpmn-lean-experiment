# Unusual compensation handler placements

This directory serves [PC-COMPENSATION-04](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list) (the finite handler grammar) and [PC-COMPENSATION-05](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list) (Compensation Event Sub-Process placement and precedence against a boundary handler). Each model places compensation handlers in a way that the parser source of CIB Seven names explicitly; each is project-authored MIT source for the `cibseven-2.2.0` profile and each schedule is answer-free: the retained CIB answer decides whether the definition is admitted. Every schedule of the first table is the start only.

| Schedule and model | Handler form |
|---|---|
| [esp-at-process-level](esp-at-process-level.scenario.json), [model](esp-at-process-level.bpmn) | A Compensation Event Sub-Process directly in the Process. |
| [esp-and-boundary-same-scope](esp-and-boundary-same-scope.scenario.json), [model](esp-and-boundary-same-scope.bpmn) | A Sub-Process that has a Compensation Boundary Event with an associated handler and also contains a Compensation Event Sub-Process. |
| [two-esps-same-scope](two-esps-same-scope.scenario.json), [model](two-esps-same-scope.bpmn) | Two Compensation Event Sub-Processes in one Sub-Process. |
| [two-compensation-boundaries](two-compensation-boundaries.scenario.json), [model](two-compensation-boundaries.bpmn) | Two Compensation Boundary Events on one Human Task, each with its own handler. |
| [association-to-ordinary-activity](association-to-ordinary-activity.scenario.json), [model](association-to-ordinary-activity.bpmn) | A Compensation Boundary Event associated with a Human Task that is not marked `isForCompensation`. |
| [association-to-timer-event-subprocess](association-to-timer-event-subprocess.scenario.json), [model](association-to-timer-event-subprocess.bpmn) | A Compensation Boundary Event associated, in the Sub-Process holding both, with an Event Sub-Process whose start is a Timer start and that is not marked `isForCompensation`. |
| [association-to-marked-timer-event-subprocess](association-to-marked-timer-event-subprocess.scenario.json), [model](association-to-marked-timer-event-subprocess.bpmn) | The same model with the Timer Event Sub-Process marked `isForCompensation`. |
| [handler-with-sequence-flow](handler-with-sequence-flow.scenario.json), [model](handler-with-sequence-flow.bpmn) | A compensation Human Task with an outgoing Sequence Flow to another task. |
| [handler-with-boundary](handler-with-boundary.scenario.json), [model](handler-with-boundary.bpmn) | A compensation Sub-Process with a non-interrupting Escalation Boundary Event of its own, leading to a Human Task. |

## Marks CIB may not read

Two forms whose question is what CIB does with a mark, so their schedules run past the start. A looping Sub-Process as a boundary handler: CIB gives the handler's own asynchronous marks to the inner activity (`BpmnParse.java:2412-2426`) and starts that inner activity directly (`CompensationEventHandler.java:73-78`), so its source suggests that neither the loop nor any asynchronous mark is read. An Event Sub-Process marked `isForCompensation` that no Association names and whose start is a Message start: CIB parses it with the scope's handlers (`BpmnParse.java:928-934`) and arms its start as any Event Sub-Process's.

In the looping models `UserTask_Book` has a Compensation Boundary Event associated with the Sub-Process `SubProcess_Undo`, a parallel Multi-Instance loop of cardinality 2 that runs `UserTask_Undo`; an untargeted throw follows and leads to `UserTask_After`. In the Event Sub-Process models `SubProcess_Order` runs `UserTask_Work` and holds `EventSubProcess_Change`, whose non-interrupting Message start `StartEvent_Change` leads to `UserTask_Change`; an untargeted throw follows and leads to `UserTask_After`.

| Schedule and model | Mark | Journey | Predicted CIB answer |
|---|---|---|---|
| [looping-handler](looping-handler.scenario.json), [model](looping-handler.bpmn) | None beside `isForCompensation`. | `UserTask_Book`, `UserTask_Undo` 1 and 2 and `UserTask_After` complete. | The handler runs once: `UserTask_Undo` 1 stands alone, its completion opens `UserTask_After`, and the completion of `UserTask_Undo` 2 is rejected. |
| [looping-handler-loop-marks](looping-handler-loop-marks.scenario.json), [model](looping-handler-loop-marks.bpmn) | `asyncBefore` and `asyncAfter` on the loop characteristics. | `UserTask_Book` completes; the before jobs of instances 1 and 2 run; `UserTask_Undo` 1 and 2 complete; the after jobs 1 and 2 run; `UserTask_After` completes. | No job stands, so the four job runs and the completion of `UserTask_Undo` 2 are rejected; otherwise as `looping-handler`. |
| [looping-handler-own-before](looping-handler-own-before.scenario.json), [model](looping-handler-own-before.bpmn) | `asyncBefore` on `SubProcess_Undo`. | As `looping-handler`. | No job stands; as `looping-handler`. |
| [looping-handler-own-after](looping-handler-own-after.scenario.json), [model](looping-handler-own-after.bpmn) | `asyncAfter` on `SubProcess_Undo`. | As `looping-handler`. | No job stands; as `looping-handler`. |
| [marked-message-event-subprocess](marked-message-event-subprocess.scenario.json), [model](marked-message-event-subprocess.bpmn) | `isForCompensation` on `EventSubProcess_Change`. | The message reaches `StartEvent_Change`; `UserTask_Change`, `UserTask_Work` and `UserTask_After` complete. | The Message starts the Event Sub-Process, and the throw finds nothing to compensate. |
| [marked-message-event-subprocess-own-after](marked-message-event-subprocess-own-after.scenario.json), [model](marked-message-event-subprocess-own-after.bpmn) | The same with `asyncAfter`. | The same, with the job of `EventSubProcess_Change` run after `UserTask_Change` completes. | The job stands, and its run ends the Event Sub-Process. |

The schedules carry no expected outcome; the retained CIB evidence is the answer. Handler forms with ordinary placement are in [compensation-handler-bodies](../compensation-handler-bodies/README.md) and [compensation-event-subprocess-nesting](../compensation-event-subprocess-nesting/README.md).
