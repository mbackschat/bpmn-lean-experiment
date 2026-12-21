# Where a Message delivery's local and triggered-scope variables land

Answer-free witnesses of shape-ledger row S7a, owned by [CIB-EXT-0025](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-ext-0025--message-correlation-by-api-criteria-and-delivered-variables), [CIB-LIM-0197](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-lim-0197--cib-drops-a-correlations-local-or-triggered-scope-variables-with-the-execution-that-holds-them) and [CIB-LIM-0099](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-lim-0099--cib-writes-a-local-variable-of-an-execution-that-is-not-a-scope-into-a-per-path-frame), under the rows [PC-MESSAGE-03](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list), [PC-MESSAGE-04](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list), [PC-MESSAGE-05](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list), [PC-MESSAGE-06](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list) and [PC-MESSAGE-07](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list). CIB Seven `2.2.0` sets a correlation's local variables on the execution that holds the subscription and its triggered-scope variables on the scope the firing starts (`EventHandlerImpl.java:56-70`); these schedules ask where each lands at a catch, a Receive Task, a boundary and an Event Sub-Process start, and what reads it. Every model is project-authored MIT source for the `cibseven-2.2.0` profile with no source overlay; every schedule is answer-free, and the retained CIB evidence is the answer.

## Kernel-admissible witnesses

These models read only with plain `${name}` at sites the kernel admits, and each reads only a name present on its path, since both engines roll back on an absent one (CIB-EXT-0024).

| Model | What it holds |
|---|---|
| [catch](catch.bpmn) | A Message catch `Catch` (`note`), then the User Task `Wait`. |
| [receive](receive.bpmn) | A Receive Task `Receive` (`note`), then the User Task `After`. |
| [host-non-interrupting](host-non-interrupting.bpmn) | The User Task `Host`, whose output parameter `hostSaw` reads `${l}`, with the non-interrupting Message boundary `Nudge` (`note`) to an End. |
| [host-interrupting](host-interrupting.bpmn) | The User Task `Host` on the only root path, with the interrupting Message boundary `Stop` (`note`) to the User Task `After`. |
| [fork-interrupting](fork-interrupting.bpmn) | A Parallel fork into `Host`, with the interrupting Message boundary `Stop` to `After`, and into the User Task `Other`. |
| [multi-instance-boundary](multi-instance-boundary.bpmn) | The parallel Multi-Instance User Task `Review` (cardinality 2, completion `${stop}`) with the non-interrupting Message boundary `Halt` (`note`), then the User Task `Conclude`. |
| [event-subprocess-triggered](event-subprocess-triggered.bpmn) | The User Task `Wait`, the non-interrupting Event Sub-Process `Watch` (`alert`) to `InspectAlert` and the interrupting `Stop` (`halt`) to `InspectHalt`, each `Inspect` with the output parameter `seen` reading `${payload}`. |
| [event-subprocess-local](event-subprocess-local.bpmn) | The User Task `Wait` and the non-interrupting Event Sub-Process `Watch` (`alert`) to the User Task `Inspect`. |
| [event-subprocess-local-nested](event-subprocess-local-nested.bpmn) | The Sub-Process `Sub`, whose output parameter `subSaw` reads `${l}`, holding the User Task `Work` and the non-interrupting Event Sub-Process `Inner` (`poke`). |
| [event-subprocess-inner-conditional](event-subprocess-inner-conditional.bpmn) | The User Task `Wait` and the non-interrupting Event Sub-Process `Outer` (`go`) to the User Task `Hold`, holding the non-interrupting Conditional Event Sub-Process `Inner` (`${t == 'x'}`) to the User Task `Hit`. |

| Schedule | Model | Case it exercises |
|---|---|---|
| [catch-local-and-triggered](catch-local-and-triggered.scenario.json) | catch | `l` and `t` delivered to `Catch`, then `Wait` completes: whether either reaches the root. |
| [receive-local](receive-local.scenario.json) | receive | `l` delivered to `Receive`, then `After` completes. |
| [host-non-interrupting-local](host-non-interrupting-local.scenario.json) | host-non-interrupting | `l` delivered to `Nudge`, then `Host` completes: `hostSaw` reads the host's local. The delivery commits and `hostSaw` is `"L"`, which a delivery that installs no variable on the host would not give (it ends with another command outcome). Which End the Process reaches, `End` or `NudgeEnd`, is not carried. |
| [host-interrupting-triggered](host-interrupting-triggered.scenario.json) | host-interrupting | `t` delivered to `Stop`, then `After` completes: whether `t` lands at the root. |
| [multi-instance-boundary-local](multi-instance-boundary-local.scenario.json) | multi-instance-boundary | `stop = true` delivered to `Halt` as a local, then the first `Review` instance completes: whether the completion condition reads the body's local. |
| [event-subprocess-non-interrupting-triggered](event-subprocess-non-interrupting-triggered.scenario.json) | event-subprocess-triggered | `payload` delivered to `Watch`'s start on the triggered scope, then `InspectAlert` and `Wait` complete. |
| [event-subprocess-interrupting-triggered](event-subprocess-interrupting-triggered.scenario.json) | event-subprocess-triggered | The same through the interrupting `Stop`. |
| [event-subprocess-local](event-subprocess-local.scenario.json) | event-subprocess-local | `l` delivered to `Watch`'s start as a local: whether it lands at the root. |
| [event-subprocess-local-nested](event-subprocess-local-nested.scenario.json) | event-subprocess-local-nested | `l` delivered to `Inner`'s start, then `Work` completes: `subSaw` reads `Sub`'s local. |
| [event-subprocess-inner-conditional](event-subprocess-inner-conditional.scenario.json) | event-subprocess-inner-conditional | The root starts with `t = "a"`; `t = "x"` delivered to `Outer`'s start on the triggered scope: whether `Hit` opens decides where the kernel installs the values (CIB-EXT-0025). |
| [fork-interrupting-triggered](fork-interrupting-triggered.scenario.json) | fork-interrupting | `t` delivered to `Stop` beside `Other`; the kernel refuses (`delivery-variables-triggered-scope-beside-path`). |
| [host-non-interrupting-triggered](host-non-interrupting-triggered.scenario.json) | host-non-interrupting | `t` delivered to `Nudge`; the kernel refuses (`delivery-variables-triggered-scope-beside-path`). |
| [receive-triggered](receive-triggered.scenario.json) | receive | `t` delivered to `Receive`; the kernel refuses (`delivery-variables-triggered-scope-receive-task`). |
| [event-subprocess-target-clash](event-subprocess-target-clash.scenario.json) | event-subprocess-local | `x` delivered to `Watch`'s start both outward and as a local; the kernel refuses (`delivery-variables-target-clash`). |

## CIB-only register evidence

These models read through `execution.getVariable`, an execution listener or an Event's `camunda:inputOutput`, which kernel admission refuses (`expression.juel.engineContext`, `listener.execution.profile`, `event.inputOutput`), so the kernel answers each with a refused deployment; their CIB answers are register evidence only.

| Model | What it holds |
|---|---|
| [catch-read](catch-read.bpmn) | The model `catch` whose catch has the output parameters `catchSawL`, `catchSawT` and `catchSawX`, each reading its name through `execution.getVariable`. |
| [receive-read](receive-read.bpmn) | The model `receive` whose Receive Task has the output parameter `receiveSawT` and whose `After` has `laterSawT`, both reading `t`. |
| [receive-multi-instance](receive-multi-instance.bpmn) | The model `receive` with `Receive` a parallel Multi-Instance (cardinality 1) whose end listener copies `l` into `instanceSawL`. |
| [host-interrupting-listeners](host-interrupting-listeners.bpmn) | The model `host-interrupting` whose `Host` has two end listeners copying `l` into `hostSawL` and `t` into `hostSawT`. |
| [fork-interrupting-read](fork-interrupting-read.bpmn) | The model `fork-interrupting` whose `After` has the output parameter `afterSawT` reading `t`. |
| [host-non-interrupting-read](host-non-interrupting-read.bpmn) | The User Task `Host` with the non-interrupting Message boundary `Nudge` to the User Task `Side`, whose output parameter `sideSawT` reads `t`. |
| [event-subprocess-start-listener](event-subprocess-start-listener.bpmn) | The model `event-subprocess-local` whose `Watch` has a start listener copying `t` into `startSawT`. |
| [event-subprocess-interrupted-listener](event-subprocess-interrupted-listener.bpmn) | The User Task `Wait` with an end listener copying `l` into `waitSawL`, and the interrupting Event Sub-Process `Stop` (`halt`) to `Inspect`. |

| Schedule | Model | Case it exercises |
|---|---|---|
| [catch-read-local-and-triggered](catch-read-local-and-triggered.scenario.json) | catch-read | The catch's frame holds `l` and `t`, the root neither. |
| [catch-read-target-clash](catch-read-target-clash.scenario.json) | catch-read | `x` delivered outward as `out` and as a local `loc`: CIB's outward-then-local order. |
| [receive-read-triggered](receive-read-triggered.scenario.json) | receive-read | A Receive Task's triggered value, read by its outputs and a later task. |
| [receive-multi-instance-local](receive-multi-instance-local.scenario.json) | receive-multi-instance | A Multi-Instance Receive Task's local, read by the instance's end listener. |
| [host-interrupting-listeners](host-interrupting-listeners.scenario.json) | host-interrupting-listeners | What the host's end listeners see at its cancellation: the local, not the triggered value. |
| [fork-interrupting-read-triggered](fork-interrupting-read-triggered.scenario.json) | fork-interrupting-read | An interrupting boundary's triggered value beside another path. |
| [host-non-interrupting-read-triggered](host-non-interrupting-read-triggered.scenario.json) | host-non-interrupting-read | A non-interrupting boundary's triggered value on its own path. |
| [event-subprocess-start-listener](event-subprocess-start-listener.scenario.json) | event-subprocess-start-listener | Whether the Event Sub-Process's start listener runs before its triggered value is set. |
| [event-subprocess-interrupted-listener](event-subprocess-interrupted-listener.scenario.json) | event-subprocess-interrupted-listener | Whether an interrupted sibling's end listener sees the Event Sub-Process's local. |

## Notes for the target runners

- Every delivery addresses the waiting element's first activation: the catch, the Receive Task, the boundary, or the Event Sub-Process's start Event, as [event-subprocess-async-payload](../event-subprocess-async-payload/README.md) addresses its start.
- The runner projects the root scope's variables alone, so a value kept in a frame is observed through an output parameter or a listener that writes a root variable, or by its absence at the root.
