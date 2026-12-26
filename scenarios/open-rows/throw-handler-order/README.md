# Throws and their handlers in one Process instance

Answer-free witnesses for the order CIB Seven `2.2.0` runs a throw's own continuation and the handlers the throw starts in the same instance tree, for the Signal throw ([PC-SIGNAL-01](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list)) and the Escalation throw ([PC-ESCALATION-01](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list)). BPMN leaves the order open (§13.3.1), so the standards profile refuses such a race ([branch-fan-out-order](../branch-fan-out-order/README.md)); under `cibseven-2.2.0` the schedule of [CIB-OP-0016](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-op-0016--a-splits-branches-run-in-declaration-order-each-to-its-next-wait-join-or-end) decides. The schedules carry no expected state; the retained CIB evidence is the answer. The models are project-authored MIT source.

In the first six schedules the thrower's side writes `outcome = thrower` and each handler `outcome = handler` (`catcher` in the reused Escalation model), each through a Sub-Process's output parameter, and a Human Task then stays open: the value left is the later writer's.

## Schedules

| Schedule | Model | Question |
|---|---|---|
| [signal-event-subprocess](signal-event-subprocess.scenario.json) | [signal-event-subprocess](signal-event-subprocess.bpmn) | An intermediate Signal throw starts a non-interrupting Event Sub-Process of its own Process: which side writes last. |
| [signal-boundary](signal-boundary.scenario.json) | [signal-boundary](signal-boundary.bpmn) | The same with a non-interrupting boundary on the Sub-Process that holds the throw. |
| [signal-two-receivers](signal-two-receivers.scenario.json) | [signal-two-receivers](signal-two-receivers.bpmn) | The same with both receivers. Both handlers write one value, because CIB takes the receivers from an unordered set: the value left does not depend on which handler runs first. |
| [signal-end-boundary](signal-end-boundary.scenario.json) | [signal-end-boundary](signal-end-boundary.bpmn) | A Signal End ends the Sub-Process its non-interrupting boundary is attached to, and the thrower's side writes after the Sub-Process: which side writes last. |
| [escalation-event-subprocess](escalation-event-subprocess.scenario.json) | [escalation-event-subprocess](escalation-event-subprocess.bpmn) | The first schedule with an Escalation throw. |
| [escalation-boundary](escalation-boundary.scenario.json) | [escalation-vs-thrower](../branch-fan-out-order/escalation-vs-thrower.bpmn) | The second with an Escalation throw, on the model the standards profile refuses. |
| [called-heard-inside-interrupting](called-heard-inside-interrupting.scenario.json) | [called-heard-inside-interrupting](called-heard-inside-interrupting.bpmn) | A called Process ends with a Signal that its own interrupting Event Sub-Process and an interrupting boundary around the Call both hear: what is left open. |
| [called-heard-inside-non-interrupting](called-heard-inside-non-interrupting.scenario.json) | [called-heard-inside-non-interrupting](called-heard-inside-non-interrupting.bpmn) | The same with a non-interrupting Event Sub-Process. |
| [called-heard-inside-interrupting-later-name](called-heard-inside-interrupting-later-name.scenario.json), [called-heard-inside-non-interrupting-later-name](called-heard-inside-non-interrupting-later-name.scenario.json) | the same two | The same with an instance identifier that sorts after the called instance's (`call:…`), where `Instance_1` sorts before it. The kernel orders a Signal's receivers by that identifier ([CIB-OP-0019](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-op-0019--a-signal-throws-own-state-receivers-fire-inside-the-throwing-step-the-others-through-its-broadcast-intent)); CIB never sees it. |
