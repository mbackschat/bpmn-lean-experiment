# Process listeners and where a trigger's values land

Answer-free witnesses for [PC-MESSAGE-03](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list), [PC-MESSAGE-04](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list) and [PC-SCOPE-07](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list), owned by R-18 and R-69 of the [conformance risk register](../../../docs/kernel/CONFORMANCE-RISK-REGISTER.md#verdicts). They ask four questions:
- whether a start's values and a process start listener's write reach a root Conditional Event Sub-Process before the start Event begins;
- whether the listeners of a Message catch, a Message boundary, its interrupted host and an Event-Based arm see the delivered variables;
- in which order, and marked cancelled or not, the process end listener runs against the other paths' end listeners at a root Terminate End and after an uncaught Error;
- in which order a cancellation runs the end listeners of a caller, its Call, the called process and the called instance's task;
- whether a BPMN Error a called process's start or end listener raises reaches the Error boundary of its Call or rolls the command back.

Every listener is a JavaScript `camunda:script` that copies or appends what it reads, or in the two `called-*-listener-raises` models throws a BPMN Error.

## Models

| Model | What it holds |
|---|---|
| [start-values-conditional](start-values-conditional.bpmn) | A process start listener that sets `go` when `viaListener` is true. A root non-interrupting Conditional Event Sub-Process `Watch` on `${go}`, leading to the Human Task `Watched`. The main path `Start -> Wait -> End`. |
| [start-interrupting-conditional](start-interrupting-conditional.bpmn) | The same process start listener. An interrupting root Conditional Event Sub-Process `Watch` on `${go}`. The start Event `Start`, whose start listener appends `s` to `runs`, before the Human Task `Wait`. |
| [trigger-values-listeners](trigger-values-listeners.bpmn) | A fork to two paths. On one, the Message catch `Catch`, whose end listener copies `refCatch` into `seenCatch`. On the other, the Human Task `Host`, whose end listener records `refPing` and its cancelled mark in `hostSaw`, with the interrupting Message boundary `Ping`, whose start and end listeners copy `refPing` into `seenPingStart` and `seenPingEnd`, leading to the Human Task `Handler`. |
| [trigger-values-host-local](trigger-values-host-local.bpmn) | The Human Task `Host`, whose input parameter declares the local `refPing`, with the same end listener and the interrupting Message boundary `Ping`, whose start listener copies `refPing` into `seenPingStart`. |
| [trigger-values-arm](trigger-values-arm.bpmn) | The Event-Based Gateway `Gate`, whose end listener copies `refArm` into `seenGate`, with the Message arms `Arm` and `OtherArm`. `Arm`'s start and end listeners copy `refArm` into `seenArmStart` and `seenArmEnd`, before the Human Task `After`. |
| [root-terminate-ends](root-terminate-ends.bpmn) | A process end listener appending `p` and the cancelled mark (`c` or `n`) to `order`. A fork to the Human Task `Other`, whose end listener appends `o` and its mark, and the Human Task `Trigger`, leading to a root Terminate End. |
| [root-error-uncaught](root-error-uncaught.bpmn) | The same process and `Other`. `Trigger` leads to an Error End Event `UNHANDLED` that nothing catches. |
| [called-start-listener-raises](called-start-listener-raises.bpmn) | The Call `Call`, with the Error boundary `Caught` on `RAISED` leading to the Human Task `Handled`, and leaving to the Human Task `After`. The called process's start listener raises `RAISED`; its path is `Called_Start -> Hold -> Called_End`. |
| [called-end-listener-raises](called-end-listener-raises.bpmn) | The same caller; the called process's end listener raises `RAISED` instead. |
| [cancel-called-order](cancel-called-order.bpmn) | A caller with the same process end listener. A fork to the Call `Call` and to the `asyncBefore` Service Task `Dispatch`. `Call` has an end listener appending `k`, passes `order` in, and has the interrupting Message boundary `Stop`. The called process has an end listener appending `q`, and the Human Task `Hold`, whose end listener appends `h`. |

## Schedules

| Schedule | Model | What it asks |
|---|---|---|
| [start-values-satisfy](start-values-satisfy.scenario.json) | start-values-conditional | The instance starts with `go` true: whether `Watched` waits beside `Wait` after the start. |
| [start-listener-satisfies](start-listener-satisfies.scenario.json) | start-values-conditional | `go` false and `viaListener` true, so only the process start listener makes `go` true: whether `Watch` starts once, and at the start. CIB's retained answer starts it four times, at the root's first evaluation and for each of the three delayed writes, the start variables' creates and the listener's update ([CIB-INT-0100](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-int-0100--a-starting-instances-delayed-variable-events-are-offered-at-its-start-events-begin)), as `start-values-satisfy`'s three are one and two creates. |
| [start-nothing-satisfies](start-nothing-satisfies.scenario.json) | start-values-conditional | Neither makes `go` true: the comparison for the two above. |
| [interrupting-start-values-satisfy](interrupting-start-values-satisfy.scenario.json) | start-interrupting-conditional | `go` true from the start: whether `Watch` interrupts before `Start` begins, so `runs` stays empty, and whether `Wait` ever waits. |
| [interrupting-start-listener-satisfies](interrupting-start-listener-satisfies.scenario.json) | start-interrupting-conditional | The process start listener makes `go` true: the same questions. |
| [interrupting-start-nothing-satisfies](interrupting-start-nothing-satisfies.scenario.json) | start-interrupting-conditional | Neither makes `go` true: the comparison, with `runs` `s`. |
| [trigger-values-listeners](trigger-values-listeners.scenario.json) | trigger-values-listeners | `refCatch` and `refPing` start as `none`. `Catch` is delivered with `refCatch` `R1`, then `Ping` with `refPing` `P1`, then `Handler` completes: what `seenCatch`, `seenPingStart`, `seenPingEnd` and `hostSaw` hold. |
| [trigger-values-host-local](trigger-values-host-local.scenario.json) | trigger-values-host-local | `Ping` is delivered with `refPing` `P1` while `Host`'s local `refPing` holds `local`: what `hostSaw`, `seenPingStart` and the root's `refPing` hold. |
| [trigger-values-arm](trigger-values-arm.scenario.json) | trigger-values-arm | `Arm` is delivered with `refArm` `A1`: what `seenGate`, `seenArmStart` and `seenArmEnd` hold. |
| [root-terminate-ends](root-terminate-ends.scenario.json) | root-terminate-ends | `Trigger` completes into the Terminate End: the order and marks in `order`. |
| [root-error-uncaught](root-error-uncaught.scenario.json) | root-error-uncaught | `Trigger` completes into the uncaught Error End, then `Other` completes: whether the process end listener runs once, at the last end, and with which mark. |
| [cancel-called-order](cancel-called-order.scenario.json) | cancel-called-order | `Dispatch` fails three times into an incident and its process is cancelled while the called instance holds `Hold`: the order and marks in each instance's `order`. |
| [cancel-called-by-boundary](cancel-called-by-boundary.scenario.json) | cancel-called-order | `Stop` interrupts the Call while the called instance holds `Hold`: the order and marks in each instance's `order`. |
| [called-start-listener-raises](called-start-listener-raises.scenario.json) | called-start-listener-raises | The instance starts: whether `Handled` waits, `Hold` waits, or the start fails. |
| [called-end-listener-raises](called-end-listener-raises.scenario.json) | called-end-listener-raises | `Hold` completes in the called instance: whether `Handled` waits, `After` waits, or the completion fails and `Hold` still waits. |

The schedules carry no expected waits or variables; the retained CIB evidence is the answer. No schedule here carries a kernel answer: the kernel and the source reader refuse listeners.
