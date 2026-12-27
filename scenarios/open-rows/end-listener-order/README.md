# End listeners with output mappings and under cancellation

Answer-free witnesses for [PC-DATA-06](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list) and [PC-SCOPE-07](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list), owned by R-18 of the [conformance risk register](../../../docs/kernel/CONFORMANCE-RISK-REGISTER.md#verdicts): whether the output mapping of an element reads what its own end listener wrote, and in which order the end listeners of the elements an interrupting Message boundary cancels run. Each end listener of the cancellation models is a `camunda:executionListener` whose `expression` appends its element's name to the process variable `trace`. The `cancel-nested` and `cancel-call` models hold one chain and no siblings, because CIB reads an execution's children with no `ORDER BY` (`Execution.xml:175-178`) and cancels `getExecutions().get(0)` first (`PvmAtomicOperationDeleteCascade.findNextLeaf`), so the order among siblings cancelled together is the test database's and not CIB's. The two `*-end-sibling` models hold one sibling beside the path that reaches the ending Event, and CIB removes that path before it cancels the scope's other children (`PvmAtomicOperationInterruptScope`), so no two siblings are cancelled together. All models are project-authored MIT source for the `cibseven-2.2.0` profile with no source overlay; every schedule is answer-free.

## Models

| Model | What it holds |
|---|---|
| [end-listener-output-read](end-listener-output-read.bpmn) | The Human Task `Work` with an end execution listener that sets `note` to `late` and an output parameter `shown` (`${note}`), between a None Start and a None End. |
| [cancel-nested](cancel-nested.bpmn) | The Sub-Process `Outer` with the interrupting Message boundary `Cancel` (`cancel-order`) to the Human Task `Handler_Cancelled`, and the Human Task `After` on its normal flow. `Outer` holds one chain: the Sub-Process `Inner`, which holds the Human Task `Task_B`. `Outer`, `Inner` and `Task_B` each carry an end listener appending their own name. |
| [cancel-call](cancel-call.bpmn) | The same `Outer` and boundary, holding one chain: the Call Activity `Call_Child`, with an end listener appending its name. The called process `Process_CancelCallChild` holds the Human Task `Task_Deep` and has an end listener on itself; both reach the caller's `trace` through `execution.processInstance.superExecution`, since a called instance has its own variables. |
| [end-listener-interrupted-output](end-listener-interrupted-output.bpmn) | The delegated Service Task `Work` with an end execution listener appending `L` to `runs`, an output parameter `runs` (`${runs.concat('O')}`) and the Error boundary `Caught` on `RAISED` to the Human Task `Handler_Caught`; the normal flow leads to the Human Task `After`. |
| [cancel-end-sibling](cancel-end-sibling.bpmn) | The Transaction `Booking` forks to the Human Tasks `Other` and `Trigger`; `Trigger` leads to the Cancel End Event `Finish`. The Cancel boundary `Cancelled` leads to `Handler_Cancelled` and the normal flow to `After`. End listeners on `Other`, `Finish`, `Booking` and the Process append `o`, `f`, `x` and `p` to `order`, each followed by `c` when its execution is cancelled and `n` otherwise; the start listener of `Cancelled` appends `b`. |
| [terminate-end-sibling](terminate-end-sibling.bpmn) | The same model with `Finish` a Terminate End Event. |

## Schedules

| Schedule | Model | Question |
|---|---|---|
| [end-listener-output-read](end-listener-output-read.scenario.json) | end-listener-output-read | The instance starts with `note` `early` and `Work` is completed: whether `shown` carries the value the listener wrote. |
| [cancel-nested-order](cancel-nested-order.scenario.json) | cancel-nested | The instance starts with `trace` empty, `Message_Cancel` is delivered to `Cancel` and `Handler_Cancelled` is completed: the order in which the end listeners of the cancelled elements ran. |
| [cancel-call-order](cancel-call-order.scenario.json) | cancel-call | The same schedule over the Call Activity: the order of the called instance's listeners relative to the Call Activity's. |
| [interrupted-output-raise](interrupted-output-raise.scenario.json) | end-listener-interrupted-output | The instance starts with `runs` empty; `Work` reports the BPMN Error `RAISED` and `Handler_Caught` is completed: whether the end listener and the output mapping ran, and in which order. |
| [interrupted-output-success](interrupted-output-success.scenario.json) | end-listener-interrupted-output | `Work` succeeds and `After` is completed: the order on a normal completion, the comparison for the one above. |
| [cancel-end-sibling-order](cancel-end-sibling-order.scenario.json) | cancel-end-sibling | `order` is empty; `Trigger` completes into the Cancel End while `Other` is open, then `Handler_Cancelled` completes: the order and marks in `order`. |
| [cancel-end-after-sibling-order](cancel-end-after-sibling-order.scenario.json) | cancel-end-sibling | `Other` completes first, then `Trigger` and `Handler_Cancelled`: the comparison with no open sibling. |
| [terminate-end-sibling-order](terminate-end-sibling-order.scenario.json) | terminate-end-sibling | `Trigger` completes into the Terminate End while `Other` is open, then `After` completes: the same order under a Terminate End in the Transaction. |

The schedules carry no expected variables; the retained CIB evidence is the answer. No schedule here carries a kernel answer: the kernel and the source reader refuse listeners.
