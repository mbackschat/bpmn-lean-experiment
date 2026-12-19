# End listeners with output mappings and under cancellation

Answer-free witnesses for [PC-DATA-06](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list) and [PC-SCOPE-07](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list), owned by R-18 of the [conformance risk register](../../../docs/kernel/CONFORMANCE-RISK-REGISTER.md#verdicts): whether the output mapping of an element reads what its own end listener wrote, and in which order the end listeners of the elements an interrupting Message boundary cancels run. Each end listener of the cancellation models is a `camunda:executionListener` whose `expression` appends its element's name to the process variable `trace`. The cancellation models hold one chain and no siblings, because CIB reads an execution's children with no `ORDER BY` (`Execution.xml:175-178`) and cancels `getExecutions().get(0)` first (`PvmAtomicOperationDeleteCascade.findNextLeaf`), so the order among siblings is the test database's and not CIB's. All models are project-authored MIT source for the `cibseven-2.2.0` profile with no source overlay; every schedule is answer-free.

## Models

| Model | What it holds |
|---|---|
| [end-listener-output-read](end-listener-output-read.bpmn) | The Human Task `Work` with an end execution listener that sets `note` to `late` and an output parameter `shown` (`${note}`), between a None Start and a None End. |
| [cancel-nested](cancel-nested.bpmn) | The Sub-Process `Outer` with the interrupting Message boundary `Cancel` (`cancel-order`) to the Human Task `Handler_Cancelled`, and the Human Task `After` on its normal flow. `Outer` holds one chain: the Sub-Process `Inner`, which holds the Human Task `Task_B`. `Outer`, `Inner` and `Task_B` each carry an end listener appending their own name. |
| [cancel-call](cancel-call.bpmn) | The same `Outer` and boundary, holding one chain: the Call Activity `Call_Child`, with an end listener appending its name. The called process `Process_CancelCallChild` holds the Human Task `Task_Deep` and has an end listener on itself; both reach the caller's `trace` through `execution.processInstance.superExecution`, since a called instance has its own variables. |

## Schedules

| Schedule | Model | Question |
|---|---|---|
| [end-listener-output-read](end-listener-output-read.scenario.json) | end-listener-output-read | The instance starts with `note` `early` and `Work` is completed: whether `shown` carries the value the listener wrote. |
| [cancel-nested-order](cancel-nested-order.scenario.json) | cancel-nested | The instance starts with `trace` empty, `Message_Cancel` is delivered to `Cancel` and `Handler_Cancelled` is completed: the order in which the end listeners of the cancelled elements ran. |
| [cancel-call-order](cancel-call-order.scenario.json) | cancel-call | The same schedule over the Call Activity: the order of the called instance's listeners relative to the Call Activity's. |

The schedules carry no expected variables; the retained CIB evidence is the answer. No schedule here carries a kernel answer: the kernel and the source reader refuse listeners.
