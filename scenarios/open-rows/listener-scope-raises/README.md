# End listeners that raise or write beside a Sub-Process's own catchers

Answer-free witnesses for [PC-ERROR-01](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list), [PC-ERROR-02](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list), [PC-CONDITION-04](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list), [PC-CONDITION-05](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list) and [PC-COMPENSATION-03](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list), owned by R-18 of the [conformance risk register](../../../docs/kernel/CONFORMANCE-RISK-REGISTER.md#verdicts): who catches a BPMN Error the end listener of a Sub-Process raises and whether its end listeners run again, whether that listener's write can start the completing Sub-Process's own Conditional Event Sub-Process, what one listener does that writes and then raises, and whether a Human Task whose end listener raised can be compensated. The raising listeners are `camunda:script` listeners in JavaScript, as in [listener-raises](../listener-raises/README.md), which holds the same questions for a plain Human Task. Where an end listener counts its calls, it appends `x` to the process variable `runs`. All models are project-authored MIT source for the `cibseven-2.2.0` profile with no source overlay; every schedule is answer-free.

## Models

| Model | What it holds |
|---|---|
| [scope-end-raise-own-handler](scope-end-raise-own-handler.bpmn) | The Sub-Process `Region` holds the Human Task `Work` and an Event Sub-Process started by the Error `RAISED`, with the Human Task `Handler_Inside`. `Region` has a counting end listener and one that always raises `RAISED`, and the Error boundary `Caught_Region` to `Handler_Region`; its normal flow leads to `After`. |
| [scope-end-raise-own-boundary](scope-end-raise-own-boundary.bpmn) | The same without the Event Sub-Process. |
| [scope-end-raise-uncaught](scope-end-raise-uncaught.bpmn) | The same `Region` with no catcher, beside the Human Task `Side` on a second branch of a Parallel split, which keeps the instance running. |
| [scope-end-write-own-conditional](scope-end-write-own-conditional.bpmn) | `Region` holds `Work` and an Event Sub-Process with an interrupting Conditional start (`${flag == true}`) and the Human Task `Handler_Inside`; the end listener of `Region` sets `flag` to true. |
| [scope-end-write-own-and-outer-conditional](scope-end-write-own-and-outer-conditional.bpmn) | The same `Region` inside the Sub-Process `Outer`, which has an interrupting Conditional boundary on the same condition to `Handler_Outside`. |
| [end-write-then-raise](end-write-then-raise.bpmn) | `Region` with the interrupting Conditional boundary `Ready` (`${flag == true}`) to `Handler_Ready` holds `Work` with the Error boundary `Caught_Work` to `Handler_Work`. One end listener of `Work` sets `flag` to true and then raises `RAISED`; another counts. |
| [end-raise-compensation](end-raise-compensation.bpmn) | The Human Task `Work` with the compensation handler `Undo_Work` and the Error boundary `Caught_Work`; its end listener raises `RAISED` when the start variable `raise` is true. Both its flow and the boundary's lead to an intermediate Compensation throw and then to `After`. |
| [scope-end-raise-counted-handler](scope-end-raise-counted-handler.bpmn) | The Sub-Process `Region` with the Human Task `Work` and an Event Sub-Process started by the Error `RAISED` with the Human Task `Handler_Inside`; no boundary. One end listener of `Region` appends `x` to `runs`, a second raises `RAISED` while `runs` differs from the start variable `stop`; after `Region` the Human Task `After`. |
| [scope-end-raise-counted-pass-through](scope-end-raise-counted-pass-through.bpmn) | The same with an Event Sub-Process that ends at once, from its Error start to a None End, so no wait stands between two completions of `Region`. |

## Schedules

| Schedule | Model | Question |
|---|---|---|
| [scope-end-raise-own-handler](scope-end-raise-own-handler.scenario.json) | scope-end-raise-own-handler | `Work` and `Handler_Inside`, twice, are completed, then `Handler_Region` and `After`: whether the end listeners run again when `Region` completes after its handler, and who catches then. |
| [scope-end-raise-own-boundary](scope-end-raise-own-boundary.scenario.json) | scope-end-raise-own-boundary | `Work`, `Handler_Region` and `After` are completed: whether the boundary catches and how often the listeners ran. |
| [scope-end-raise-uncaught](scope-end-raise-uncaught.scenario.json) | scope-end-raise-uncaught | `Work`, `After` and `Side` are completed: whether the Error ends only the path and how often the listeners ran. |
| [scope-end-write-own-conditional](scope-end-write-own-conditional.scenario.json) | scope-end-write-own-conditional | `Work`, `Handler_Inside` and `After` are completed: whether the completing Sub-Process's own start fires. |
| [scope-end-write-own-and-outer-conditional](scope-end-write-own-and-outer-conditional.scenario.json) | scope-end-write-own-and-outer-conditional | `Work`, `Handler_Inside`, `Handler_Outside` and `After` are completed: which of the two Conditionals the write fires. |
| [end-write-then-raise](end-write-then-raise.scenario.json) | end-write-then-raise | `Work`, `Handler_Work`, `Handler_Ready` and `After` are completed: which of the two handlers the command reaches. |
| [end-raise-then-compensation](end-raise-then-compensation.scenario.json) | end-raise-compensation | `raise` is true; `Work`, `Undo_Work` and `After` are completed: whether a Human Task its own Error boundary left is compensated. |
| [end-no-raise-then-compensation](end-no-raise-then-compensation.scenario.json) | end-raise-compensation | The same stimuli with `raise` false, the comparison for the one above. |
| [scope-end-stop-at-two-waiting-handler](scope-end-stop-at-two-waiting-handler.scenario.json) | scope-end-raise-counted-handler | `stop` is `xx`; `Work`, `Handler_Inside` twice and `After` are completed: how often the listeners run when `Region` completes again after its handler, and whether the instance completes. |
| [scope-end-stop-at-three-pass-through](scope-end-stop-at-three-pass-through.scenario.json) | scope-end-raise-counted-pass-through | `stop` is `xxx`; `Work` and `After` are completed: how often the listeners run within the one command, and whether the instance comes to rest at `After`. |
| [scope-end-stop-at-one-pass-through](scope-end-stop-at-one-pass-through.scenario.json) | scope-end-raise-counted-pass-through | `stop` is `x`, so the listener never raises: the comparison for the one above. |

The schedules carry no expected waits or variables; the retained CIB evidence is the answer. The activations are a guess, and a completion addressed to a Human Task that is not open is a rejected command, which is itself an answer. No schedule here carries a kernel answer: the kernel refuses listeners.
