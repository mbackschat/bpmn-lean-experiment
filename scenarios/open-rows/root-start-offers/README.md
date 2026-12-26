# Root start offers

Answer-free witnesses for [PC-CONDITION-05](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list): how often a root-level non-interrupting Conditional Event Sub-Process start fires as an instance starts, under the `cibseven-2.2.0` profile's `conditionalRetrigger = eachWrite` ([CIB-EXT-0035](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-ext-0035--cib-fires-a-conditional-event-on-each-matching-variable-write-filtered-by-its-variable-name-and-events)). CIB evaluates the root's Conditional starts once with no variable event as the instance starts, then offers each variable event of the start (the initiator, the start variables, a Message start's payload, a Signal start's variables) once its start Event begins ([CIB-INT-0100](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-int-0100--a-starting-instances-delayed-variable-events-are-offered-at-its-start-events-begin)). A called instance's inputs are not offered, so a called start whose root Conditional start they would fire again is `unsupported` ([CIB-LIM-0200](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-lim-0200--a-called-start-whose-root-conditional-start-cib-fires-again-for-an-input-is-unsupported-under-eachwrite)). Each schedule starts one instance; the question is how many handler activations (`Chase`, `ReviewA`, `ReviewB`) stand after the start. The schedules carry no expected state; the retained CIB evidence is the answer. The models are project-authored MIT source with no source overlay.

## Models

| Model | What it holds |
|---|---|
| [filter-name](filter-name.bpmn) | The None Start `Start_Received`, the Human Task `Register` and a None End, and the Event Sub-Process `Escalate` whose non-interrupting Conditional start `Start_Overdue` (`${overdue == true}`, variable name `other`) leads to the Human Task `Chase`. |
| [filter-events](filter-events.bpmn) | The same with the variable events `update` in place of the variable name. |
| [no-filter](no-filter.bpmn) | The same with neither filter. |
| [constant](constant.bpmn) | The same with the condition `${1 == 1}`, which reads no variable, and neither filter. |
| [signal-start](signal-start.bpmn) | The shape of filter-name with the Signal start `Start_OrderSignalled` (`order-signalled`) in place of the None Start and the variable name `overdue`. |
| [initiator](initiator.bpmn) | The shape of constant with `camunda:initiator="starter"` on `Start_Received` and the variable name `starter`. |
| [order](order.bpmn) | The None Start, `Register` and a None End, and two Event Sub-Processes with the condition `${1 == 1}`: `WatchB`, declared first, whose non-interrupting start `Start_B` filters on the variable `b` and leads to `ReviewB`, and `WatchA`, whose `Start_A` filters on `a` and leads to `ReviewA`. |
| [called-start-inputs](called-start-inputs.bpmn) | A None Start, the Call Activity `Check` calling `Process_CalledStartInputsCallee` with the input `overdue`, then `Register` and a None End; the called process runs the Human Task `Assess` and declares the Event Sub-Process `Escalate` of filter-name with the variable name `overdue`. |
| [called-start-filter-name](called-start-filter-name.bpmn) | The shape of called-start-inputs with the variable name `other` on the called process's `Start_Overdue`. |
| [called-start-interrupting](called-start-interrupting.bpmn) | The shape of called-start-inputs with the called process's `Start_Overdue` interrupting. |

## Schedules

| Schedule | Model | Question |
|---|---|---|
| [filter-name](filter-name.scenario.json) | filter-name | The start gives `overdue` as true, which the filter's name excludes: does only the start's evaluation fire, one `Chase`. |
| [filter-events](filter-events.scenario.json) | filter-events | The same start, whose `create` the filter's events exclude: one `Chase`. |
| [no-filter-two](no-filter-two.scenario.json) | no-filter | The start gives `overdue` and `region`: does each write fire beside the start's evaluation, three `Chase`. |
| [constant-none](constant-none.scenario.json) | constant | The start gives no variable: one `Chase`. |
| [constant-two](constant-two.scenario.json) | constant | The start gives `overdue` and `region` to a condition that reads neither: three `Chase`. |
| [signal-start](signal-start.scenario.json) | signal-start | The start by `order-signalled` carries `overdue`: does the Signal's payload count as a start write, two `Chase`. |
| [initiator](initiator.scenario.json) | initiator | The start's issuer `carol` is stored as `starter`: does the initiator count as a start write, two `Chase`. |
| [order](order.scenario.json) | order | The start gives `a` and `b`: two `ReviewA` and two `ReviewB`, and in which order the handlers begin, the creates' order against the declaration order. |
| [called-start-inputs](called-start-inputs.scenario.json) | called-start-inputs | The start gives `overdue` as true and `Check` passes it in: how often `Chase` stands in the called instance. The kernel answers the start input `unsupported` (`call-start-conditional-writes`). |
| [called-start-false](called-start-false.scenario.json) | called-start-inputs | The start gives `overdue` as false and `Check` passes it in: the called start's first evaluation fires nothing, nor does the input's `create`, no `Chase`. The kernel admits it. |
| [called-start-filter-name](called-start-filter-name.scenario.json) | called-start-filter-name | The start gives `overdue` as true and `Check` passes it in, which the filter's name excludes: one `Chase` in the called instance. The kernel admits it. |
| [called-start-interrupting](called-start-interrupting.scenario.json) | called-start-interrupting | The same start, the called start interrupting: one `Chase` and no `Assess` in the called instance. The kernel admits it. |

The schedules carry no expected answer; the retained CIB evidence is the answer. The kernel agrees with every retained one but `called-start-inputs`, where CIB stands `Chase` twice in the called instance and the kernel refuses the start input ([CIB-LIM-0200](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-lim-0200--a-called-start-whose-root-conditional-start-cib-fires-again-for-an-input-is-unsupported-under-eachwrite)).
