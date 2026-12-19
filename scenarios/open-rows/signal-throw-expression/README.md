# Signal throws with expression-derived names

This directory serves [PC-SIGNAL-01](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list): an Intermediate Signal throw whose `<signal name>` is the expression `${alertName}`, a receiver with a literal name, and the evaluation of the name when it is unbound or changed. The [restock model](restock-alerts.bpmn) is project-authored MIT source for the `cibseven-2.2.0` profile; every schedule is answer-free and CIB Seven `2.2.0` supplies the retained answer.

After a Parallel fork, `Count` leads into the Intermediate throw of `${alertName}`, while the other branch waits in an Intermediate Signal catch for the literal name `low-stock` and then runs `Reorder`.

The [restock input model](restock-alerts-input.bpmn) is the same process with the input parameter `alertName` set to `low-stock` on the throw itself, so the name `${alertName}` is read where the throw has declared it. The kernel refuses an Event's input parameter (`event.inputOutput`, [CIB-LIM-0177](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-lim-0177--camundainputoutput-parameters-on-an-intermediate-or-end-event-are-refused)) until R-16 of the [conformance risk register](../../../docs/kernel/CONFORMANCE-RISK-REGISTER.md) gives an Event its local scope, so its schedule carries no kernel answer.

| Scenario | Case it exercises |
|---|---|
| [derived-name-matches](derived-name-matches.scenario.json) | `alertName` is `low-stock` throughout. |
| [derived-name-differs](derived-name-differs.scenario.json) | `alertName` is `overstock` throughout. |
| [name-changes-before-throw](name-changes-before-throw.scenario.json) | `alertName` is `low-stock` at the start and is set to `overstock` while `Count` is open. |
| [unbound-name](unbound-name.scenario.json) | The start gives no `alertName`. |
| [throw-own-input-name](throw-own-input-name.scenario.json) | The start gives no `alertName`, the throw's own input does; `Count` and then `Reorder` are completed. Asks whether a Signal throw reads its name from its own input parameter. |

The schedules carry no expected route, error or Process state; the retained CIB evidence is the answer.
