# Call business key

Answer-free schedules for [PC-SCOPE-04](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list): a Call Activity's `camunda:in businessKey`, which the cibseven profiles evaluate into the called instance's business key ([CIB-EXT-0059](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-ext-0059--a-call-activitys-camundain-businesskey-is-evaluated-into-the-called-instances-business-key)). `packages/kernel/test/call-business-key.test.ts` pins the kernel's answer to each case.

The model [order-fulfilment.bpmn](order-fulfilment.bpmn) calls *Fulfil an order* with `businessKey="${orderId}"`; the called process waits at the Receive Task *Await payment*, which a delivery with a business-key criterion addresses. The called instance is `call:7:Order_1:6:Fulfil:1`.

| Schedule | Case it separates |
|---|---|
| [variable-key](variable-key.scenario.json) | `orderId` is `ORD-7`: a delivery naming `ORD-9` is rejected, one naming `ORD-7` fires and both instances complete. |
| [null-key](null-key.scenario.json) | `orderId` is `null`: the called instance has no business key, so a delivery naming `ORD-7` is rejected. |
| [integer-key](integer-key.scenario.json) | `orderId` is the Integer 7, which is no String: the start rolls back (`call-business-key-type`). |

Note for the target runners: `integer-key` fails inside the start command; the runner must record it as the command outcome rather than as a harness failure.
