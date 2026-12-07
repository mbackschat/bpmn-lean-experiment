# Process initiator

Answer-free schedules for [PC-BASIC-01](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list): a process-level start's `camunda:initiator`, whose variable the cibseven profiles set to the starting user ([CIB-EXT-0062](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-ext-0062--a-processs-camundainitiator-variable-holds-the-starting-user)), and an issuer naming CIB's reserved identifier `*` ([CIB-OP-0020](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-op-0020--an-issuer-naming-the-reserved-identifier--is-refused-before-any-command)). `packages/kernel/test/start-initiator.test.ts` pins the kernel's answer to the installing cases.

The model [process.bpmn](process.bpmn) has a None start `Start_Plain` with `camunda:initiator="starter"` and a Message start `Start_Request` without the attribute, both leading to the User Task *Review*.

| Schedule | Case it separates |
|---|---|
| [authenticated](authenticated.scenario.json) | The start's issuer is `alice`: `starter` holds `alice`. |
| [unauthenticated](unauthenticated.scenario.json) | The start has no issuer: `starter` is `null`. |
| [start-variable-wins](start-variable-wins.scenario.json) | The issuer is `alice` and the start sets `starter` to `bob`: the start variable replaces the initiator. |
| [message-start](message-start.scenario.json) | The Message start, which names no initiator, with the issuer `carol`: `starter` holds `carol`, since CIB keeps the name on the process definition. |
| [reserved-user](reserved-user.scenario.json) | The issuer's user is `*`: CIB refuses the authentication before the command (`rolledBack`, no instance), the kernel rejects the start (`issuer-reserved-id`). |
| [reserved-group](reserved-group.scenario.json) | One of the issuer's groups is `*`: as `reserved-user`. |

Note for the target runners: in `reserved-user` and `reserved-group` the CIB runner's authentication call fails before the command; it must record that as the input's outcome rather than as a harness failure.
