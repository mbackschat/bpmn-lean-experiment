# Inert extensions

Answer-free schedules for [PC-BASIC-05](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list): the Camunda extensions the profiles hold inert ([CIB-AGR-0034](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-agr-0034--historytimetolive-is-inert) to [CIB-AGR-0038](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-agr-0038--cibs-java-and-external-task-implementation-attributes-are-inert-on-the-element-types-cib-never-reads-them-on)), and the `historyTimeToLive` values CIB refuses deploying ([CIB-LIM-0081](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-lim-0081--cib-refuses-deploying-a-process-whose-historytimetolive-its-parse-rejects)). `packages/differential/test/inert-extensions-profiles.test.ts` pins the admission answers under every catalog profile, including each item on an element type or in a form the table does not list.

Each model holds one User Task, *Review request*, between a None Start and a None End, preceded where the Case column says so by the element carrying the item.

| Schedule | Model | Case it separates |
|---|---|---|
| [every-item](every-item.scenario.json) | [every-item.bpmn](every-item.bpmn) | `executionPlatform` and its version on the Definitions, `historyTimeToLive="P180D"` and `isStartableInTasklist="false"` on the Process, and `camunda:properties` on the Process, the start, the User Task and the first Sequence Flow: the start opens *Review* and its completion ends the instance, as without them. |
| [ttl-on-sub-process](ttl-on-sub-process.scenario.json) | [ttl-on-sub-process.bpmn](ttl-on-sub-process.bpmn) | `historyTimeToLive="P-1D"`, a value CIB refuses deploying on a Process, on the Sub-Process holding *Review*: the deployment succeeds, the start opens *Review* and its completion ends the instance. |
| [ttl-on-definitions](ttl-on-definitions.scenario.json) | [ttl-on-definitions.bpmn](ttl-on-definitions.bpmn) | The same value on the Definitions: the deployment succeeds and the instance runs as without it. |
| [expression-on-user-task](expression-on-user-task.scenario.json) | [expression-on-user-task.bpmn](expression-on-user-task.bpmn) | `camunda:expression` that would set `implementationRan` on *Review* itself: no variable appears before or after its completion. |
| [expression-on-call-activity](expression-on-call-activity.scenario.json) | [expression-on-call-activity.bpmn](expression-on-call-activity.bpmn) | The same `camunda:expression` on a Call Activity of a callee without wait states, before *Review*: the call completes, the start opens *Review*, and no variable appears. |
| [class-on-none-throw](class-on-none-throw.scenario.json) | [class-on-none-throw.bpmn](class-on-none-throw.bpmn) | `camunda:class` naming no class on a None intermediate throw before *Review*, where CIB reads a Message throw's implementation from its Event Definition only: the throw passes and the start opens *Review*. |
| [ttl-empty](ttl-empty.scenario.json) | [ttl-empty.bpmn](ttl-empty.bpmn) | An empty value: the deployment is refused (`deployment.historyTimeToLive`). |
| [ttl-negative-days](ttl-negative-days.scenario.json) | [ttl-negative-days.bpmn](ttl-negative-days.bpmn) | `P-1D`, which is no `P<n>D` and no Java `int`: the deployment is refused. |
| [ttl-overflow](ttl-overflow.scenario.json) | [ttl-overflow.bpmn](ttl-overflow.bpmn) | `2147483648`, one past the largest Java `int`: the deployment is refused. |
| [ttl-plus-sign](ttl-plus-sign.scenario.json) | [ttl-plus-sign.bpmn](ttl-plus-sign.bpmn) | `+5`, a signed `int`: the start opens *Review*. |
| [ttl-minus-zero](ttl-minus-zero.scenario.json) | [ttl-minus-zero.bpmn](ttl-minus-zero.bpmn) | `-0`, a signed `int` that is not negative: the start opens *Review*. |
| [ttl-arabic-indic-digit](ttl-arabic-indic-digit.scenario.json) | [ttl-arabic-indic-digit.bpmn](ttl-arabic-indic-digit.bpmn) | The Arabic-Indic digit `٣`, which CIB's `Integer.parseInt` reads as 3: the kernel refuses the deployment as a declared restriction. |
| [ttl-trailing-line-feed](ttl-trailing-line-feed.scenario.json) | [ttl-trailing-line-feed.bpmn](ttl-trailing-line-feed.bpmn) | `P5D` followed by the character reference `&#10;`, before which Java's `$` matches: the kernel refuses the deployment as a declared restriction. |

The last two schedules separate the kernel from CIB on purpose; CIB-LIM-0081's Boundary owns their difference. The CIB probes of 2026-12-07 that answered these values used one-off models that were not kept; these models re-pose them.
