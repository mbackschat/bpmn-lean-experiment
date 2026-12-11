# Ignored standard properties

Answer-free schedules for the standard properties pinned CIB never reads ([PC-BASIC-04](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list), [PC-HUM-01](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list)): a limited Data Store, inert under every profile ([CIB-AGR-0041](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-agr-0041--a-data-stores-isunlimited-is-inert)), and a User Task's `implementation`, inert under the cibseven profiles and refused under the standards profile ([CIB-LIM-0097](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-lim-0097--cib-ignores-a-tasks-bpmn-implementation-and-operationref)). `packages/differential/test/ignored-standard-properties-profiles.test.ts` pins the admission answers under every catalog profile.

Each model holds one User Task, *Review request*, between a None Start and a None End.

| Schedule | Model | Case it separates |
|---|---|---|
| [limited-data-store](limited-data-store.scenario.json) | [limited-data-store.bpmn](limited-data-store.bpmn) | A root Data Store with `isUnlimited="false"` and no `capacity` beside the process: the start opens *Review* and its completion ends the instance, as without it. |
| [user-task-web-service](user-task-web-service.scenario.json) | [user-task-web-service.bpmn](user-task-web-service.bpmn) | *Review* with `implementation="##WebService"`: the start opens *Review* as an ordinary task and its completion ends the instance. |
