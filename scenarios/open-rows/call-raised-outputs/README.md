# Call outputs when a raised Error reaches the called root

This directory serves [PC-SCOPE-06](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list): the contract "Call outputs when a raised event reaches the called root" of [the scopes semantics](../../../docs/kernel/semantics/SCOPES-SEMANTICS-SPEC.md) (CIB-EXT-0034), items 3 and 4. The [busy-root model](busy-called-root.bpmn), the [shared-name model](catch-shares-out-target.bpmn) and the [nested busy-root models](#nested-busy-root-models) are project-authored MIT source for the `cibseven-2.2.0` profile; every schedule is answer-free and CIB Seven `2.2.0` supplies the retained answer. The other PC-SCOPE-06 cases are in [call-exceptional-return](../call-exceptional-return/README.md).

## Busy-root model

The root `Process_Assembly` calls `Process_Build` from `CallActivity_Build`, which maps `progress` out as `progress`, then runs the Human Task `UserTask_AfterBuild`. `Process_Build` forks into the Human Tasks `UserTask_Frame`, which ends normally, and `UserTask_Wiring`, which ends in an Error End `PART_FAILED`. The called Process declares an interrupting Error Event Sub-Process for `PART_FAILED` whose body is the Human Task `UserTask_Recover`. The Error End runs directly at the called root, and that root's Event Sub-Process catches it.

| Schedule | Case it exercises |
|---|---|
| [error-caught-at-busy-root](error-caught-at-busy-root.scenario.json) | `UserTask_Wiring` writes `progress` and fails while `UserTask_Frame` is still open, so the called root holds another path when its own Event Sub-Process catches (item 4); `UserTask_Recover` writes `progress` again and the Call returns normally. |
| [error-caught-after-sibling-ended](error-caught-after-sibling-ended.scenario.json) | `UserTask_Frame` completes first, so the failing path is the only one at the called root when the same Error is caught; the rest of the schedule is the same. |

## Shared-name model

The root `Process_Dispatch` calls `Process_Ship` from `CallActivity_Ship`, which maps `note` out as `reason` and carries an interrupting `SHIP_FAILED` Error boundary whose `camunda:errorCodeVariable` is also `reason`; the boundary leads to the Human Task `UserTask_Inspect`, the normal return to `UserTask_Delivered`. `Process_Ship` runs the Human Task `UserTask_Pack` and an Exclusive Gateway on `outcome`: `failed` ends in an Error End `SHIP_FAILED`, anything else ends normally.

| Schedule | Case it exercises |
|---|---|
| [ship-failed-catch-after-pass](ship-failed-catch-after-pass.scenario.json) | `UserTask_Pack` writes `note` and `outcome` `failed`, so the Call's output and the boundary's code variable both write `reason` in one crossing (item 3). |
| [ship-returned-normally](ship-returned-normally.scenario.json) | `UserTask_Pack` writes `note` and a shipped `outcome`, so `reason` comes from the normal return alone. |

## Nested busy-root models

These models serve [#76](https://github.com/mbackschat/bpmn-lean-experiment/issues/76). The root `Process_Assembly` calls `Process_Build` from `CallActivity_Build`, which maps `camunda:in` `seed` as `progress` and `camunda:out` `progress` as `progress`, then runs the Human Task `UserTask_AfterBuild`. `Process_Build` forks into the Human Task `UserTask_Frame`, which ends normally, and the Call `CallActivity_Wire` of `Process_Wire`, which has no boundary, no `camunda:inputOutput` and no `camunda:out`. `Process_Build` declares an interrupting Error Event Sub-Process for `PART_FAILED` whose body is the Human Task `UserTask_Recover`. `Process_Wire` runs the Human Task `UserTask_Wiring` and ends in an Error End `PART_FAILED` that nothing in it catches, so the Error reaches `Process_Build` through the nested Call, where the Event Sub-Process catches it. The [escalation twin](nested-busy-called-root-escalation.bpmn) replaces the Error pair by an Escalation End `PART_SLIPPED` and an interrupting Escalation Event Sub-Process; every other element and identifier is the same.

The question is whether `progress` `a` reaches `Process_Assembly` when the raise reaches the busy called root `Process_Build` through a nested Call. CIB treats a Call Activity that is no Multi-Instance as a scope (`BpmnParse.java:3998-4005`), so its walk passes a scope level that the other models in this directory do not have. The second schedule is the control: the raise reaches `Process_Build` with no other path standing there.

| Schedule | Model | Case it separates |
|---|---|---|
| [nested-raise-caught-at-busy-root](nested-raise-caught-at-busy-root.scenario.json) | nested-busy-called-root | The Process starts with `seed` `a`; `UserTask_Wiring` completes while `UserTask_Frame` is open, so the Error reaches the busy root `Process_Build`; `UserTask_Recover` and `UserTask_AfterBuild` complete. |
| [nested-raise-after-sibling-ended](nested-raise-after-sibling-ended.scenario.json) | nested-busy-called-root | The control: `UserTask_Frame` completes first, so the failing path is the only one at `Process_Build` when the same Error is caught; the rest of the schedule is the same. |
| [nested-escalation-caught-at-busy-root](nested-escalation-caught-at-busy-root.scenario.json) | nested-busy-called-root-escalation | The first schedule with an Escalation in place of the Error, which CIB walks by the same propagator. |

## Busy-root thrower models

These models separate which thrower at a busy called root lets the Call's outputs pass when the root's own Event Sub-Process catches (item 4). Each keeps the root `Process_Assembly` of the nested models, whose `CallActivity_Build` maps `camunda:in` `seed` as `progress` and `camunda:out` `progress` as `progress` and is followed by `UserTask_AfterBuild`. In the first three, `Process_Build` forks into the Human Task `UserTask_Frame` and the Service Task `ServiceTask_Wire`, a delegated effect, and declares an interrupting Error Event Sub-Process for `PART_FAILED` whose body is the Human Task `UserTask_Recover`.

| Model | Thrower |
|---|---|
| [busy-root-scope-thrower](busy-root-scope-thrower.bpmn) | The async `ServiceTask_Wire` with the `camunda:inputOutput` output parameter `wiring`. |
| [busy-root-compensation-thrower](busy-root-compensation-thrower.bpmn) | The async `ServiceTask_Wire` with no parameters and only a compensation boundary, whose handler is the Manual Task `ManualTask_Unwire`. |
| [busy-root-multi-instance-thrower](busy-root-multi-instance-thrower.bpmn) | `ServiceTask_Wire` as a parallel Multi-Instance Activity of cardinality 1, with no parameters. |
| [busy-root-parked-join](busy-root-parked-join.bpmn) | `Process_Build` forks into a Parallel join `Gateway_BuildJoin`, which the first branch reaches at once, and the Intermediate Escalation throw `IntermediateThrowEvent_Slipped` (`PART_SLIPPED`) on the second, which an interrupting Escalation Event Sub-Process with the body `UserTask_Recover` catches. |

| Schedule | Model | Case it separates |
|---|---|---|
| [scope-thrower-at-busy-root](scope-thrower-at-busy-root.scenario.json) | busy-root-scope-thrower | The Process starts with `seed` `a`; `ServiceTask_Wire` fails with `PART_FAILED` while `UserTask_Frame` is open; `UserTask_Recover` writes `progress` and `UserTask_AfterBuild` completes. |
| [compensation-thrower-at-busy-root](compensation-thrower-at-busy-root.scenario.json) | busy-root-compensation-thrower | The same schedule with a thrower whose only boundary is a compensation one. |
| [multi-instance-thrower-at-busy-root](multi-instance-thrower-at-busy-root.scenario.json) | busy-root-multi-instance-thrower | The same schedule with a Multi-Instance thrower. The result carries the Call's output at the caller (`progress` is `a`), which a thrower that is no scope would not pass at a busy root. It does not carry that the root was busy: the thrower's failure, the catch and the cancel of `UserTask_Frame` all end inside the start's closure, so no command boundary shows `UserTask_Frame` open. The kernel test [propagation-called-root.test.ts](../../../packages/kernel/test/propagation-called-root.test.ts) ("a raising Multi-Instance Service Task at a busy called root passes the Call's outputs") guards that premise, and the scope and compensation thrower schedules above show the busy root with `UserTask_Frame` open after the start. |
| [escalation-beside-parked-join-arrival](escalation-beside-parked-join-arrival.scenario.json) | busy-root-parked-join | The Process starts with `seed` `a`, so the Escalation is thrown while the first branch waits at the join; `UserTask_Recover` writes `progress` and `UserTask_AfterBuild` completes. |

## External-task and plain throwers

Both models keep the root `Process_Assembly` and the `Process_Build` of [busy-root-scope-thrower](busy-root-scope-thrower.bpmn), with no parameters on `ServiceTask_Wire`, and give `UserTask_Recover` the input parameter `seen` = `${progress}`, which shows what the catching Event Sub-Process reads.

| Model | Thrower |
|---|---|
| [busy-root-external-thrower](busy-root-external-thrower.bpmn) | `ServiceTask_Wire` as an external task of topic `wire`, not async. CIB makes an external task a scope (`BpmnParse.java:2556`). |
| [busy-root-plain-thrower](busy-root-plain-thrower.bpmn) | The async delegated `ServiceTask_Wire` with no boundary event, which is no scope. |

| Schedule | Model | Case it separates |
|---|---|---|
| [external-thrower-at-busy-root](external-thrower-at-busy-root.scenario.json) | busy-root-external-thrower | The Process starts with `seed` `a`; the worker reports the BPMN Error `PART_FAILED` while `UserTask_Frame` is open; `UserTask_Recover` writes `progress` and `UserTask_AfterBuild` completes. |
| [plain-thrower-at-busy-root](plain-thrower-at-busy-root.scenario.json) | busy-root-plain-thrower | The control: the same schedule, the Error thrown by the delegate of a thrower that is no scope. |
| [reporting-external-thrower-at-busy-root](reporting-external-thrower-at-busy-root.scenario.json) | busy-root-external-thrower | The worker's report hands over `progress` `reported`, which CIB sets before it searches for the catcher (`ExternalTaskEntity.java:424-437`): `seen` shows what the Sub-Process reads and the caller's `progress` what the Call passed. `UserTask_Recover` writes nothing. |

## Take-listener throwers

Both models keep the root `Process_Assembly` of the nested models and fork `Process_Build` into `UserTask_Frame` and `UserTask_Wiring`, whose flow to a None End has a take execution listener that appends `t` to `progress` and raises `PART_FAILED`. The interrupting Error Event Sub-Process of `Process_Build` leads to `UserTask_Recover`. The question is whether the root's `progress` receives the value when the take listener raises.

| Model | `UserTask_Wiring` |
|---|---|
| [busy-root-take-raise](busy-root-take-raise.bpmn) | A plain Human Task. |
| [busy-root-take-raise-after-input-task](busy-root-take-raise-after-input-task.bpmn) | A Human Task with the input parameter `seen` = `${progress}`. |

| Schedule | Model | Case it separates |
|---|---|---|
| [take-raise-at-busy-root](take-raise-at-busy-root.scenario.json) | busy-root-take-raise | The Process starts with `seed` `a`; `UserTask_Wiring` completes with `progress` `wired` while `UserTask_Frame` is open; `UserTask_Recover` writes `progress` and `UserTask_AfterBuild` completes. |
| [take-raise-after-sibling-ended](take-raise-after-sibling-ended.scenario.json) | busy-root-take-raise | The control: `UserTask_Frame` completes first; the rest is the same. |
| [input-task-take-raise-at-busy-root](input-task-take-raise-at-busy-root.scenario.json) | busy-root-take-raise-after-input-task | The first schedule with the input parameter on `UserTask_Wiring`. |
| [input-task-take-raise-after-sibling-ended](input-task-take-raise-after-sibling-ended.scenario.json) | busy-root-take-raise-after-input-task | The control for the one above. |

Called instances are addressed by the kernel's derived identifier; the nested one carries the identifier of its caller. The schedules carry no expected variables, route or Process state; the retained CIB evidence is the answer.
