# Which execution an Activity's conditions and locals live on

These project-authored MIT models ask where CIB Seven `2.2.0` reads a condition and keeps a local variable when an Activity is left or a Multi-Instance instance completes: on a Call Activity's own execution, after its output copies ([CIB-INT-0011](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-int-0011--an-activitys-outgoing-conditions-evaluate-before-its-output-writes)), and on the instance's execution of a Multi-Instance User Task, which CIB makes no scope of its own (`BpmnParse.java:4803-4814`). R-49 of the [conformance risk register](../../../docs/kernel/CONFORMANCE-RISK-REGISTER.md) holds the rule these answers settle. The rows are [PC-CF-07](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list), [PC-DATA-04](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list), [PC-SCOPE-04](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list), [PC-MI-04](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list) and [PC-MI-05](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list).

In the two Call models the Process `Process_Request` calls `Process_Check`, whose User Task `Assess` waits, and leaves the Call `Check` for `Accept` on a condition or for `Reject` by default. In the others a User Task `Review` runs once for each entry of `items`.

| Model | What its condition reads |
|---|---|
| [call-condition-caller-variable](call-condition-caller-variable.bpmn) | the caller's `eligible`, which no mapping names |
| [call-condition-copied-output](call-condition-copied-output.bpmn) | `approved`, which the Call's output copy writes from the called `verdict` |
| [parallel-own-input](parallel-own-input.bpmn) | the completion condition reads `halt`, an input parameter of the parallel instance |
| [sequential-own-input](sequential-own-input.bpmn) | the same, sequentially |
| [sequential-condition-item](sequential-condition-item.bpmn) | the outgoing condition reads `item`, the sequential loop's element variable, beside a default flow |
| [sequential-condition-item-without-default](sequential-condition-item-without-default.bpmn) | both outgoing conditions read `item`, and no flow is the default |
| [sequential-default-flow](sequential-default-flow.bpmn) | the outgoing condition reads the process's `eligible`, beside a default flow |

| Schedule | Case it exercises |
|---|---|
| [caller-variable](caller-variable.scenario.json) | the caller holds `eligible`, the called instance does not |
| [callee-holds-name](callee-holds-name.scenario.json) | both hold `eligible`, with opposite values |
| [copied-output](copied-output.scenario.json) | the called instance holds `verdict` and an `approved` of the opposite value |
| [parallel-input-condition](parallel-input-condition.scenario.json) | the process's `halt` and the instance's input differ when the first instance completes |
| [sequential-input-condition](sequential-input-condition.scenario.json) | the same, sequentially |
| [parallel-submission-names-input](parallel-submission-names-input.scenario.json) | the first completion submits `halt`, which names the instance's input |
| [sequential-item-condition](sequential-item-condition.scenario.json) | both instances complete, the last entry satisfying the condition |
| [sequential-item-without-default](sequential-item-without-default.scenario.json) | the same, without a default flow |
| [sequential-default-flow](sequential-default-flow.scenario.json) | both instances complete while `eligible` holds |

A second group of models asks where a local variable lands and whether the process holds it afterwards: a looping User Task's own input that shares its name with the loop's output item, a delegate's variable on a Service Task with and without a Timer boundary and on the paths of a Parallel fork, a Call's local output copy, a Compensation throw's input, and the local and triggered-scope variables a Message delivers at an Event-Based Gateway. Each model holds one such construct beside the User Tasks that keep the Process instance open.

| Model | What it holds |
|---|---|
| [parallel-own-input-output-item](parallel-own-input-output-item.bpmn) | The parallel loop of the User Task `Review` over `items`, with the input parameter `decision` read from `seed` and `decision` as the loop's output item. |
| [service-task-boundary-local](service-task-boundary-local.bpmn) | The Service Task `Lookup`, whose delegate is answered by `effectResult`, with the interrupting Timer boundary `Overdue` (`PT1H`), then the User Task `Conclude`. |
| [service-task-plain-local](service-task-plain-local.bpmn) | The same without the boundary. |
| [fork-delegate-local](fork-delegate-local.bpmn) | A Parallel fork into the Service Task `Register`, answered by `effectResult`, then the User Task `Approve`, and into the User Task `Inspect`; each path ends in an End Event of its own. |
| [fork-delegate-local-join](fork-delegate-local-join.bpmn) | The same, with both paths meeting at a Parallel join before the User Task `Conclude`. |
| [call-local-output](call-local-output.bpmn) | The Call `Check` of `Process_Check` (User Task `Assess`) copies the called `verdict` to `status` as a local output, has the output parameter `outcome` read from `status`, and leaves for `Accept` on `${status == 'approved'}` or for `Reject` by default. |
| [compensation-throw-input](compensation-throw-input.bpmn) | The User Task `Reserve` has a Compensation boundary whose handler is the User Task `Release`, with the input parameter `seen` read from `who`; the Intermediate throw `Undo` has the input parameter `who`; then the User Task `Conclude`. |
| [gateway-message-payload](gateway-message-payload.bpmn) | An Event-Based Gateway with the Message catches `Catch_Answer` (`answer`) and `Catch_Withdrawal` (`withdrawal`), each followed by a User Task. |

| Schedule | Model | Case it exercises |
|---|---|---|
| [parallel-submission-names-output-item](parallel-submission-names-output-item.scenario.json) | parallel-own-input-output-item | `seed` is set and the process holds no `decision`; the first completion submits `decision`. |
| [boundary-host-delegate-local](boundary-host-delegate-local.scenario.json) | service-task-boundary-local | `Lookup`'s delegate returns `reference`. |
| [plain-host-delegate-local](plain-host-delegate-local.scenario.json) | service-task-plain-local | `Lookup`'s delegate returns `reference`. |
| [fork-sibling-ends-first](fork-sibling-ends-first.scenario.json) | fork-delegate-local | The process holds `reference`; `Register`'s delegate returns another value of it, then `Inspect` completes. |
| [fork-join-after-local](fork-join-after-local.scenario.json) | fork-delegate-local-join | The same; then `Inspect` and `Approve` complete in turn. |
| [local-output-condition](local-output-condition.scenario.json) | call-local-output | The process holds `status`; the called `Assess` completes submitting `verdict`. |
| [throw-input-handler](throw-input-handler.scenario.json) | compensation-throw-input | The process holds `who`; `Reserve` completes, then `Release` completes submitting `who`. |
| [gateway-local-and-scoped-payload](gateway-local-and-scoped-payload.scenario.json) | gateway-message-payload | The Message `answer` is delivered to `Catch_Answer` with one local and one triggered-scope variable. |

Notes for the target runners:

- CIB runs the delegates of `Lookup` and `Register` inside the starting command, so each consumes its schedule's `effectResult` for its element and the runner skips that stimulus later; the kernel commits the start with the effect open and takes the result as an input of its own ([synchronous-effect-failure](../synchronous-effect-failure/README.md)).
- The called instance of `call-local-output` is addressed by the derived identity `call:10:Instance_1:5:Check:1`.

The schedules carry no expected variable or Process state; the retained CIB evidence is the answer.
