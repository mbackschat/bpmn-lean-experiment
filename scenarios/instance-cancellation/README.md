# Cancelling a process instance from outside the model

An operator ends one process instance that has no failed step. BPMN 2.0.2 defines no such command; its nearest term is Termination (§10.5.1), which ends work at once, without compensation or event handling. CIB Seven offers it as a deletion. The schedules ask CIB Seven `2.2.0` what that deletion does where reading its source leaves a doubt or where the kernel is meant to differ.

Every schedule is answer-free and runs under the `cibseven-2.2.0` profile. The stimulus is `cancelInstance` with `externallyTerminated: true` and no skip option, the call CIB's REST interface makes when a request sets no option: `deleteProcessInstance(id, reason, false, true)`. Late inputs after the cancellation show what is gone, since an input to work that no longer exists is `rejected`.

## Models

The five models in this directory are project-authored MIT source; the other schedules reuse retained models without copying them.

| Model | What it holds |
|---|---|
| [joined-call](joined-call.bpmn) | A Call Activity and the User Task `CheckOrder` run in parallel and meet in a Parallel join before `ShipOrder`. |
| [mapped-tasks](mapped-tasks.bpmn) | Two open User Tasks, one in the Process and one in a Sub-Process, each with a local input and an output mapping that writes a Process variable. |
| [batch-sender](batch-sender.bpmn), [batch-sender-asynchronous](batch-sender-asynchronous.bpmn) | After `PackBatch` a Signal throw, then an asynchronous Service Task beside a five-second Timer. The second model differs only in `camunda:async="true"` on the throw. |
| [batch-receiver](batch-receiver.bpmn) | Waits for that Signal in a catch, then at the User Task `TakeBatch`, which shows its receipt. |
| [pickup](../open-rows/terminate-called-child/pickup.bpmn) | Two Calls of one process and a User Task in parallel, without a join. |
| [parallel](../open-rows/multi-instance-call-activity/parallel.bpmn), [parallel-quorum](../open-rows/multi-instance-call-activity/parallel-quorum.bpmn), [sequential](../open-rows/multi-instance-call-activity/sequential.bpmn) | A Multi-Instance Call over three reviewers. |
| [cancel-with-waiting-handlers](../open-rows/transaction-cancel-waiting-handlers/cancel-with-waiting-handlers.bpmn) | A Transaction with two compensable Activities and two more open ones. |

## Schedules and expectations

The expectations were written on 2026-12-28 from CIB's pinned source, before any of these schedules ran. They are predictions, not evidence, and no runner reads them. The retained CIB evidence is the answer, and a difference from this table is a finding to explain.

| Schedule | Question | Expected of CIB |
|---|---|---|
| [called-target-before-join](called-target-before-join.scenario.json) | Does a deleted called instance end its caller, and is the flow after its Call taken? | The caller stays `running`, the late `CountShelf` is rejected, `CheckOrder` completes. The join never fires: `ShipOrder` does not open, and the caller stays `running` without any open wait. |
| [called-target-sibling-survives](called-target-sibling-survives.scenario.json) | The same without a join, beside a second called instance. | Only the north called instance ends. `UserTask_AfterA` never opens. The south branch and the log complete, and the caller ends `completed`. |
| [called-target-in-parallel-loop](called-target-in-parallel-loop.scenario.json) | Does a parallel loop finish without the deleted instance? | Yes: after the first and the third reviewer `UserTask_Publish` opens and completes the instance (`ParallelMultiInstanceActivityBehavior`, `destroyInnerInstance`, lowers only the number of active instances). |
| [called-target-in-quorum-loop](called-target-in-quorum-loop.scenario.json) | Does the completion condition count the deleted instance as completed? | No: with a quorum of two, `UserTask_Publish` opens only after the third reviewer, not already after the first. |
| [called-target-in-sequential-loop](called-target-in-sequential-loop.scenario.json) | Does a sequential loop go on with the next instance? | No: the Call is the caller's only work, so the caller is deleted with it (`AbstractInstanceCancellationCmd` climbs to the topmost execution with one child). The status is `cancelled`, no second instance starts, and every later input is rejected. |
| [open-output-mappings](open-output-mappings.scenario.json) | Do the output mappings of the removed Activities still write? | Yes: `amount` ends as `drafted-amount` and `report` as `drafted-report`. The kernel writes nothing for an Activity that does not complete ([CIB-LIM-0057](../../docs/CIB-BPMN-RELATION-REGISTER.md)). The second cancellation is rejected. |
| [open-transaction](open-transaction.scenario.json) | Does an open Transaction with completed compensable work roll back? | No: the status is `cancelled` at once, no handler starts, and the cancellation path is not taken. |
| [compensation-under-way](compensation-under-way.scenario.json) | What happens to a compensation that waits for a handler? | It ends with the instance: the status is `cancelled`, the late handler is rejected, and the cancellation path is not taken. CIB starts all handlers of the Transaction together, so no handler is still to come. |
| [signal-thrown-before](signal-thrown-before.population-scenario.json) | A Signal thrown before the cancellation, a due Timer and an open job. | The receiver already stands at `TakeBatch` and stays there. The sender is `cancelled`, and its late Timer and Service Task result are rejected. |
| [signal-scheduled-before](signal-scheduled-before.population-scenario.json) | The same, but the Signal's delivery is still a job when the sender is cancelled. | The delivery job belongs to the receiver (`EventSubscriptionJobDeclaration`, `newJobInstance`), so it survives and runs: the receiver reaches `TakeBatch`. |

A listener that raises during the deletion is not covered: the profile admits no execution listener.

## Standing until CIB has answered

Both kernels run the command ([CIB-EXT-0077](../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-ext-0077--an-operator-ends-one-running-root-process-instance)). A schedule without retained evidence is compared between the kernels only, so it claims no agreement with CIB. Three differences are expected once the evidence is retained, and a relation owns each: a called instance as the target is refused as `unsupported cancel-instance-called` (CIB-EXT-0077, the five `called-target` schedules), the output mappings of removed Activities write nothing (CIB-LIM-0057, `open-output-mappings`), and the profile refuses the sender of `signal-scheduled-before` at deployment (`throw.signal.asynchronous`, CIB-EXT-0073).
