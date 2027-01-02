# Inclusive selection and join compositions

Answer-free schedules for [PC-CF-04](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list): Inclusive selection and synchronization at structured, unpaired, looping and scope-fed joins, the cell of [PC-CF-08](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list) that places an Inclusive join after a Sub-Process, a Call and a Multi-Instance body, and the Inclusive part of [PC-BASIC-03](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list) (declaration permutation). The [flow semantics](../../../docs/kernel/semantics/FLOW-SEMANTICS-SPEC.md#inclusive-gateway) own the meaning; these inputs only exercise it, and the retained CIB Seven `2.2.0` answer is the row's target. The profile is `cibseven-2.2.0` with no source overlay; conditions are JUEL over Boolean start variables, except the `looped-arrivals` models' literal conditions and Integer loop bound, and every wait is a User Task.

## Models

| Model | What it holds |
|---|---|
| [structured-regions](structured-regions.bpmn) | The Inclusive split *Choose checks* with three conditioned candidates (`${credit}`, `${fraud}`, `${identity}`) and a default, all four branches joined at *Checks complete* before *Decide*. |
| [structured-regions-permuted](structured-regions-permuted.bpmn) | The same source with the declaration order of every element and Sequence Flow reversed. |
| [unpaired-merge](unpaired-merge.bpmn) | An Exclusive split over *Handle urgent* and *Handle routine* whose two branches meet at an Inclusive Gateway. |
| [parallel-fed-join](parallel-fed-join.bpmn) | A Parallel fork over *Review A* and *Review B* that meet at an Inclusive Gateway. |
| [unselected-path](unselected-path.bpmn) | A Parallel fork over *Review A*, which reaches an Inclusive join, and *Review B*, which completes with a `retry` value and then either returns to the same join or ends in its own None End. |
| [loop-reentry](loop-reentry.bpmn) | An Exclusive merge, an Inclusive split with a default, an Inclusive join and the User Task *Review round*, whose completion sets `a`, `b` and `again` and may return to the merge. |
| [scoped-join](scoped-join.bpmn) | An Inclusive split over a Sub-Process, a Call Activity of `Process_Audit`, a parallel Multi-Instance User Task over `items`, and a default User Task, all joined before *Decide*. |
| [scoped-join-counted](scoped-join-counted.bpmn) | The *scoped-join* source with the Multi-Instance branch replaced by the parallel Service Task *Notify item*, whose `loopCardinality` is `${count}` and whose inner instances begin asynchronously, so each one waits for an `effectResult`. |
| [no-default-split](no-default-split.bpmn) | An Inclusive split whose two flows are both conditioned and which has no default, joined before *Decide*. |
| [join-reach-paths](join-reach-paths.bpmn) | A Parallel fork over *Review A*, which reaches the Inclusive join *Join*; *Review B*, which ends on its own but whose interrupting `PT1M` Timer boundary leads to *Join*; and *Review C*, which reaches *Join* through the Link throw and catch `to-join`. *Join* leads to *Decide*. |
| [looped-arrivals](looped-arrivals.bpmn) | An Inclusive split over the User Task *Hold* and a loop whose every pass increments the Integer `n` in the plain Task *Count* and sends one copy through the Parallel *Copy* to the Inclusive join *Join*, which *Hold* also enters, until `n` reaches the start value `limit`; *Join* leads to *Report*. |
| [looped-arrivals-second-join](looped-arrivals-second-join.bpmn) | *looped-arrivals* plus the User Task *Hold 2*, selected by the split, and the plain Task *Skip*, whose split flow is conditioned `${false}`; both enter the Inclusive join *Join 2* before *Report 2*. |

## Schedules

| Schedule | Model | Case it separates |
|---|---|---|
| [one-selected](structured-regions-one-selected.scenario.json) | structured-regions | Exactly one candidate holds. |
| [two-selected-credit-first](structured-regions-two-selected-credit-first.scenario.json) | structured-regions | Two candidates hold and the first one declared completes first. |
| [two-selected-fraud-first](structured-regions-two-selected-fraud-first.scenario.json) | structured-regions | The same two candidates complete in the other order. |
| [none-selected-default](structured-regions-none-selected-default.scenario.json) | structured-regions | No candidate holds. |
| [two-selected-credit-first](structured-regions-permuted-two-selected-credit-first.scenario.json) | structured-regions-permuted | The inputs of the original schedule with the same name, on the permuted source. |
| [urgent](unpaired-merge-urgent.scenario.json) | unpaired-merge | The urgent branch is taken. |
| [routine](unpaired-merge-routine.scenario.json) | unpaired-merge | The routine branch is taken. |
| [a-then-b](parallel-fed-join-a-then-b.scenario.json) | parallel-fed-join | One branch arrives at the join while the other branch's task is still open. |
| [b-then-a](parallel-fed-join-b-then-a.scenario.json) | parallel-fed-join | The same two arrivals in the other order. |
| [parked-then-unselected](unselected-path-parked-then-unselected.scenario.json) | unselected-path | *Review A* has arrived at the join, then *Review B* completes with `retry` false. |
| [unselected-then-parked](unselected-path-unselected-then-parked.scenario.json) | unselected-path | *Review B* completes with `retry` false before *Review A* completes. After *Review A* completes, `Decide` is the open wait: a join that waited for the unselected path would leave none. The result does not answer which route *Review B* took beforehand; ending at its own End and arriving at the join give the same variable and waits. |
| [selected-path](unselected-path-selected-path.scenario.json) | unselected-path | *Review A* has arrived at the join, then *Review B* completes with `retry` true. After *Review A* completes, only *Review B* is open (a join that fired at the first arrival would open `Decide` beside it); after *Review B* completes, `retry` is true and `Decide` is open. The result does not answer which route *Review B* took into or past the join: the kernel also fires a parked join when the last blocker ends elsewhere ([CIB-DEV-0002](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-dev-0002--a-parked-inclusive-join-is-re-examined-only-when-another-execution-arrives-at-it)), so *Review B* ending at its own End gives the same result; [parked-then-unselected](unselected-path-parked-then-unselected.scenario.json) is the schedule where CIB and the kernel differ. |
| [both-then-a-only](loop-reentry-both-then-a-only.scenario.json) | loop-reentry | The first round selects two branches; the review then selects only the first for the second round. |
| [a-only-then-both](loop-reentry-a-only-then-both.scenario.json) | loop-reentry | The first round selects one branch; the review then selects two for the second round. |
| [all-selected](scoped-join-all-selected.scenario.json) | scoped-join | The Sub-Process, the Call and the Multi-Instance branch are all selected and complete in that order. |
| [scope-only](scoped-join-scope-only.scenario.json) | scoped-join | Only the Sub-Process branch is selected. |
| [call-and-batch-reversed](scoped-join-call-and-batch-reversed.scenario.json) | scoped-join | The Call and the Multi-Instance branch are selected; the second body completes before the first, and the Call's task completes last. |
| [all-selected](scoped-join-counted-all-selected.scenario.json) | scoped-join-counted | The Sub-Process, the Call and both Multi-Instance effects arrive in that order, the join waiting while any selected branch is still upstream. |
| [scope-only](scoped-join-counted-scope-only.scenario.json) | scoped-join-counted | Only the Sub-Process branch is selected. |
| [call-and-batch-reversed](scoped-join-counted-call-and-batch-reversed.scenario.json) | scoped-join-counted | The Call and the Multi-Instance branch are selected; the second instance's effect settles before the first, and the Call's task completes last. |
| [none-selected](no-default-split-none-selected.scenario.json) | no-default-split | No candidate holds. |
| [one-selected](no-default-split-one-selected.scenario.json) | no-default-split | One candidate holds. |
| [link-and-boundary](join-reach-paths-link-and-boundary.scenario.json) | join-reach-paths | `cibseven-2.2.0`: A, then C, then B complete. The join waits for C through the Link and not for B, whose only path to it is a boundary (CIB-INT-0020), so *Decide* opens when C arrives; CIB is predicted to answer the same, since `BpmnParse` rewires the flow into a Link throw to its catch and `InclusiveGatewayActivityBehavior#isReachable` follows only outgoing transitions. |
| [link-and-boundary-standards](join-reach-paths-link-and-boundary-standards.scenario.json) | join-reach-paths | Kernel-only, `bpmn-2.0.2`: the same journey; the standards reading follows the boundary as well, so the join waits for B and fires once B ends without reaching it. |
| [171-then-hold](looped-arrivals-171-then-hold.scenario.json) | looped-arrivals | `limit` is 171: 171 copies have arrived at *Join* when *Hold* completes, so the join's reach starts from more parked positions than the kernel's former reach search had fuel for (DC3). |
| [359-then-hold2](looped-arrivals-second-join-359-then-hold2.scenario.json) | looped-arrivals-second-join | `limit` is 359: *Hold 2* completes while 359 copies wait at *Join* and *Hold* is open, none of which can reach *Join 2*'s empty input from *Skip* (DC3). |

## Kernel restrictions these inputs reconcile

The [unpaired-merge](unpaired-merge.bpmn), [parallel-fed-join](parallel-fed-join.bpmn), [unselected-path](unselected-path.bpmn), [loop-reentry](loop-reentry.bpmn) and [scoped-join](scoped-join.bpmn) models fixed CIB's answer for the unstructured Inclusive joins, and [no-default-split](no-default-split.bpmn) for a split that may select nothing, before the kernel admitted both under the [Inclusive Gateway semantics](../../../docs/kernel/semantics/FLOW-SEMANTICS-SPEC.md#inclusive-gateway). [scoped-join-counted](scoped-join-counted.bpmn) holds the same joins with a counted Multi-Instance body in place of [scoped-join](scoped-join.bpmn)'s element variable.

Notes for the target runners:

- The Call's called instance is addressed by its derived identity `call:10:Instance_1:9:AuditCall:1`.
- [none-selected](no-default-split-none-selected.scenario.json) has an engine step that can fail inside the start; the CIB runner records such a step as the command outcome.
- The Multi-Instance branch is collection-driven by the start value `items`, a String List of two members.
- In [scoped-join-counted](scoped-join-counted.bpmn) the Multi-Instance branch is counted by the start value `count`, 2; its instances are addressed as `NotifyItem` activations 1 and 2, and each `effectResult` succeeds with no outputs.

The schedules carry no expected route or state; the retained CIB evidence is the answer.

The `kernel-only` schedules name no CIB revision (`not-applicable`), so no CIB run takes them, and the differential compares the Lean kernel with the TypeScript kernel on them.
