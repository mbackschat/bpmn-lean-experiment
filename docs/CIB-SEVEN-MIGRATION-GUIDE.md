# Moving a model from CIB Seven

For whoever deploys a model on this engine that ran on CIB Seven 2.2.0. Under the [CIB profile](../profiles/cibseven-2.2.0/README.md) an accepted model is meant to behave as in CIB Seven. Where CIB Seven departs from a clear requirement of BPMN 2.0.2, or its timer arithmetic from ISO 8601, the engine follows the standard, and this guide says what changes and what to check. The [relation register](CIB-BPMN-RELATION-REGISTER.md) owns the evidence for each row, and most rows are still deviation candidates there.

The guide is not complete: accepted models can also differ where BPMN leaves a point open or a feature is limited. Every difference found so far has an owner in the register, but those are not sorted into rows here yet. Most features this engine lacks are refused at deployment, with a code that names the reason.

## Compensation

| Your model has | In CIB Seven 2.2.0 | Here | Details |
|---|---|---|---|
| Steps that depend on each other, each with a compensation handler | One trigger opens every handler at once | A dependent step is undone first; the handler of the step it depends on opens only when that one is complete. **Check** user interfaces and tests that expect all undo tasks at once | [CIB-DEV-0011](CIB-BPMN-RELATION-REGISTER.md#cib-dev-0011--cib-starts-every-compensation-handler-of-one-trigger-at-once) |
| A Multi-Instance Task or Call Activity with a compensation handler | The handler runs once per completed instance, and not at all after zero instances | The handler runs once for all instances. **Check** that the handler undoes the work of the whole loop | [CIB-DEV-0012](CIB-BPMN-RELATION-REGISTER.md#cib-dev-0012--cib-compensates-a-multi-instance-task-or-call-once-per-instance) |
| A Sub-Process or Transaction with a compensation boundary Event | The boundary handler runs beside the handlers inside, or twice in their place | The boundary handler runs once; handlers inside run only if it throws compensation itself. **Check** that it undoes everything or throws | [CIB-DEV-0013](CIB-BPMN-RELATION-REGISTER.md#cib-dev-0013--cib-runs-a-sub-processs-boundary-compensation-handler-beside-or-instead-of-black-box-compensation) |
| A Multi-Instance Sub-Process whose handler reads the loop item or `loopCounter` | The handler reads the loop body's values, not its own instance's | A Compensation Event Sub-Process reads its own instance's values | [CIB-DEV-0014](CIB-BPMN-RELATION-REGISTER.md#cib-dev-0014--cib-restores-the-multi-instance-bodys-locals-not-each-instances-own-to-its-instances-compensation-handlers) |

## Event Sub-Processes

| Your model has | In CIB Seven 2.2.0 | Here | Details |
|---|---|---|---|
| An interrupting Event Sub-Process that catches a Signal thrown at its own level, with no parallel path beside the thrower | The handler is lost: the Process ends, or the Sub-Process is left, as if it had run | The handler runs, and the instance ends only after it. **Check** for work that now appears for the first time | [CIB-DEV-0020](CIB-BPMN-RELATION-REGISTER.md#cib-dev-0020--cib-drops-the-interrupting-event-sub-process-a-signal-starts-from-the-interrupted-scopes-own-execution) |
| An interrupting Event Sub-Process that raises an Error or Escalation which a second Event Sub-Process at the same level also catches | The second one starts | The raise goes to the boundary Events and outward; the second one does not start | [CIB-DEV-0003](CIB-BPMN-RELATION-REGISTER.md#cib-dev-0003--cib-starts-a-sibling-event-sub-process-for-an-event-an-interrupting-handler-rethrows) |
| An Escalation Event Sub-Process that raises the same Escalation from a Sub-Process inside itself | The same handler starts again, without limit | The raise passes the handler and goes outward | [CIB-DEV-0015](CIB-BPMN-RELATION-REGISTER.md#cib-dev-0015--cib-re-enters-an-escalation-event-sub-process-for-an-escalation-raised-deeper-inside-it) |

## Joins and flows

| Your model has | In CIB Seven 2.2.0 | Here | Details |
|---|---|---|---|
| A Parallel join that one incoming flow can reach twice | Two arrivals on one flow can stand in for a missing one on another | Every incoming flow needs its own arrival. **Check** loops and merges in front of the join | [CIB-DEV-0001](CIB-BPMN-RELATION-REGISTER.md#cib-dev-0001--parallel-join-activates-from-duplicate-arrivals-through-one-incoming-flow) |
| An Inclusive join whose missing path ends elsewhere or is interrupted | The join can wait forever | The join fires as soon as nothing can reach it any more | [CIB-DEV-0002](CIB-BPMN-RELATION-REGISTER.md#cib-dev-0002--a-parked-inclusive-join-is-re-examined-only-when-another-execution-arrives-at-it) |
| An Inclusive join behind a step with `asyncAfter` | After the step's command, the join also waits for paths the step did not take | The join waits only for the path that was taken | [CIB-DEV-0016](CIB-BPMN-RELATION-REGISTER.md#cib-dev-0016--after-a-reload-cib-reads-an-asyncafter-job-as-able-to-reach-every-successor-of-its-element) |
| A Multi-Instance Activity with a default Sequence Flow | The first completed instance fails, so the loop never completes | The default flow is taken when the loop completes | [CIB-DEV-0017](CIB-BPMN-RELATION-REGISTER.md#cib-dev-0017--a-default-flow-on-a-looping-activity-fails-its-first-instance-completion-in-cib) |

## Timers

| Your model has | In CIB Seven 2.2.0 | Here | Details |
|---|---|---|---|
| A cycle with a count, such as `R3/PT4H` | A firing exactly at the last deadline starts an endless chain | The cycle ends after its count | [CIB-DEV-0006](CIB-BPMN-RELATION-REGISTER.md#cib-dev-0006--the-last-firing-of-a-finite-cycle-starts-an-endless-chain-at-its-deadline) |
| A cycle armed between two whole seconds | Later firings move to whole seconds | Every firing keeps its distance from the arming | [CIB-DEV-0007](CIB-BPMN-RELATION-REGISTER.md#cib-dev-0007--a-cycle-armed-between-whole-seconds-drifts-to-the-whole-second-grid) |
| A cycle that can fire late, after a stop for example | Missed firings are skipped and still counted | Every firing is due one period after the one before, however late that one ran. **Check** that several overdue firings in a row do no harm | [CIB-DEV-0008](CIB-BPMN-RELATION-REGISTER.md#cib-dev-0008--a-late-cycle-firing-skips-missed-occurrences-and-spends-their-count) |
| A duration in weeks from five weeks on, such as `P5W` | Converted to months and days, so its length depends on the date | Always seven days per week | [CIB-DEV-0009](CIB-BPMN-RELATION-REGISTER.md#cib-dev-0009--pnw-is-not-seven-days-per-week) |
