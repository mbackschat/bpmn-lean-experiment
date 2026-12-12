# Failing, retried and duplicated compensation handler effects

This directory serves [PC-COMPENSATION-04](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list) (business and technical failure of handlers, cancellation, the continuation waiting for every required handler, stale and repeated handler results) and the handler-failure disposition of [PC-COMPENSATION-01](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list). The [failing-handlers model](failing-handlers.bpmn) is project-authored MIT source for the `cibseven-2.2.0` profile; every schedule is answer-free and CIB Seven `2.2.0` supplies the retained answer. Transport-level lost responses belong to the Temporal host; here a lost response is the same result delivered again.

## Model

After a Parallel fork the Human Tasks `UserTask_Book1` and `UserTask_Book2` each have a Compensation Boundary Event whose handler is a Service Task (`ServiceTask_Release1`, `ServiceTask_Release2`; the runner's delegate binding, asynchronous before, answered by `effectResult`). They converge on a Parallel join, an untargeted Intermediate throw and `UserTask_After`. An interrupting Error Event Sub-Process for `RELEASE_FAILED` runs `UserTask_Recover`. Every schedule completes both Human Tasks first, so both handlers are the subject.

Two further models witness R-13 of the conformance risk register (`docs/kernel/CONFORMANCE-RISK-REGISTER.md`), the handler kinds on which CIB's throw does or does not continue after an uncaught Error. Both are project-authored MIT source for the `cibseven-2.2.0` profile, bind their Service Tasks as the failing-handlers model does and are answered by `effectResult`.

- [single-task-handler](single-task-handler.bpmn): the Human Task `UserTask_Book` has a Compensation Boundary Event whose handler is the Service Task `ServiceTask_Release`; an untargeted Intermediate throw and `UserTask_After` follow `UserTask_Book`.
- [subprocess-handler](subprocess-handler.bpmn): the boundary's handler is the in-place Sub-Process `SubProcess_Undo` (`isForCompensation`), whose Service Task `ServiceTask_Release` is the one that fails.

## Schedules

| Schedule | Journey |
|---|---|
| [both-succeed-reversed](both-succeed-reversed.scenario.json) | Release 2 succeeds, `UserTask_After` is attempted, Release 1 succeeds, `UserTask_After` is attempted again. |
| [one-fails-caught](one-fails-caught.scenario.json) | Release 1 fails with `RELEASE_FAILED`, Release 2 is then answered successfully, and `UserTask_Recover` completes. |
| [one-fails-uncaught](one-fails-uncaught.scenario.json) | Release 1 fails with `OTHER_FAILURE`, which no handler of the Process catches, Release 2 succeeds, and `UserTask_After` is attempted. |
| [late-failure-after-success](late-failure-after-success.scenario.json) | Release 1 succeeds, Release 2 then fails with `RELEASE_FAILED`, and `UserTask_Recover` completes. |
| [technical-failure-retried](technical-failure-retried.scenario.json) | With incidents enabled and not cancellable, Release 1 fails technically, its incident is retried, Release 1 and Release 2 then succeed, and `UserTask_After` completes. |
| [technical-failure-cancelled](technical-failure-cancelled.scenario.json) | With incidents enabled and cancellable, Release 1 fails technically and its incident cancels the Process; Release 2 is answered afterwards. |
| [duplicate-results](duplicate-results.scenario.json) | Release 1 succeeds twice, Release 2 succeeds twice, then `UserTask_After` is completed twice. |
| [single-task-handler-uncaught](single-task-handler-uncaught.scenario.json) | The only handler, a Task, fails with `OTHER_FAILURE`, which nothing catches, and `UserTask_After` is attempted, which shows whether the throw continued. |
| [failing-handler-first](failing-handler-first.scenario.json) | Both Human Tasks complete in order, so CIB runs Release 2 first; Release 2 fails with `OTHER_FAILURE`, Release 1 is answered successfully, and `UserTask_After` is attempted. |
| [subprocess-handler-uncaught](subprocess-handler-uncaught.scenario.json) | The control: the handler is a Sub-Process whose Service Task fails with `OTHER_FAILURE`, and `UserTask_After` is attempted. |

The schedules `single-task-handler-uncaught`, `failing-handler-first` and `subprocess-handler-uncaught` fail with a business Error code that no Event Sub-Process or boundary of their model catches. The schedules carry no expected failure disposition, handler state or Process state; the retained CIB evidence is the answer.
