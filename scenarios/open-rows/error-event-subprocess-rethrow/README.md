# Error rethrown from an Error Event Sub-Process

This directory serves [PC-ERROR-02](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list): an Error End inside an interrupting Error Event Sub-Process (ESP), thrown with the handler's own code and with another code, and whether the handler that is running or already disposed takes part in the search for its catcher. The [relay model](relay-and-wrap.bpmn) is project-authored MIT source for the `cibseven-2.2.0` profile; every schedule is answer-free and CIB Seven `2.2.0` supplies the retained answer.

The Sub-Process `Core` runs the Service Task `Work`, answered by `effectResult`, and holds two interrupting ESPs: `Handler_Core_Raw` catches `RAW_FAILURE` and, after the Human Task `Translate_Raw`, ends in an Error End with the same code; `Handler_Core_Other` catches `OTHER_FAILURE` and, after `Translate_Other`, ends in an Error End `WRAPPED_FAILURE`. The enclosing Sub-Process `Wrapper` has an exact boundary for each of `RAW_FAILURE` and `WRAPPED_FAILURE`, each leading to its own Human Task.

The [sibling model](rethrow-sibling-handler.bpmn) separates [CIB-DEV-0003](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-dev-0003--cib-starts-a-sibling-event-sub-process-for-an-event-an-interrupting-handler-rethrows). The Sub-Process `Core` runs the User Task `Work` to an Error End `RAW`; its interrupting ESP `Handler_Raw` catches `RAW` and, after the User Task `Translate`, ends in an Error End `SECOND`, which both the interrupting ESP `Handler_Second` of `Core` (the User Task `Handle_Second`) and the interrupting `SECOND` boundary of `Core` (the User Task `Recover_Second`) catch.

| Scenario | Case it exercises |
|---|---|
| [same-code-rethrow](same-code-rethrow.scenario.json) | `Work` fails with `RAW_FAILURE`, the handler's translation completes, and the handler ends in the same code. |
| [different-code-rethrow](different-code-rethrow.scenario.json) | `Work` fails with `OTHER_FAILURE`, the handler's translation completes, and the handler ends in another code. |
| [rethrow-sibling-handler](rethrow-sibling-handler.scenario.json) | `Work` and `Translate` complete, so the interrupting handler raises `SECOND`; the schedule then completes `Handle_Second` and `Recover_Second`, so either catcher's path shows. |

The schedules carry no expected route or Process state; the retained CIB evidence is the answer.
