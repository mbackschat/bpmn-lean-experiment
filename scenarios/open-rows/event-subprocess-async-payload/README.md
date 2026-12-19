# An Event Sub-Process's `asyncBefore` and a Message's triggered-scope payload

Answer-free witnesses owned by R-06 of the conformance risk register (`docs/kernel/CONFORMANCE-RISK-REGISTER.md`), under the Message Event Sub-Process row [PC-MESSAGE-07](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list). CIB Seven `2.2.0` stores no payload across an Event Sub-Process's `asyncBefore` job; it is inferred that a Message's triggered-scope payload is lost there when the mark is on the Event Sub-Process element, while the mark on its Message start Event keeps it. The retained CIB answer decides whether the inference holds. Both models are project-authored MIT source for the `cibseven-2.2.0` profile with no source overlay; every schedule is answer-free.

## Models

| Model | What it holds |
|---|---|
| [element-marked](element-marked.bpmn) | A None Start, the Human Task `Wait` and a None End, and the non-interrupting Event Sub-Process `Watch` with `camunda:asyncBefore="true"` on the element itself, whose Message start Event `StartEvent_Alert` (the Message `alert`, no correlation key) leads to the Human Task `Inspect`, whose output parameter `seen` reads `payload` through `execution.getVariable`, so the root scope observes it: CIB's `setVariable` from the Event Sub-Process creates `seen` at the root, null where `payload` is absent. |
| [start-marked](start-marked.bpmn) | The same model with the `asyncBefore` mark on `StartEvent_Alert` instead of on `Watch`. |

## Schedules

| Schedule | Model | Case it exercises |
|---|---|---|
| [element-marked](element-marked.scenario.json) | element-marked | The instance starts; `alert` is correlated with the variable `payload` = `"p1"` on the triggered scope; the job of `Watch`, if one stands, runs; `Inspect` then `Wait` complete. |
| [start-marked](start-marked.scenario.json) | start-marked | The same journey, the job keyed on `StartEvent_Alert`. |

The schedules carry no expected variable, job or Process state; the retained CIB evidence is the answer.

## Notes for the target runners

- The job stimulus is a `timerFire` with `role: "job"`, keyed on the element that carries the mark, as the [continuation job failure](../continuation-job-failure/finish-job-root.scenario.json) witnesses key theirs. The CIB runner publishes both marks' jobs as job waits: the element's since R-06, the start Event's since R-37 (2026-12-19). start-marked's retained answer, taken while the runner still released the start Event's job inside the delivering command, was dropped with that change and retaken by Verify run 50456650943; the kernel still refuses the schedule at deployment for its `execution` read (`expression.juel.engineContext`), as it does `element-marked`.
- The payload is observed only through `seen`: the runner projects the root scope's variables alone, and `payload` lives on the triggered scope.
- The payload travels as `triggeredScopeVariables` on the `deliver` stimulus (CIB's `MessageCorrelationBuilder#setVariablesToTriggeredScope`); the kernel refuses it under the element's mark, where CIB loses it (`delivery-variables-triggered-scope-async-event-subprocess`, [CIB-LIM-0197](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-lim-0197--cib-drops-a-correlations-local-or-triggered-scope-variables-with-the-execution-that-holds-them)), and installs it in the Event Sub-Process before its start's job stands under the start Event's (CIB-EXT-0025).
