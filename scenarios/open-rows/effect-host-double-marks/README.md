# Effect hosts with both job marks

Answer-free witnesses for the numbering of the `asyncAfter` job of an effect host that also carries `asyncBefore`, under the asynchronous-continuation row [PC-AUTO-03](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list) and R-03 of the [conformance risk register](../../../docs/kernel/CONFORMANCE-RISK-REGISTER.md#verdicts). The kernel crosses an effect host's `asyncBefore` under `declarationDepthFirst` ([CIB-EXT-0001](../../../docs/CIB-BPMN-RELATION-REGISTER.md)), so the effect's occurrence is the element's first activation, and stands its `asyncAfter` as a job on the element's job counter (`ActivationRole.job`). Whether that job is the counter's first or its second depends on whether the crossed `asyncBefore` job counts, which the CIB runner's rank rule ([`CibSevenOccurrences.jobActivation`](../../../runners/cibseven/src/main/java/org/bpmnlean/cibseven/CibSevenOccurrences.java)) decides from the job log: it ranks a job among every continuation job CIB created at the element. The schedules carry no expected state and no expected key; the retained CIB evidence is the answer. The models are project-authored MIT source under the `cibseven-2.2.0` profile with no source overlay.

## Models and schedules

| Schedule | Case it exercises |
|---|---|
| [service-double-marked](service-double-marked.scenario.json) | A Service Task *Charge* bound to the effect handler with `asyncBefore` and `asyncAfter`: the start, the effect's success result, then the element's job run under activations 1, 2 and 3 in turn. Model: [service-double-marked](service-double-marked.bpmn). |
| [send-double-marked](send-double-marked.scenario.json) | The same with a Send Task *Notify*, which the profile admits when it is bound to the handler by `camunda:delegateExpression` ([CIB-EXT-0019](../../../docs/CIB-BPMN-RELATION-REGISTER.md)). Model: [send-double-marked](send-double-marked.bpmn). |

## Notes for target runners

- A stimulus the run rejects is evidence too, so each schedule probes three job keys after the result: a run that finds no job at its key is a rejection, not a harness failure.
- If the crossed `asyncBefore` job counts on the element's counter, as the runner's rank rule gives it, the after job is activation 2, and activation 1 names the crossed job, which no longer stands. If it does not count, the after job is activation 1 and activations 2 and 3 name no job.
- CIB's answer decides which of the two readings holds; the schedules encode neither.
