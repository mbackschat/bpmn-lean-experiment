# Continuation job failure

Answer-free models for [PC-AUTO-03](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list), toward selecting [CIB-EXT-0026](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-ext-0026--a-continuation-failure-after-an-effect-result-fails-the-job) in the CIB profiles (owner decision 2026-12-09): the selection waits for the CIB answers to these scenarios. Each run meets an Exclusive Gateway whose two conditions are false and which has no default, which fails the transaction it runs in (CIB-INT-0003). Under `ContinuationFailure.incident` that transaction is a continuation job's, which fails the job: its retries count down from three and its incident opens at zero ([CIB-EXT-0013](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-ext-0013-failed-job-service-task-incident-and-retry)); under `rolledBack`, which the profiles read today, the run rolls back. The models are project-authored MIT source under the `cibseven-2.2.0` profile.

## Models

| Model | Scenario | What it holds |
|---|---|---|
| [before-job](before-job.bpmn) | [before-job](before-job.scenario.json) | The Task *Prepare* is `asyncBefore`, so the start leaves its job; each of the job's three runs meets *Route*, the third opens the incident, a retry resolves it and the fourth run opens the next generation. |
| [after-job](after-job.bpmn) | [after-job](after-job.scenario.json) | The User Task *Review* is `asyncAfter`, so its completion leaves its job; each of the job's three runs meets *Route*, and the third opens the incident. |
| [after-effect](after-effect.bpmn) | [after-effect](after-effect.scenario.json) | The Service Task *Charge*'s successful result meets *Route* in the continuation the result reaches, the path CIB-INT-0003 excludes, which fails *Charge*'s job; a retry and a second successful result open the next generation. |
