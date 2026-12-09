# Third-party model census ledger

## Status

The goal's census ([PLAN](PLAN.md#goal): "a third party can deploy each of the census models"), pinned at A2's closure (2026-12-08). This document owns the census's input list, its pinned revisions and each model's classification; [PLAN](PLAN.md) owns what lands when, and the [relation register](CIB-BPMN-RELATION-REGISTER.md) owns every classification a register entry states. A later stage re-runs the census at its own closure and replaces the table below.

## Input

109 models, the input of spike T1a (2026-11-17, [rewrite-2 proposal](REWRITE-2-PROPOSAL.md)):

| Source | Pinned revision | License | Selection rule | Models |
|---|---|---|---|---|
| `camunda/camunda-bpm-examples` | `6c7f4c4adb4beb9a2f5d4c5e49fc1ddfc6dab3fc` (2026-08-28) | Apache-2.0 | every `.bpmn` file of the tree | 54 |
| `cibseven/cibseven` | `5a45b47ea22688d774de97277c3ff7013f54fdd2`, the [registered checkout](SOURCES.md#project-created-local-reference-checkouts) | Apache-2.0 | every `.bpmn` file outside a `test` directory and `node_modules` | 55 |

The models stay in their sources and are not redistributed. Both are [registered checkouts](SOURCES.md#project-created-local-reference-checkouts) locked in [`external-sources.lock`](../scripts/external-sources.lock) at the revisions above, which the walk checker's corpus guard (K5a, `packages/differential/test/walk-checker-corpus.integration-test.ts`) reads.

## Method

Each model is compiled as shipped, one file per deployment with no source overlay, through the built reader and the TypeScript kernel's admission (`admitAll`, which reports every refusal, AD2), under `cibseven-2.2.0` and `bpmn-2.0.2`. A model the kernel refuses `work.call.calledProcessMissing` is compiled again beside every other model of its directory, each its own deployment, as the engine API assembles registered deployments. The run reads the code at A2's closure; the runner is a session script (Rule 3), so this table, not the runner, is the record.

## Result at A2's closure

| Profile | Admitted | Camunda examples | CIB Seven models |
|---|---|---|---|
| `cibseven-2.2.0` | 78 of 109 | 47 of 54 | 31 of 55 |
| `bpmn-2.0.2` | 19 of 109 | 10 of 54 | 9 of 55 |

T1a found 2 of 109 admitted under `cibseven-2.2.0` before the rewrite's breadth stages.

The 31 models refused under `cibseven-2.2.0`, by the class of their first refusal:

| Class | Models | Owner |
|---|---|---|
| Excluded by the [compatibility scope](CIB-SEVEN-COMPATIBILITY-SCOPE-PROPOSAL.md): execution listeners (4), connectors (1), general JUEL methods and functions (3), a script language other than JavaScript (1) | 9 | the scope's reopen conditions |
| Excluded by [interchange admission](INTERCHANGE-ADMISSION-SPEC.md) or a model fault: not valid against the BPMN XSD (1), an undeclared `camunda` prefix (3), a callee in no census file (1) | 5 | none |
| A Call's tenant ([CIB-LIM-0033](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0033--a-calls-tenant-is-refused-in-one-tenant-less-population)) | 1 | the register |
| In the ceiling, a Call across deployments ([#94](https://github.com/mbackschat/bpmn-lean-experiment/issues/94)): one model is admitted when assembled with its callee, three call processes of another process application | 4 | H3 |
| In the ceiling, a Timer date | 2 | A3's Date arm |
| In the ceiling, a script parameter value that reads only variables ([CIB-LIM-0085](CIB-BPMN-RELATION-REGISTER.md)); the one model fails deliberately | 1 | [A2 landing ledger](PLAN.md#a2-landing-ledger) |
| Excluded by the owner's Script contract (no write-back, no host objects; [script semantics](kernel/semantics/SCRIPT-SEMANTICS-SPEC.md)): a script parameter value that writes through `execution.setVariable` | 1 | none |
| In the ceiling and outside A2's tiers: a non-default standard property, `DataStore.isUnlimited="false"` (6) or a User Task's `implementation` (2), which CIB ignores and the reader refuses rather than drop a meaning BPMN gives it | 8 | [A2 landing ledger](PLAN.md#a2-landing-ledger) |

Under `bpmn-2.0.2` every refusal is the standards profile's reading, no CIB relation selected. First refusals: `work.service.unboundImplementation` 28 ([CIB-LIM-0051](CIB-BPMN-RELATION-REGISTER.md)), `source.reference` 9 (CIB-EXT-0064 is selected by the cibseven profiles only), `flow.condition.foreign` 7, `reader.unknownProperty` 7, `work.call.calledProcessMissing` 5, `extension.retained` 18 over seven names, `start.form` 4, `parser.warning` 3, and 9 others of at most 2 each.

## Per model

The refusal columns list every distinct code `admitAll` reports, in report order; the class reads the first.

| Source | Path | `cibseven-2.2.0` | Class | `bpmn-2.0.2` |
|---|---|---|---|---|
| Camunda | `bpmn-model-api/parse-bpmn/src/test/resources/process.bpmn` | `extension.retained:executionListener`, `job.exclusive`, `work.script.language` | excluded: execution listeners are deferred ([scope](CIB-SEVEN-COMPATIBILITY-SCOPE-PROPOSAL.md)) | `extension.retained:executionListener`, `flow.condition.foreign` |
| Camunda | `clients/java/order-handling/order-handling.bpmn` | admitted | — | `event.condition.foreign`, `work.service.unboundImplementation` |
| Camunda | `deployment/ejb-pa-jakarta/src/main/resources/EjbExpressionResolvingTest.testResolveBean.bpmn` | admitted | — | `work.service.unboundImplementation` |
| Camunda | `deployment/embedded-spring-rest/src/main/resources/loanApproval.bpmn` | admitted | — | `work.service.unboundImplementation` |
| Camunda | `deployment/servlet-pa/src/main/resources/exampleProcess.bpmn` | admitted | — | `work.service.unboundImplementation` |
| Camunda | `deployment/spring-servlet-pa-tomcat/src/main/resources/SpringExpressionResolvingTest.testResolveBean.bpmn` | admitted | — | `work.service.unboundImplementation` |
| Camunda | `deployment/spring-servlet-pa-tomcat/src/main/resources/SpringExpressionResolvingTest.testResolveBeanFromJobExecutor.bpmn` | admitted | — | `work.service.unboundImplementation` |
| Camunda | `deployment/spring-servlet-pa-wildfly/src/main/resources/SpringExpressionResolvingTest.testResolveBean.bpmn` | admitted | — | `work.service.unboundImplementation` |
| Camunda | `deployment/spring-servlet-pa-wildfly/src/main/resources/SpringExpressionResolvingTest.testResolveBeanFromJobExecutor.bpmn` | admitted | — | `work.service.unboundImplementation` |
| Camunda | `migration/migrate-on-deployment/src/main/resources/exampleProcess.bpmn` | admitted | — | `start.initiator`, `work.user.assignee` |
| Camunda | `multi-tenancy/schema-isolation/src/main/resources/processes/tenant1/tenant1_process.bpmn` | admitted | — | admitted |
| Camunda | `multi-tenancy/schema-isolation/src/main/resources/processes/tenant2/tenant2_process.bpmn` | admitted | — | `work.service.unboundImplementation` |
| Camunda | `multi-tenancy/tenant-identifier-embedded/src/main/resources/processes/tenant1/tenant1_process.bpmn` | admitted | — | `work.service.unboundImplementation` |
| Camunda | `multi-tenancy/tenant-identifier-embedded/src/main/resources/processes/tenant2/tenant2_process.bpmn` | admitted | — | `work.service.unboundImplementation` |
| Camunda | `multi-tenancy/tenant-identifier-shared-definitions/src/main/resources/processes/default/mainProcess.bpmn` | `work.call.calledProcessMissing` | assembled with its callee: `work.call.tenant`, a Call's tenant ([CIB-LIM-0033](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0033--a-calls-tenant-is-refused-in-one-tenant-less-population)) | `work.call.calledProcessMissing` |
| Camunda | `multi-tenancy/tenant-identifier-shared-definitions/src/main/resources/processes/default/subProcess.bpmn` | admitted | — | admitted |
| Camunda | `multi-tenancy/tenant-identifier-shared-definitions/src/main/resources/processes/tenant2/subProcess.bpmn` | admitted | — | admitted |
| Camunda | `multi-tenancy/tenant-identifier-shared/src/main/resources/processes/tenant1/tenant1_process.bpmn` | admitted | — | `work.service.unboundImplementation` |
| Camunda | `multi-tenancy/tenant-identifier-shared/src/main/resources/processes/tenant2/tenant2_process.bpmn` | admitted | — | `work.service.unboundImplementation` |
| Camunda | `process-engine-plugin/bpmn-parse-listener/src/main/resources/bpmnParseListener.bpmn` | admitted | — | `work.service.unboundImplementation` |
| Camunda | `process-engine-plugin/bpmn-parse-listener/src/main/resources/bpmnParseListenerOnUserTask.bpmn` | admitted | — | admitted |
| Camunda | `process-engine-plugin/custom-history-level/src/main/resources/process-history-activity.bpmn` | admitted | — | `work.service.unboundImplementation` |
| Camunda | `process-engine-plugin/custom-history-level/src/main/resources/process-history-custom-variable.bpmn` | admitted | — | `work.service.unboundImplementation` |
| Camunda | `process-engine-plugin/custom-history-level/src/main/resources/process-history-full.bpmn` | admitted | — | `work.service.unboundImplementation` |
| Camunda | `process-engine-plugin/custom-history-level/src/main/resources/process-history-none.bpmn` | admitted | — | `work.service.unboundImplementation` |
| Camunda | `process-engine-plugin/custom-history-level/src/main/resources/process.bpmn` | admitted | — | `work.service.unboundImplementation` |
| Camunda | `process-engine-plugin/failed-job-retry-profile/src/main/resources/retry-example.bpmn` | admitted | — | `work.service.unboundImplementation` |
| Camunda | `process-engine-plugin/handling-jpa-variables/src/test/resources/process.bpmn` | admitted | — | admitted |
| Camunda | `quarkus-extension/datasource-example/src/main/resources/bpmn/process.bpmn` | admitted | — | `work.service.unboundImplementation` |
| Camunda | `quarkus-extension/spin-plugin-example/src/main/resources/process.bpmn` | admitted | — | `multiInstance.elementVariable`, `work.service.unboundImplementation` |
| Camunda | `scripttask/xslt-scripttask/src/main/resources/xslt-example.bpmn` | `extension.retained:executionListener`, `work.script.resource` | excluded: execution listeners are deferred ([scope](CIB-SEVEN-COMPATIBILITY-SCOPE-PROPOSAL.md)) | `extension.retained:executionListener`, `work.script.resource` |
| Camunda | `servicetask/rest-service/src/main/resources/invokeRestService.bpmn` | `extension.retained:connector`, `work.service.unboundImplementation` | excluded: connectors are deferred ([scope](CIB-SEVEN-COMPATIBILITY-SCOPE-PROPOSAL.md)) | `extension.retained:connector`, `flow.condition.foreign` |
| Camunda | `servicetask/service-invocation-asynchronous/src/main/resources/asynchronousServiceInvocation.bpmn` | admitted | — | `work.service.unboundImplementation` |
| Camunda | `servicetask/service-invocation-synchronous/src/main/resources/synchronousServiceInvocation.bpmn` | admitted | — | `work.service.unboundImplementation` |
| Camunda | `spin/dataformat-configuration-global/src/main/resources/testProcess.bpmn` | admitted | — | `work.script` |
| Camunda | `spin/dataformat-configuration-in-process-application/src/main/resources/testProcess.bpmn` | admitted | — | `work.script` |
| Camunda | `spring-boot-starter/example-simple/src/main/resources/bpmn/sample.bpmn` | admitted | — | `work.service.unboundImplementation` |
| Camunda | `spring-boot-starter/example-twitter/src/main/resources/TwitterDemoProcess.bpmn` | admitted | — | `flow.condition.foreign` |
| Camunda | `spring-boot-starter/example-web/src/main/resources/bpmn/sample.bpmn` | admitted | — | `work.service.unboundImplementation` |
| Camunda | `spring-boot-starter/example-webapp-ee/src/main/resources/bpmn/sample.bpmn` | admitted | — | admitted |
| Camunda | `spring-boot-starter/example-webapp/src/main/resources/bpmn/sample.bpmn` | admitted | — | `work.service.unboundImplementation` |
| Camunda | `spring-boot-starter/external-task-client/loan-granting-spring-boot-webapp/src/main/resources/bpmn/loan-granting.bpmn` | `mapping.parameter.script` | excluded: its script writes through `execution.setVariable`, which the owner's Script contract excludes ([script semantics](kernel/semantics/SCRIPT-SEMANTICS-SPEC.md)) | `flow.condition.foreign` |
| Camunda | `startevent/message-start/src/main/resources/instantiating_process.bpmn` | admitted | — | `work.service.unboundImplementation` |
| Camunda | `startevent/message-start/src/main/resources/message_start_process.bpmn` | admitted | — | admitted |
| Camunda | `testing/assert/job-announcement-publication-process/src/test/resources/camunda-testing-job-announcement-publication.bpmn` | admitted | — | `flow.condition.foreign` |
| Camunda | `testing/assert/job-announcement-publication-process/src/test/resources/camunda-testing-job-announcement.bpmn` | `reader.unknownProperty` (`UserTask.implementation`) | in ceiling, outside A2's tiers: a non-default standard property (A1's residue), ledger | `reader.unknownProperty` (`UserTask.implementation`) |
| Camunda | `testing/junit5/camunda-bpm-junit-assert/src/test/resources/testProcess.bpmn` | admitted | — | admitted |
| Camunda | `testing/junit5/camunda-bpm-junit-use-engine/src/test/resources/testProcess.bpmn` | admitted | — | admitted |
| Camunda | `usertask/task-camunda-forms/src/main/resources/invoiceApproval.bpmn` | admitted | — | `start.form` |
| Camunda | `usertask/task-form-embedded-bpmn-events/src/main/resources/invoicePayment.bpmn` | admitted | — | `start.form` |
| Camunda | `usertask/task-form-embedded-json-variables/src/main/resources/process.bpmn` | `expression.juel.method` | excluded: general JUEL methods and functions are deferred ([scope](CIB-SEVEN-COMPATIBILITY-SCOPE-PROPOSAL.md)) | `flow.condition.foreign` |
| Camunda | `usertask/task-form-embedded-react/src/main/resources/react-example.bpmn` | admitted | — | `flow.condition.foreign` |
| Camunda | `usertask/task-form-embedded/src/main/resources/loanApproval.bpmn` | admitted | — | `start.form` |
| Camunda | `wildfly/jackson-annotations/src/main/resources/waitingState.bpmn` | admitted | — | admitted |
| CIB | `clients/java/client/src/it/resources/failing-output-mapping-model.bpmn` | `mapping.parameter.script` | in ceiling: a script parameter value ([CIB-LIM-0085](CIB-BPMN-RELATION-REGISTER.md)), ledger | `source.reference` |
| CIB | `clients/java/qa/engine-variable-test/src/main/resources/my-workflow.bpmn` | `extension.retained:executionListener` | excluded: execution listeners are deferred ([scope](CIB-SEVEN-COMPATIBILITY-SCOPE-PROPOSAL.md)) | `extension.retained:executionListener`, `work.service.unboundImplementation` |
| CIB | `clients/java/qa/engine-variable-test/src/main/resources/workflow.bpmn` | `expression.juel.method` | excluded: general JUEL methods and functions are deferred ([scope](CIB-SEVEN-COMPATIBILITY-SCOPE-PROPOSAL.md)) | `flow.condition.foreign` |
| CIB | `distro/run/assembly/resources/dummyResource/dummy.bpmn` | admitted | — | admitted |
| CIB | `distro/run4/assembly/resources/dummyResource/dummy.bpmn` | admitted | — | admitted |
| CIB | `examples/invoice/src/main/resources/invoice.v1.bpmn` | `reader.unknownProperty` (`DataStore.isUnlimited`) | in ceiling, outside A2's tiers: a non-default standard property (A1's residue), ledger | `reader.unknownProperty` (`DataStore.isUnlimited`) |
| CIB | `examples/invoice/src/main/resources/invoice.v2.bpmn` | `reader.unknownProperty` (`DataStore.isUnlimited`) | in ceiling, outside A2's tiers: a non-default standard property (A1's residue), ledger | `reader.unknownProperty` (`DataStore.isUnlimited`) |
| CIB | `examples/invoice/src/main/resources/reviewInvoice.bpmn` | `expression.juel.function` | excluded: general JUEL methods and functions are deferred ([scope](CIB-SEVEN-COMPATIBILITY-SCOPE-PROPOSAL.md)) | `work.user.assignee` |
| CIB | `spring-boot-starter/starter-qa/integration-test-plugins/spin/spin-dataformat-json-jackson/src/main/resources/spin-java8-model.bpmn` | admitted | — | `source.reference` |
| CIB | `spring-boot-starter/starter-qa/integration-test-plugins/spin/spin-dataformat-json-jackson/src/main/resources/spin-model.bpmn` | admitted | — | `source.reference` |
| CIB | `webapps/assembly/src/main/runtime/develop/resources/pa1/obtain-schufa.bpmn` | admitted | — | `extension.retained:assignee` |
| CIB | `webapps/assembly/src/main/runtime/develop/resources/pa1/order-process.bpmn` | admitted | — | admitted |
| CIB | `webapps/assembly/src/main/runtime/develop/resources/pa1/process-with-exclusive-gateway.bpmn` | admitted | — | `flow.condition.foreign` |
| CIB | `webapps/assembly/src/main/runtime/develop/resources/pa1/process-with-sub-process.bpmn` | admitted | — | `multiInstance.cardinality` |
| CIB | `webapps/assembly/src/main/runtime/develop/resources/pa1/simple-external-task.bpmn` | admitted | — | `work.service.unboundImplementation` |
| CIB | `webapps/assembly/src/main/runtime/develop/resources/pa2/sorting-process.bpmn` | admitted | — | `extension.retained:assignee` |
| CIB | `webapps/assembly/src/main/runtime/develop/resources/pa2/two-parallel-call-activities-calling-different-process.bpmn` | `work.call.calledProcessMissing` | callees in another process application's resources: cross-deployment Calls ([#94](https://github.com/mbackschat/bpmn-lean-experiment/issues/94), H3) | `work.call.calledProcessMissing` |
| CIB | `webapps/assembly/src/main/runtime/develop/resources/pa2/two-parallel-call-activities-calling-same-process.bpmn` | `work.call.calledProcessMissing` | callee in another process application's resources: cross-deployment Calls (#94, H3) | `work.call.calledProcessMissing` |
| CIB | `webapps/assembly/src/main/runtime/develop/resources/pa2/user-task-identity-links.bpmn` | admitted | — | `extension.retained:assignee`, `extension.retained:candidateGroups`, `extension.retained:candidateUsers` |
| CIB | `webapps/assembly/src/main/runtime/develop/resources/pa2/user-task-without-a-name.bpmn` | admitted | — | admitted |
| CIB | `webapps/assembly/src/main/runtime/develop/resources/pa3/another-failing-process.bpmn` | `timer.date` | in ceiling: a `timeDate` written as a duration (`PT5M`, `PT1M`), which CIB reads as a period from now (`DueDateBusinessCalendar.java:44-51`); a `Timer.classifyDate` lexeme widening in A3, not A3's Date arm (shape audit, 2026-12-09) | `source.reference` |
| CIB | `webapps/assembly/src/main/runtime/develop/resources/pa3/brokenProcess.bpmn` | admitted | — | `source.reference` |
| CIB | `webapps/assembly/src/main/runtime/develop/resources/pa3/call-activity.bpmn` | `work.call.calledProcessMissing` | admitted when assembled with its directory's models; the engine refuses a Call across deployments (#94, H3) | `work.call.calledProcessMissing` |
| CIB | `webapps/assembly/src/main/runtime/develop/resources/pa3/calling-call-activity.bpmn` | `work.call.calledProcessMissing` | callee in another process application's resources: cross-deployment Calls (#94, H3) | `work.call.calledProcessMissing` |
| CIB | `webapps/assembly/src/main/runtime/develop/resources/pa3/change-variable-instance.bpmn` | admitted | — | `extension.retained:class`, `extension.retained:assignee`, `work.service.unboundImplementation` |
| CIB | `webapps/assembly/src/main/runtime/develop/resources/pa3/complex-process.bpmn` | `reader.unknownProperty` (`UserTask.implementation`) | in ceiling, outside A2's tiers: a non-default standard property (A1's residue), ledger | `reader.unknownProperty` (`UserTask.implementation`) |
| CIB | `webapps/assembly/src/main/runtime/develop/resources/pa3/Execution.bpmn` | admitted | — | `extension.retained:class`, `extension.retained:async`, `flow.concurrentInterference` |
| CIB | `webapps/assembly/src/main/runtime/develop/resources/pa3/failing-after-async-after.bpmn` | admitted | — | `source.reference` |
| CIB | `webapps/assembly/src/main/runtime/develop/resources/pa3/failing-error-message.bpmn` | admitted | — | `source.reference` |
| CIB | `webapps/assembly/src/main/runtime/develop/resources/pa3/failing-process.bpmn` | admitted | — | `extension.retained:class`, `extension.retained:async`, `extension.retained:expression`, `work.service.unboundImplementation` |
| CIB | `webapps/assembly/src/main/runtime/develop/resources/pa3/failing-subprocess.bpmn` | admitted | — | `extension.retained:expression`, `extension.retained:class`, `extension.retained:async`, `work.service.unboundImplementation` |
| CIB | `webapps/assembly/src/main/runtime/develop/resources/pa3/failing-timer-start-event.bpmn` | `timer.date` | in ceiling: a `timeDate` written as a duration (`PT5M`, `PT1M`), which CIB reads as a period from now (`DueDateBusinessCalendar.java:44-51`); a `Timer.classifyDate` lexeme widening in A3, not A3's Date arm (shape audit, 2026-12-09) | `profile.abnormalScopeEnd.withoutOutflow`, `extension.retained:class` |
| CIB | `webapps/assembly/src/main/runtime/develop/resources/pa3/forms.bpmn` | admitted | — | `extension.retained:formKey`, `extension.retained:assignee` |
| CIB | `webapps/assembly/src/main/runtime/develop/resources/pa3/fox-invoice_generated_forms.bpmn` | `reader.unknownProperty` (`DataStore.isUnlimited`) | in ceiling, outside A2's tiers: a non-default standard property (A1's residue), ledger | `source.reference` |
| CIB | `webapps/assembly/src/main/runtime/develop/resources/pa3/HelloTrackProcess.bpmn` | `extension.retained:executionListener` | excluded: execution listeners are deferred ([scope](CIB-SEVEN-COMPATIBILITY-SCOPE-PROPOSAL.md)) | `extension.retained:formKey`, `extension.retained:initiator`, `extension.retained:executionListener`, `extension.retained:assignee` |
| CIB | `webapps/assembly/src/main/runtime/develop/resources/pa3/invoice/invoice.bpmn` | `reader.unknownProperty` (`DataStore.isUnlimited`) | in ceiling, outside A2's tiers: a non-default standard property (A1's residue), ledger | `reader.unknownProperty` (`DataStore.isUnlimited`) |
| CIB | `webapps/assembly/src/main/runtime/develop/resources/pa3/multiple-failed-service-tasks.bpmn` | admitted | — | `extension.retained:class`, `extension.retained:async`, `work.service.unboundImplementation` |
| CIB | `webapps/assembly/src/main/runtime/develop/resources/pa4/process-with-deployment-form.bpmn` | admitted | — | `start.form` |
| CIB | `webapps/assembly/src/main/runtime/develop/resources/pa4/process-with-http-form.bpmn` | admitted | — | admitted |
| CIB | `webapps/assembly/src/main/runtime/develop/resources/pa4/process-with-invalid-form.bpmn` | admitted | — | admitted |
| CIB | `webapps/assembly/src/main/runtime/develop/resources/pa5/call-activities-with-references.bpmn` | `source.schema` | excluded: not valid against the BPMN XSD ([interchange admission](INTERCHANGE-ADMISSION-SPEC.md)) | `source.schema` |
| CIB | `webapps/assembly/src/main/runtime/develop/resources/pa5/failing-process.bpmn` | admitted | — | `extension.retained:class`, `extension.retained:async`, `extension.retained:expression`, `work.service.unboundImplementation` |
| CIB | `webapps/assembly/src/main/runtime/develop/resources/pa5/parallel-user-tasks.bpmn` | admitted | — | admitted |
| CIB | `webapps/frontend/ui/common/tests/resources/4-failed-service-tasks.bpmn` | `parser.warning` | model fault: the `camunda` prefix is undeclared | `parser.warning` |
| CIB | `webapps/frontend/ui/common/tests/resources/7-failed-service-tasks.bpmn` | `parser.warning` | model fault: the `camunda` prefix is undeclared | `parser.warning` |
| CIB | `webapps/frontend/ui/common/tests/resources/failed-external-task.bpmn` | admitted | — | `work.service.unboundImplementation` |
| CIB | `webapps/frontend/ui/common/tests/resources/failing-process.bpmn` | `work.script.language` | excluded: a script language other than JavaScript ([scope](CIB-SEVEN-COMPATIBILITY-SCOPE-PROPOSAL.md)) | `extension.retained:historyTimeToLive`, `extension.retained:async`, `work.script` |
| CIB | `webapps/frontend/ui/common/tests/resources/invoice-deployment-binding.bpmn` | `reader.unknownProperty` (`DataStore.isUnlimited`) | in ceiling, outside A2's tiers: a non-default standard property (A1's residue), ledger | `reader.unknownProperty` (`DataStore.isUnlimited`) |
| CIB | `webapps/frontend/ui/common/tests/resources/invoice-prevent.bpmn` | admitted | — | admitted |
| CIB | `webapps/frontend/ui/common/tests/resources/invoice.bpmn` | `reader.unknownProperty` (`DataStore.isUnlimited`) | in ceiling, outside A2's tiers: a non-default standard property (A1's residue), ledger | `reader.unknownProperty` (`DataStore.isUnlimited`) |
| CIB | `webapps/frontend/ui/common/tests/resources/mi-incident.bpmn` | admitted | — | `extension.retained:historyTimeToLive`, `extension.retained:async`, `extension.retained:expression`, `flow.concurrentInterference` |
| CIB | `webapps/frontend/ui/common/tests/resources/parallel-user-tasks.bpmn` | admitted | — | admitted |
| CIB | `webapps/frontend/ui/common/tests/resources/process-with-sub-process.bpmn` | `parser.warning` | model fault: the `camunda` prefix is undeclared | `parser.warning` |
| CIB | `webapps/frontend/ui/common/tests/resources/suspension-process.bpmn` | `work.call.calledProcessMissing` | model set: its callee `test` is in no census file | `source.reference` |
| CIB | `webapps/frontend/ui/common/tests/resources/user-tasks.bpmn` | admitted | — | `extension.retained:historyTimeToLive`, `extension.retained:candidateGroups` |
