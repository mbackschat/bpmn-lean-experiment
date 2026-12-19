# CIB Seven 2.2.0 cumulative profile

The [profile artifact](profile.json) is the CIB Seven 2.2.0 compatibility profile: the union of every retired per-variant profile's relationships plus `CIB-INT-0007`, without `CIB-EXT-0020`. The kernel's behaviour options derive from those relationship identifiers alone (`kernelProfileOptions` in the [kernel reader](../../packages/bpmn-source/src/kernel-reader/wire.ts)), so this profile selects the CIB reading wherever a [register](../../docs/CIB-BPMN-RELATION-REGISTER.md) relationship names a non-default option and the standards reading everywhere else.

| Kernel option | Value | Selected by |
|---|---|---|
| `submission` | `installsVariables` | `CIB-EXT-0005`, `CIB-EXT-0010` |
| `undeclaredWrite` | `atInstanceRoot` | `CIB-EXT-0005`, `CIB-EXT-0007`, `CIB-EXT-0009`, `CIB-EXT-0020` |
| `errorPathOutputs` | `mapped` | `CIB-EXT-0004`, `CIB-EXT-0009`, `CIB-EXT-0016` |
| `raisedCallOutputs` | `atCalledRoot` | `CIB-EXT-0034` |
| `technicalFailure` | `incident` | `CIB-EXT-0013`, `CIB-OP-0008`, `CIB-CFG-0008` |
| `incidentProcessCancellation` | `true` | `CIB-OP-0009` |
| `abnormalScopeEnd` | `completesNormally` | `CIB-INT-0007` |
| `interruptedScopeEnd` | `completed` | `CIB-INT-0007` |
| `unhandledError` | `endsThrowingPath` | `CIB-INT-0013` |
| `rootOutputsRerun` | `rollsBack` | `CIB-LIM-0006` |
| `compensationHandlerFailure` | `propagatesFromHandler` | `CIB-INT-0038` |
| `implicitCompensation` | `everySubProcess` | `CIB-INT-0036` |
| `cancelledInstanceCompensation` | `compensable` | `CIB-INT-0048` |
| `errorCatchVariables` | `eventScope` | `CIB-EXT-0028` |
| `multiInstanceBinding` | `loopReferences` | `CIB-INT-0014` |
| `multiInstanceFinalBody` | `modeSpecific` | `CIB-INT-0009` |
| `multiInstanceOutputs` | `none` | `CIB-LIM-0001` |
| `multiInstanceCounters` | `cibLocals` | `CIB-INT-0018` |
| `multiInstanceInputFailure` | `rollback` | `CIB-INT-0019` |
| `multiInstanceCount` | `javaInt` | `CIB-EXT-0033` |
| `multiInstanceCollection` | `sequentialReread` | `CIB-INT-0043`, `CIB-LIM-0054` |
| `localValues` | `activityLocals` | `CIB-EXT-0015` |
| `outputContext` | `activityScope` | `CIB-EXT-0031` |
| `conditionOrder` | `beforeOutputs` | `CIB-INT-0011` |
| `evaluator` | `juel` | `CIB-CFG-0011`, `CIB-EXT-0030` |
| `businessRuleTask` | `decisionTable` | `CIB-EXT-0032` |
| `scriptTask` | `javascript` | `CIB-EXT-0048` |
| `configuredTask` | `refused` | `CIB-LIM-0011` |
| `inclusiveJoinReach` | `outgoingOnly` | `CIB-INT-0020` |
| `branchSchedule` | `declarationDepthFirst` | `CIB-OP-0016` |
| `conditionalRetrigger` | `eachWrite` | `CIB-EXT-0035` |
| `conditionalStart` | `submittedContext` | `CIB-EXT-0044` |
| `calledElementResolution` | `cibKey` | `CIB-EXT-0045` |
| `compensationReferenceScope` | `eventSubProcessParent` | `CIB-EXT-0047` |
| `messageThrowForms` | `cibForms` | `CIB-EXT-0039`, `CIB-INT-0027` |
| `malformedTimer` | `rollsBackArming` | `CIB-EXT-0036` |
| `messageNames` | `addresses` | `CIB-LIM-0022` |
| `messageCorrelation` | `apiCriteria` | `CIB-EXT-0025` |
| `deliveryVariables` | `installs` | `CIB-EXT-0025` |
| `scopeStart` | `required` | `CIB-LIM-0024` |
| `signalNames` | `addresses` | `CIB-INT-0028` |
| `signalPayload` | `variables` | `CIB-EXT-0040`, `CIB-EXT-0043` |
| `signalDelivery` | `occurrenceTargeted` | `CIB-EXT-0042` |
| `transactionMethods` | `compatibilityAsCompensate` | `CIB-INT-0039` |
| `calledBusinessKey` | `evaluated` | `CIB-EXT-0059` |
| `startForm` | `initialMetadata` | `CIB-EXT-0060` |
| `implementationKeys` | `opaque` | `CIB-EXT-0061` |
| `initiator` | `installsActor` | `CIB-EXT-0062` |
| `structuredParameters` | `built` | `CIB-EXT-0063` |
| `taskOperations` | `taskService` | `CIB-INT-0099`, `CIB-EXT-0065` |
| `taskDescription` | `published` | `CIB-EXT-0050` |
| `deploymentErrors` | `cibDeployment` | `CIB-LIM-0075` |
| `soleConditionalOutflow` | `evaluated` | `CIB-EXT-0053` |
| `startOutflow` | `endsPath` | `CIB-EXT-0054` |
| `levelEnd` | `implicit` | `CIB-EXT-0055` |
| `linkCatchInflow` | `passesOn` | `CIB-EXT-0056` |
| `gatewayFlows` | `passThrough` | `CIB-EXT-0057` |
| `inertExtensions` | `historyTimeToLive`, `isStartableInTasklist` and the Modeler's `executionPlatform` and its version on every element type, and `camunda:properties` and every other Camunda attribute of CIB's read map on the element types CIB never reads it on; a User Task's BPMN `implementation`; an Operation's `errorRef` | `CIB-AGR-0034` to `CIB-AGR-0038`, `CIB-LIM-0097`, `CIB-LIM-0120` |

Every other option keeps the standards reading, including `scopeChainSubmissionBytes`, and the relationships the profile lists without an option row are provenance. A relationship whose option is mutually exclusive with one above is a decision point for a second cumulative profile, not a switch inside this one: the [scope-chain profile](../cibseven-2.2.0-scope-chain/README.md) is the first, because `CIB-EXT-0020` restricts User Task submissions that `CIB-EXT-0005` installs at the root.

Five CIB behaviours inside this profile's admitted surface are knowingly not imitated, so a run there differs from CIB's:

- **A local result beside another path** (`CIB-LIM-0099`, owner `PC-DATA-06`). `localValues = activityLocals` keeps an effect result value no output mapping consumes where CIB does: in an Activity's own frame, which ends with it, or, for a task CIB makes no scope, in the enclosing scope. While another path is live in that scope, CIB keeps the value on the path's own execution, and the kernel refuses the result (`local-variable-beside-path`).

- **Java exception-class codes** (`CIB-EXT-0029`, unselected). CIB lets an Error code name a Java exception class that a technical failure then matches; the kernel catches only business failures by code, so such a technical failure becomes an incident instead of taking the boundary.
- **A parked Inclusive join without a new arrival** (`CIB-DEV-0002`, candidate deviation). CIB re-examines a waiting join only when another execution arrives, so the instance stalls when the last blocking path ends elsewhere; the kernel fires the join as soon as BPMN 2.0.2 Table 13.3's condition holds, under every profile.
- **Intermediate Sub-Processes on the error path** (`CIB-EXT-0016`). When an Error is caught by a boundary of an ancestor more than one level out, CIB runs the output parameters of every Sub-Process it destroys between the thrower and the catching host; the kernel writes only the thrower's and the interrupted host's.
- **A synchronous effect's technical failure** (`CIB-EXT-0049`). CIB rolls back the command that reaches a Service Task, Send Task, bound Message throw or Script Task without `asyncBefore` when its work fails; the kernel has committed that command before the effect runs and opens the incident CIB opens for the asynchronous case.

[BPMN 2.0.2](../../docs/BPMN-CONFORMANCE-TARGET.md) stays the normative authority for the meaning the options do not change. The profile's clause and table references are the union of those every retired profile cited.

The oracle is the pinned CIB Seven 2.2.0 revision recorded in the profile, and its environment is the common base plus `createIncidentOnFailedJobEnabled`, which the incident scenarios need, and `enableExceptionsAfterUnhandledBpmnError = false`, pinned at CIB's default because `unhandledError` depends on it (`CIB-CFG-0010`). Retained CIB evidence binds the exact bytes of this file, so a change here regenerates it on the hosted lane. The scope-chain profile claims no oracle, since no retained evidence binds it.

The [BPMN 2.0.2 standards profile](../bpmn-2.0.2/README.md) takes the scenarios whose results need no CIB option. The two CIB Seven 2.0.0 profiles retired into this one, and their evidence is regenerated on 2.2.0.

The 52 per-variant profiles that preceded this one and the standards profile retired at the profile consolidation (#42); they remain in Git history at the parent of the consolidation commit.
