# The order of an element's asyncAfter jobs over several flows

Answer-free witnesses for the order in which CIB creates the `asyncAfter` jobs of an element that leaves by two outgoing flows at once, which the job counter's activation numbers follow ([`CibSevenOccurrences.jobActivation`](../../../runners/cibseven/src/main/java/org/bpmnlean/cibseven/CibSevenOccurrences.java)), under the asynchronous-continuation row [PC-AUTO-03](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list). CIB takes the outgoing flows in reversed order (`PvmAtomicOperationTransitionDestroyScope`), and each take queues its asynchronous operation at the head of the command's invocation queue (`CommandInvocationContext.performOperation`), so the job order may depend on whether the element leaves inside an executing operation chain or at the top of a command that resumes a wait. The [two-flow Task](../continuation-job-failure/after-two-flows.scenario.json) leaves inside the start's chain; these elements leave when a command resumes their wait. The schedules carry no expected state and no expected key; the retained CIB evidence is the answer. The models are project-authored MIT source under the `cibseven-2.2.0` profile with no source overlay.

## Models and schedules

| Schedule | Case it exercises |
|---|---|
| [user-task-plain](user-task-plain.scenario.json) | A User Task *Split* with `asyncAfter` and flows `Flow_A` then `Flow_B`, completed by command, then the element's jobs run under activations 1 and 2. Model: [user-task-plain](user-task-plain.bpmn). |
| [user-task-scope](user-task-scope.scenario.json) | The same User Task made a scope by a non-interrupting Timer boundary that never fires. Model: [user-task-scope](user-task-scope.bpmn). |
| [receive-task-plain](receive-task-plain.scenario.json) | A Receive Task *Split* resumed by its Message. Model: [receive-task-plain](receive-task-plain.bpmn). |

## Notes for target runners

- Each job's flow is read from the transition CIB stores on it, so the open waits after the resuming command show which flow each activation names.
- CIB's answer decides whether activation 1 names `Flow_A` or `Flow_B`; the schedules encode neither.
