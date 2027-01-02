# CIB Seven oracle runner

This Java 21 module executes selected scenarios against pinned CIB Seven releases and projects public engine observations into the project's canonical evidence format. It is calibration and compatibility infrastructure, not a reusable BPMN semantic kernel.

## What you can do

Run the retained CIB oracle cases, inspect bounded source-grounded probes, and explicitly replace content-bound evidence after review. The runner deploys exact BPMN resources, uses public engine services, reports diagnostics separately from canonical results, and removes scenario-owned engine state after each run.

Every Service and Send Task handler is the runner's one scripted effect, which answers each invocation with the scenario's own `effectResult` stimulus, so no handler name selects behavior. The engine resolves the built-in delegate tokens and every token the scenario's exact source overlay declares, and an effect wait publishes the descriptor of the overlay binding its task matches. The runner receives no scenario path, so it finds the overlay by digest beside the BPMN source only; an overlay kept only beside the scenario, a population whose definitions bind different overlays, and a task whose token no binding declares are harness failures, except a probe-protocol task, whose job CIB fails when it resolves the token (CIB-LIM-0051). A BPMN source that lies apart from the scenario's overlay, as the `business-public-delivery` fixtures do, links that overlay beside itself, and a guard (`scripts/cibseven-overlay-placement.test.ts`) holds every CIB-run scenario to the placement.

An external task (`camunda:type="external"`) has no handler and no job: the runner is its worker. Every open external task is an open effect wait under the descriptor the kernel gives its topic, and an `effectResult` locks that one task under a fixed worker id and reports it: `success` completes it with the outputs, and `businessFailure` calls `handleBpmnError` with the code, message and outputs. A `technicalFailure` of an external task is a harness failure, because CIB takes the worker's absolute retry count and the scenario form states none.

A Service or Send Task wait is numbered by arrival, as the kernel counts an occurrence when its token arrives, though CIB begins the activity only when the runner releases its `asyncBefore` job: the wait's activation is one more than the number of jobs of that job definition CIB created in the Process instance with a smaller id. The engine runs under the history level `audit+jobLog` (CIB-CFG-0001), audit plus the job log, so the creation of every job is recorded, one that a single command created and removed again included. CIB draws job ids from a counting generator when it inserts the job, so a smaller id arrived earlier (`CibSevenOccurrences#pendingActivation`).

Any other asynchronous continuation the kernel stands as a job of its own is published as that job's wait, `role: job`, numbered by the same rank among its element's continuation jobs, `asyncBefore` and `asyncAfter` alike; a `timerFire` runs it once, and a failing run commits with the job's retries one lower until its incident opens (CIB-OP-0008). A Multi-Instance instance's `asyncBefore` job at the inner activity, on a loop that hosts no effect (R-01), is published on the instance's own identity with phase `instance`, numbered by the instance's place in item order (`loopCounter + 1`), and the activity instance its run begins keeps that number; a body entered more than once is a harness failure (PC-MI-11). An instance's `asyncAfter` job at the inner activity (R-04) is published as the element's job wait with phase `instanceAfter`, ranked among the element's `async-after` jobs at the inner activity and its body's jobs at `<id>#multiInstanceBody`. The job of a mark the kernel crosses inside the input, a looping Script Task's instance mark among them, runs inside the command that left it, unauthenticated and in creation order, and a failed release is a harness failure (CIB-LIM-0139).

A `cancelInstance` deletes exactly the instance it names, the root or a called one, as CIB's REST interface does when a request sets no option: `deleteProcessInstance(id, reason, false, true)`. The scenario states `externallyTerminated: true`; a skip option or another value of the flag is a harness failure. An identity no running instance has is `rejected`. The job with which CIB hands an asynchronously thrown Signal to a catch is published as the receiving instance's job wait at that catch with phase `delivery`, and a `timerFire` runs it (CIB-EXT-0073).

The same JSON-lines boundary also runs population scenarios (`kind: populationScenario`): several deployments at logical times, instance steps and population commands, answered with a `cibSevenPopulationResult` that keeps the kernel's population result within CIB's observation boundary.

A population run names every root instance by the identity the scenario gives it or the [population semantics](../../docs/kernel/semantics/POPULATION-SEMANTICS-SPEC.md) derive for it; an instance it cannot name fails the run as a harness failure rather than being observed under a guessed identity. Runner limitations of that mapping:

- CIB records no link from an instance a thrown Signal started to the throw, so the emitter is the one throw of that Signal the step began; a step with several throws of it, or a broadcast whose receiver rethrows the broadcast's own Signal, cannot be named.
- An emitter's activation is its position in CIB's occurrence order, which does not cover a throw inside concurrent Multi-Instance instances, and an emitter in a called instance that ended inside the step has no public identifier left.
- A publication carrying a definition selector outside start-only mode has no CIB form (CIB-INT-0032).

## Quick start

Run the complete pinned oracle gate:

```sh
./scripts/test-cibseven-oracle.sh
```

The script uses Java 21 and the repository Maven wrapper. `BPMN_JAVA_HOME`, `BPMN_MAVEN_SETTINGS`, and `BPMN_MAVEN_REPO_LOCAL` override the Java installation, Maven settings, and isolated artifact cache.

Ordinary verification never rewrites retained evidence. Use `./scripts/pnpm.sh run replace:cib-evidence` only for the explicit verifier-checked replacement operation; the hosted Verify workflow runs it as parallel shards (`--shard <i>/<n>`) when dispatched with `replace_cib_evidence`. A scenario CIB cannot answer is declared in [`cib-declared-harness-failures.ts`](../../scripts/cib-declared-harness-failures.ts) with its register entry, protocol rule or resource bound; the replacement still runs it and fails when a declared scenario is answered or fails another way, or an undeclared one fails.

To probe one scenario without the full gate or any evidence write, run `./scripts/pnpm.sh run probe:cibseven --out <directory outside the repository> [--effect-schedule <schedule>] <scenario.json>`, or `node scripts/probe-cibseven-scenario.ts` with the same arguments. It builds the same Maven invocation and kill deadline as the replacement, runs a preparing call and then the one scenario, and leaves the bridge's result lines, `probe-answer.json` and `probe.log` in the directory; it exits 0 when CIB answered the scenario, 2 on a usage refusal and 3 on a harness failure (deadline, heap, Maven). Run it locally one at a time, under a timeout.

## Learn more

- [Source map](SOURCE-MAP.md) maps the runner, projectors, protocols, probes, and replacement tool to their source owners.
- [CIB Seven BPMN relation register](../../docs/CIB-BPMN-RELATION-REGISTER.md) owns every selected compatibility relationship and candidate deviation.
- [Reference instrumentation policy](../../docs/REFERENCE-INSTRUMENTATION-POLICY.md) owns the boundary between public observation, diagnostics, and experimental instrumentation.
- The [engineering rules](../../docs/kernel/ENGINEERING-POLICY.md#contracts-and-evidence) own oracle, evidence-replacement, and differential gates.
- The [kernel status map](../../docs/kernel/KERNEL-STATUS-MAP.md#assurance-and-adoption) records current CIB evidence coverage.
