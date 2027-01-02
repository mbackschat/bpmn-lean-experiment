# BPMN source reader

`@bpmn-lean/bpmn-source` reads untrusted BPMN 2.0.2 XML and emits the kernel IL that the Lean and TypeScript kernels execute. It preserves the exact source identity, bounds the input, and keeps `bpmn-moddle` and raw parser objects inside the package. The reader chooses no semantics and never branches on a profile: it refuses only what it cannot read faithfully, and every semantic refusal belongs to the kernel's admission (see the [admission semantics](../../docs/kernel/semantics/ADMISSION-SEMANTICS-SPEC.md)).

## What you can do

Read exact BPMN bytes into a kernel program, or receive one stable refusal code with the element and evidence that caused it:

```ts
import { kernelProfileOptions, readKernelProgram } from "@bpmn-lean/bpmn-source";

const read = await readKernelProgram(
  {
    bytes,
    expectedSha256: undefined,
    overlay: null,
    profile: "bpmn-2.0.2",
    limits: { maxBytes: 1024 * 1024 },
  },
  kernelProfileOptions(["CIB-EXT-0005"]),
);

if (read.kind === "refused") {
  throw new Error(`${read.code} at ${read.element ?? "source"}: ${read.evidence}`);
}
// read.program is the kernel IL as JSON.
```

- `readKernelProgram(source, options)` returns `{ kind: "read", program, notices, historyTimeToLive, refusedTimesToLive }` or `{ kind: "refused", code, element, evidence }`. A refusal in a DMN file has no `element`; its evidence names the file, the decision and the rule. `historyTimeToLive` is what the root process says of [the days that its history is kept](../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-ext-0081--product-2-reads-the-days-of-history-that-a-process-names): days, none, or a text that is no number of days. The program does not hold it. If it is such a text, `reader.historyDaysNotUnderstood` names the root process, its `detail` the value in quotes, since it can be empty. An attribute of this local name in a namespace that the profile does not read is such a text too, whatever it says, unless the process also has one that is read; `reader.historyDaysNameNotRead` then has the attribute with its value as `detail`. `reader.historyDaysOfOtherProcess` names the root process once where other executable processes of the file state another number of days or a text that is none, its `detail` the first three of them with their values and how many more there are. `refusedTimesToLive` holds, as `{ file, evidence }`, the decision and the value of each file for a `camunda:historyTimeToLive` in a DMN file that CIB refuses: the program holds one fact without an element for them all, which admission judges. `notices` is always present, empty when there is none; each `{ code, element, detail }` names something accepted that the program does not carry (`ReaderNotice`), and refuses nothing. `reader.valueListIgnored` names a Business Rule Task whose decision states lists of allowed values, which CIB does not check, its `detail` the first input or output with one ([CIB-LIM-0216](../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-lim-0216--cib-evaluates-a-decision-table-without-its-lists-of-allowed-values-and-its-default-output)). `reader.outputCollectionIgnored` names a repeated Activity whose loop has a `loopDataOutputRef` where the profile fills no such list, its `detail` the list, and `reader.ignoredCollectionNamed` follows it for each step of the same process, a boundary Event by itself, whose expressions, data associations, script or called decision name that list, whether it reads or fills it ([CIB-LIM-0001](../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-lim-0001-standard-sequential-multi-instance-output-aggregation-is-absent)). `reader.retryCycleIgnored` names a Manual Task that states a `camunda:failedJobRetryTimeCycle`, or whose loop does, which CIB does not read, its `detail` the text of the first one ([CIB-LIM-0219](../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-lim-0219--cib-reads-no-retry-cycle-at-a-manual-task)). `reader.retryCycleNotAsynchronous` names any other task whose own cycle, or whose loop's, stands without an asynchronous mark beside it, and `reader.retryCycleNotInside` such a Sub-Process, Transaction or Call Activity, where a mark would not make it count for the steps inside; it counts neither in CIB nor here ([CIB-EXT-0013](../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-ext-0013-failed-job-service-task-incident-and-retry)). `reader.retryCycleOwnJobOnly` names an asynchronous Sub-Process or Transaction with a cycle in which a step can fail by itself that has no `asyncBefore`, neither its own nor one of a Sub-Process between the two, and is no external task, and every asynchronous Call Activity with one: before the next wait and the next asynchronous continuation CIB counts such a failure by that cycle, and here the step's own counts ([CIB-EXT-0049](../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-ext-0049--a-technical-failure-of-an-effect-without-a-job-boundary-opens-the-incident-cibs-asynchronous-case-opens)). Every other names one ignored data arrow drawn at an Activity, its `element` the Activity and its `detail` the item at the arrow's far end: into a User Task (`reader.dataArrowIgnored`, [CIB-LIM-0202](../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-lim-0202--a-data-arrow-drawn-into-a-user-task-is-ignored-and-its-property-makes-the-task-a-scope)), into another Activity (`reader.inputArrowIgnored`, [CIB-LIM-0204](../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-lim-0204--a-data-arrow-drawn-into-any-other-activity-is-ignored-together-with-its-property)) and out of one (`reader.outputArrowIgnored`, [CIB-LIM-0203](../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-lim-0203--a-data-arrow-drawn-out-of-an-activity-is-ignored-and-nothing-is-written-to-its-target)). The program carries the source SHA-256, the profile and the root process's `camunda:versionTag` as identity data only; assembly stamps that tag on a copy of the root another deployment's program carries.
- `assembleProgram(deployments, deploymentId)` gives one deployment of a population the program it runs: its own read program plus a renamed, stamped copy of every other deployment's process its Calls name, transitively ([`assembly.ts`](src/kernel-reader/assembly.ts), PC-SCOPE-03). It is mechanical; the kernel's population numbers versions and decides which copies a Call may bind.
- `programWithCalled(own, as, called)` gives the same program as an engine registers it ([`called-versions.ts`](src/kernel-reader/called-versions.ts)): stamped with the number and versions it takes, with only the newest registered process of each key its `openCalls` name and what those already carry. Where a Call cannot be bound it names the Call and an `UnboundCause` instead, among them a called process registered under other profile options.
- `kernelProfileOptions(relations)` derives the kernel's profile options from the selected [CIB relation identifiers](../../docs/CIB-BPMN-RELATION-REGISTER.md), never from a profile name; `defaultKernelProfileOptions` is the standards reading with no relation selected.
- `ReadRefusalCode` enumerates the reader's refusals: source limits and identity (`source.*`), parser failures and warnings (`parser.*`), and unknown or unrepresentable source shapes (`reader.*`).
- `declaredSourceEncoding(bytes)` reports the encoding an XML declaration names; the reader accepts only UTF-8.

The reader is organized one module per mechanism under [`src/kernel-reader/`](src/kernel-reader/index.ts) (flow, work, events, scopes, data, Multi-Instance, compensation), matching the kernel's feature split described in the [kernel architecture](../../docs/kernel/ARCHITECTURE-SPEC.md#modules-and-build-shape). The kernel IL itself is specified in the [IL specification](../../docs/kernel/IL-SPEC.md).

The package also hosts an optional pinned MIWG observation lane ([`calibration/miwg-observation.ts`](calibration/miwg-observation.ts), `./scripts/pnpm.sh run test:miwg`) for source-interchange research. External MIWG files remain outside the repository, and interchange import establishes no execution conformance.

## Quick start

Run the focused reader tests, including one refusal test per `ReadRefusalCode`:

```sh
./scripts/pnpm.sh run test:bpmn-source
```

## Learn more

- [BPMN XML ingestion decision](../../docs/BPMN-XML-INGESTION-DECISION.md) owns the trust, parser and source-preservation boundary.
- [Interchange admission specification](../../docs/INTERCHANGE-ADMISSION-SPEC.md) and [preserve-only admission specification](../../docs/PRESERVE-ONLY-ADMISSION-SPEC.md) own what the reader preserves without executing.
- [Kernel IL specification](../../docs/kernel/IL-SPEC.md) owns the program shape the reader emits.
