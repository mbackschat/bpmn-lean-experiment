# BPM platform web application

This is the browser application for the BPM platform. It is a static React app that talks only to the platform's public HTTP API.

## What you can do

- **Definitions:** upload BPMN XML, review admission diagnostics, read once what a deployed model holds that does not execute, inspect versions, start an exact version using the form above its diagram, view or download the diagram, expand Triggers, and publish a target-free correlated Message with distinct unique, zero-match, ambiguous, capacity, and infrastructure outcomes, or see that the engine's Message correlation is unavailable.
- **Work:** find priority-ordered tasks visible to the current actor, claim one, complete either its legacy typed field or its exact-catalog-bound structured form, choose among declared resolution actions, and inspect its Process context. An unclaimed task exposes Claim but cannot enter the completion flow.
- **Operations:** search labelled Process-instance cards with readable showcase names and optional Technical details, inspect committed execution history and the current open waits on the diagram, view conditional MUE Preview Alpha samples, Timer firings and terminal output, review and download the independently ordered operator audit for one confirmed instance, retry or cancel incidents, review your task activity and operator actions together in Action history, and view Process metrics with exact process/version selection and a link back to Definitions.
- **About:** browse collapsible BPMN families with counts and Expand all / Collapse all, and inspect the exact build version, all currently registered executable BPMN element variants and their separately classified CIB Seven evidence, and the exact seven MUE Preview Beta checkpoint boundaries with their Product 2 surfaces and remaining limits.

The About destination keeps two denominators separate. Its executable-capability family tables are built from the same canonical capability catalog that the retained-model guard checks against registered pipeline XML. Its MUE Preview Beta checkpoint group is built from a separate immutable seven-checkpoint catalog and distinguishes production journeys, registered executable capabilities, generated evidence, and reviewed checkpoints with no Product 2 executable surface. Beta is not full MUE closure or BPMN conformance. The UI never receives Temporal Workflow IDs, Run IDs, Task Queues, Event History, or private engine locators. Diagrams are presentation only and never decide whether a model is executable.

Definitions and instance details link to the exact source/profile-matched **Process description**. Guided examples explain automatic participation before Start, open their confirmed instance directly, and show published completion feedback with access to History. Description visits preserve the Start receipt through browser Back.

The production bundle loads the list of Work with its claims first. Definitions, Operations, About, their workspace-only HTTP clients, and the page of one task load at navigation or task-selection boundaries. The structured form loads with a structured task detail, while the bpmn-js viewer runtime and styles load only when a Diagram surface mounts. The production-bundle guard measures the complete default Work static-import graph, keeps it below 500 kB, and rejects an eager bpmn-js runtime.

Navigation uses TanStack Router hash URLs, for example `/#/definitions?process=Process_UserTaskMetadata&version=1&tab=start` and `/#/operations?tab=audit`. Copy the current browser address to share an exact selection; reload and Back/Forward restore the view after public API resolution. One application QueryClient owns shared server state. Feature components retain drafts and exact uncertain operations in memory; URLs never contain form values or commands. See [navigation and state ownership](../../../docs/BPM-PLATFORM-INFORMATION-ARCHITECTURE-SPEC.md) for the contract.

## Run locally

Bring Temporal, the engine Worker and the server up with [the quick start](../server/README.md#quick-start), whose step 1 also builds the packages that these pages need. The server then shows the pages as they were built. After a new build, start the server again. To see a change at once, start the web development server beside the three, in the root directory of the checkout, and open the address it prints:

```sh
./scripts/pnpm.sh --filter @bpmn-lean/platform-web exec vite --host 127.0.0.1
```

The development server proxies `/api` to `http://127.0.0.1:3000`. Set `PLATFORM_API_ORIGIN` only when an isolated local harness needs a different API origin.

## Review recorded actions

Open **Operations → Action history** after claiming, releasing or completing a task. Your task actions appear beside the operator actions available to Operations users. Filter by activity type or exact process-instance ID, refresh after new activity, and use each list’s Load more control for older pages: each list begins with what was recorded last. **View process** opens that instance’s complete Operator history. The lists have independent recording order and visibility; this is not a combined timeline or a record of every engine operation. Existing `/#/operations?tab=audit` links still work.

## Test locally

Run the web package tests:

```sh
./scripts/pnpm.sh run test:platform-web
```

Run the production-built headless-Chromium functional journeys at 1280 and 1600 pixels:

```sh
./scripts/pnpm.sh run test:ui-quality
```

Run the complete MUE Preview Beta acceptance only after its constituent Alpha and Message-correlation journeys are ready to execute against real Temporal:

```sh
./scripts/pnpm.sh run test:release:mue-preview-beta
```

Before pushing a UI-facing commit, run the exact local GitHub entry point described by the [three-level verification policy](../../../docs/kernel/ENGINEERING-POLICY.md).

## Learn more

- [Source map](SOURCE-MAP.md) maps features to their main source owners.
- [BPM platform browser walkthrough](../../../docs/BPM-PLATFORM-BROWSER-WALKTHROUGH.md) is the maintained guided product journey.
- [Structured Human Work specification](../../../docs/BPM-PLATFORM-STRUCTURED-HUMAN-WORK-SPEC.md) owns the implemented M6 form and action boundary.
- [UI design specification](../../../docs/BPM-PLATFORM-UI-DESIGN-SPEC.md) owns interaction, accessibility, responsive behavior, and browser evidence.
- [Architecture](../../../docs/ARCHITECTURE.md#user-interface) owns package boundaries.

## bpmn-js license

The bundled viewer keeps the required bpmn.io watermark visible and unmodified. See the included [bpmn-js license](public/third-party/bpmn-js.LICENSE.txt). The application uses bpmn-js for viewing and overlays, not for engine admission or BPMN semantics.
