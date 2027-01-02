# BPM platform proposal

## Status

Lifecycle: owner-approved
Review: approved-with-required-edits

## Current boundary

Owner-approved on 2026-08-07; M1 through M6 are closed, while the broader phase-one contract remains incomplete. It is the accepted phase-one contract for product 2 of [the product division](PROJECT-DESIGN.md#product-division): an MIT-licensed BPM platform on Temporal, built in this repository on top of the BPMN execution engine. Definitions, starts, current Work, Operations, semantic History and Diagram, metrics, operator audit, and bounded structured Human Work now exist as separately maintained specifications. Identity-provider integration, broader mining, production packaging, and later product capabilities remain incomplete, so this document remains a proposal; [DOC-DISCIPLINE.md](kernel/ENGINEERING-POLICY.md#documentation) reserves `-SPEC` for a fully implemented contract. The independent cold proposal review returned `approve-with-required-edits`; all findings are closed and audited, as [the receipt](#independent-cold-review-receipt) records.

Sequencing belongs to [PLAN.md](PLAN.md), durable product and semantic boundaries to [PROJECT-DESIGN.md](PROJECT-DESIGN.md), concrete implementation architecture to [ARCHITECTURE.md](ARCHITECTURE.md), the exact implemented boundary to the [`implementation-status-owner:BPM-PLATFORM`](BPM-PLATFORM-IMPLEMENTATION-MAP.md), and the stack evidence to [the platform stack research](research/BPM-PLATFORM-STACK-RESEARCH.md). The [competitive platform-scope research](research/BPM-PLATFORM-COMPETITIVE-SCOPE-RESEARCH.md) records a broader growth horizon and does not expand this proposal's first-product contract.

## Product question

What is the smallest complete BPM platform that makes the engine usable by someone who is not us, without acquiring any authority over BPMN meaning?

Two failure modes bound the answer. A platform that reconstructs semantic facts the engine did not publish silently becomes a second, unverified semantic authority, and the Lean assurance underneath stops transferring. A platform that exposes only what our own screens happen to need is not adoptable, because the first external consumer discovers the gap after committing.

## Scope

The platform provides deployment and versioning of BPMN definitions, a task list and task interaction surface, an operations and monitoring console, incident handling, execution history, process mining views, identity, persistence, and one public HTTP API over all of it. It hosts the JUEL evaluator as an Activity Worker when the deferred CIB compatibility lane opens.

It is a product, not a demonstration. Its acceptance gates are showcase milestones rather than a separate artifact, recorded in [the showcase milestone ladder](SHOWCASE-MILESTONE-LADDER-DECISION.md#showcase-milestone-ladder).

## What the platform owns, and what it must not

| Owns | Must not own |
|---|---|
| The engine boundary adapter | Any BPMN meaning, transition, or semantic rule |
| Projection of committed transition records into read models | Any admission decision; it delegates to the engine compiler and reports the result |
| Deployment store, version ordinals, and the admission gateway | Construction of any occurrence identity |
| The BPM domain meaning of a task row, an incident, and an operator action | Any semantic fact the engine did not publish |
| Identity, authorization, persistence, and the public API | The pinned JUEL grammar or evaluator semantics, which remain the engine's consuming rule |
| The user and operator surfaces, and the component kit behind them | A second representation of Process state that could disagree with the engine |

## The engine boundary

[PROJECT-DESIGN.md](PROJECT-DESIGN.md#what-the-platform-may-consume) owns the permitted consumption surface, the two rules that make the assurance claim transferable, the hosting responsibilities that are not consumption, and the guards that must hold them. This proposal does not restate them and **adds no consumption operation**.

What follows for this proposal: every surface below is built from those four operations alone. Two engine prerequisites were originally recorded here rather than designed around; both have since closed under their own governed specifications:

| # | Requirement | Current owner |
|---|---|---|
| E1 | A committed per-transition record in the public contract | Implemented by the [committed execution publication specification](kernel/semantics/PUBLICATION-AND-OBSERVATION-SEMANTICS-SPEC.md) |
| E2 | A profile admission capability for User Task assignment and form metadata, and a public projection carrying it | Implemented by the [User Task assignment and form metadata specification](kernel/semantics/WORK-SEMANTICS-SPEC.md) |

The original E2 finding prevented Product 2 from inventing assignment or form facts. Its implemented successor publishes only profile-admitted passive metadata, and the platform still treats assignment as authorization policy rather than an engine completion precondition.

The consumption surface is exercised today: the [engine API](../packages/engine-api/src/index.ts) offers Product 2 compilation, starts (direct, Message, planned Timer-start Schedules and each version's own timer), observation of committed state and publication, and commands (human work, incident operations and Message publication), and the showcase [interaction driver](../showcase/mue-preview-alpha/src/host-interactions.ts) answers published waits with ordinary command and delivery Updates. That is why this proposal treats the four kinds as sufficient for interaction; the history they first lacked is the committed publication of E1. The deleted engine runner's driver, which used the same four kinds, is kept as a [historical record](RUNNABLE-TEMPORAL-MVP-SPEC.md#interaction-driver).

## API-first architecture

Each surface is a service plus a public HTTP API plus a React client. [PROJECT-DESIGN.md](PROJECT-DESIGN.md#what-the-platform-may-consume) owns the rule that the UI consumes only that public API and its evidential rationale; this proposal applies it rather than restating it.

```text
engine packages                     (product 1, published contract)
        ↑ four operations
platform services                   deployment, projection, tasklist, operations, identity
        ↑ in-process
platform API                        the public HTTP surface
        ↑ HTTP only
platform UI                         React SPA
```

A consequence worth stating: the UI is optional. An adopter may run the services and API without it, which is the shape product 3 adopts.

## Surfaces and their functional scope

The capability set is derived from what a BPM platform must have, using CIB Seven's product surface as a **functional** reference only. No CIB screen, interaction pattern, or line of code is derived, so no provenance record arises from it.

### Deployment and definitions

Accept a BPMN file, run engine compilation against a selected profile, and report acceptance or rejection with the offending element identity and reason. Store accepted definitions content-addressed by the SHA-256 the engine compiler already computes, with a version ordinal per BPMN process identifier. List definitions and versions, and render each definition's diagram.

Every started instance pins the exact source digest, so definition version pinning follows from the existing byte-exact identity rather than needing a separate mechanism.

### Task list

Task rows across all instances, filtered and sorted, from the engine's published open User Tasks. Claim and release. Completion submits the engine's exact content-bound completion command.

Assignment metadata is implemented as **projected profile data, never a precondition on the engine command**: the engine continues to accept any correct profile-admitted completion for an active occurrence, and who may submit it is a platform authorization decision. The current Work contract supports one literal candidate group and keeps broader Potential Owner, assignee, and delegation semantics deferred.

### Task interaction

The closure-reviewed M3 floor renders one engine-published String-or-Boolean field and submits it through the existing content-bound completion command. The implemented M6 [structured Human Work specification](BPM-PLATFORM-STRUCTURED-HUMAN-WORK-SPEC.md) adds a Product 2-owned exact-source-bound catalog, six regular field kinds, bounded Zod-backed server validation, multiple resolution actions, and action-dependent input. Product 1 still receives only the resulting generic atomic variable patch; no form schema, action, validation, or computation enters BPMN semantics, Lean, the Semantic Process IL, or Temporal Workflow state.

### Operations and monitoring

Instance list with status and filters. Instance detail showing token position on the diagram, Process variables, open waits, and the instance's own history. Incident list with retry. Instance cancellation.

Instance cancellation and incidents are **engine features, not platform features**; today the [engine API](../packages/engine-api/src/process-operations.ts) publishes incidents with the kernel's `retryIncident` and incident-scoped `cancelIncidentProcess` commands, and no general instance cancellation. The platform exposes them; it cannot implement them, because both are semantic transitions.

Host-level detail is deliberately not reimplemented: the console links out to Temporal's own UI for Event History, Workflow retries, and Activity attempts. BPMN facts come from our surfaces, host facts from Temporal's.

### History, mining, and diagnosis

An execution event log projected from committed transition records, per instance and across instances. A process map overlaying frequency and duration on the definition diagram. Basic aggregate views.

The interesting mining visual is an overlay on the diagram rather than a chart, so it belongs to the diagram renderer rather than to a charting library. Deeper conformance checking and variant analysis are excluded below, partly because the mature libraries in that field skew copyleft.

### Identity

A pluggable identity boundary with a fake implementation by default. No authentication provider is selected by this proposal. Building our own authentication is explicitly out of scope.

## Read model and projection

The platform subscribes to the engine's committed transition records and projects them into its own store. Task rows, instance rows, history events, and incident state are all projections; none is a second source of truth.

E1 closed because committed state at command boundaries was insufficient: pure transitions can close to quiescence inside one Workflow Task, so many semantic steps would otherwise leave no trace. The implemented publication now carries committed transition records and independent current positions without deriving either from state differences or Temporal Event History.

A process map without gateway paths is not process mining. The E1 specification selected and implemented the required engine publication shape; broader mining remains outside this proposal's implemented surface.

The selected account publishes a committed per-transition record and independent current control positions through the same atomic revisioned Query. History and Product 2 projections consume that representation-free public contract and never reconstruct BPMN facts from Temporal Event History.

Cross-instance discovery is the platform's own problem and requires no engine change: the projection builds the index.

## Deployment store

Content-addressed on the filesystem under the digest the compiler already computes, with a small index in the platform's store. No database is required for definition blobs. The read model uses the store below.

## Selected stack

Evidence, alternatives, measured footprints, and the rationale are owned by [the platform stack research](research/BPM-PLATFORM-STACK-RESEARCH.md#3-recommendation). This section records the selection and its approval state.

| Component | Selection | Approval state |
|---|---|---|
| UI framework | React 19.3.1 and React DOM 19.3.1 with development-only Vite 7.3.8, single-page, no meta-framework | Owner-approved and implemented 2026-08-09; approval record below |
| Behavior and accessibility primitives | `react-aria-components` 1.22.1, Apache-2.0 | Owner-selected 2026-08-07; approval record below |
| Table logic | `@tanstack/react-table` 9.3.1, MIT | Owner-selected 2026-08-07 |
| Virtualization | `@tanstack/react-virtual` 3.14.9, MIT | Owner-selected 2026-08-07 |
| Server state | `@tanstack/react-query` 5.108.4, MIT | Owner-selected 2026-08-07 |
| Browser navigation | `@tanstack/react-router` 1.170.46, code-based typed hash routes | Owner-adopted 2026-09-27; implemented with composed acceptance |
| Component kit | Platform-owned, written over the primitives | Our source, roughly 2,000 lines expected |
| Diagram rendering | `bpmn-js` 18.33.1 `NavigatedViewer` with its marker and `overlays` APIs | Owner-approved 2026-08-09 with the bpmn.io watermark and notice obligations retained |
| Read-model store | `node:sqlite`, part of [the pinned Node runtime](SOURCES.md#project-license-audit) | No separate dependency approval needed; upstream experimental status to be recorded |
| Styling method | CSS Modules, natively compiled by Vite to ordinary CSS | Owner-selected 2026-08-12 |
| Charting | Hand-rolled SVG first; a dependency-free library if that proves insufficient | **Open decision** |
| Live updates | HTTP long-polling on the Temporal pattern, no WebSockets or server-sent events | Proposed |
| HTTP surface | Fetch-compatible module routes behind the built-in Node HTTP server; deployment uses one bounded raw XML body and exact-version start accepts one strict canonical `initialVariables` command | Implemented for M1 without an external transport dependency |
| Browser acceptance | Playwright 1.65.2 with its pinned Chromium | Owner-approved and implemented 2026-08-09 as development/CI-only evidence; raised from 1.62.1 on 2026-12-16 |

### Approval record for the selected four

Measured on 2026-08-07 by installing into an empty project on the then-pinned Node 24.18.0. Resolved tree: **24 packages, 15 MIT, 8 Apache-2.0, 1 0BSD, zero copyleft, zero unknown, zero install scripts.**

| Package | Version | Licence | Role | Removal cost |
|---|---|---|---|---|
| `react-aria-components` | 1.22.1 | Apache-2.0 | Behavior, keyboard interaction, focus management, ARIA semantics | High. Every kit component is built on it; replacement means rewriting the kit |
| `@tanstack/react-table` | 9.3.1 | MIT | Headless table logic | Medium. Confined to the kit's table component |
| `@tanstack/react-virtual` | 3.14.9 | MIT | Row virtualization | Low. One component, large lists only |
| `@tanstack/react-query` | 5.108.4 | MIT | Server-state caching and refetch | Medium. Replaceable at the cost of re-solving cache invalidation |

### Approval record for React and Vite

The owner approved the exact M1 web set on 2026-08-09: runtime `react@19.2.8` and `react-dom@19.2.8`, plus development-only `vite@7.3.6`, `@types/react@19.2.18`, and `@types/react-dom@19.2.4`. Vite and both declaration packages are build and type-check inputs only. They do not enter the static distribution or the platform's reachable production dependency graph.

The two React runtime roots add exactly three MIT identities to that graph: React, React DOM, and `scheduler@0.27.0`. The package manager denies `esbuild`'s install script; the locked optional native binary and the clean production build prove that the script is not required. The original M1 workspace used plain CSS and no component framework, router, state library, or server-side meta-framework. Later component/style decisions and the routing adoption below supersede those historical exclusions only within their approved scope.

### Approval record for TanStack Router

On 2026-09-27 the owner directed “Introduce and establish correct tech stack” and “stay focussed”, approving TanStack Router for code-based typed hash routes, with the existing TanStack Query shared through one application QueryClient. The [architecture register](ARCHITECTURE.md#architecture-decision-register) reopens ARC-010, ARC-012 and ARC-015 only for routing; the [information architecture](BPM-PLATFORM-INFORMATION-ARCHITECTURE-SPEC.md#browser-location-and-state-ownership) owns the public selection boundary and command-retention rules. Static hosting, API-only access, React Aria, Table, CSS Modules, Vite and lazy viewer loading remain selected. SSR, a generalized form library, virtualization and a persistent draft store are not added.

The 2026-09-28 security correction selects stable `@tanstack/react-router@1.170.36`, published 2026-09-13, under the [dependency security procedure](CONTRIBUTOR-SETUP-GUIDE.md#dependency-security-procedure). It replaces the just-published initial pin without changing the routing architecture.

The 2026-09-27 manifest and licence audit found seven net new resolved packages, with existing Store dependencies reused. The direct router and remaining added packages are MIT except `isbot@5.2.2`, whose inspected Unlicense permits commercial use and redistribution without reciprocal terms and is explicitly accepted by the platform licence policy. No install hooks, telemetry hooks or CDN assets are introduced. Exact resolved identities belong to the web manifest and pnpm lockfile rather than a second mutable inventory here. Routing is implemented under the [composed acceptance boundary](BPM-PLATFORM-INFORMATION-ARCHITECTURE-SPEC.md#acceptance); adoption does not raise the initial-graph budget. Removal cost is confined to typed location/history bindings and their workspace consumers; public APIs, engine meaning and feature-owned commands remain independent.

### Approval record for `bpmn-js`

The owner approved `bpmn-js` 18.22.1 on 2026-08-09 after comparing it with the Apache-2.0 `bpmn-visualization` alternative. The platform accepts the bpmn.io licence condition: the supplied watermark remains unchanged, fully visible, linked to bpmn.io, and unobstructed. The exact dependency licence is retained under the web application and hash-bound to the package identity by the executable licence policy.

The renderer is confined to the web viewer adapter, consumes exact source returned by the public API, and has no authority over admission or BPMN meaning. Its direct declaration belongs in the web package manifest, its exact resolved closure belongs in `pnpm-lock.yaml`, and pnpm's production licence report is checked against the platform policy without copying package identities into this proposal. Removal cost is medium: replace that adapter and its overlay integration without changing the server, engine, source identity, or public contract.

### Approval record for Playwright

The owner approved the exact development-only browser-test set on 2026-08-09: direct `@playwright/test@1.62.1`, transitive `playwright@1.62.1` and `playwright-core@1.62.1`, optional macOS `fsevents@2.3.2`, and the Chromium revision selected by that Playwright release. The packages, browser binary, and Linux host libraries are test inputs only. They do not enter the static web distribution or the platform's reachable production dependency graph. CI runs one required Chromium acceptance leg that exercises a runtime-created third-party source through upload, admission, durable versions, exact-source diagram rendering, bpmn.io attribution, and located rejection.

The owner raised the set to `@playwright/test@1.65.2`, `playwright@1.65.2` and `playwright-core@1.65.2` on 2026-12-16; that release declares no optional `fsevents`, so the macOS watcher package left the lock, and the digest-pinned Linux container moved to `mcr.microsoft.com/playwright:v1.65.2-noble`.

## Implementation architecture

[ARCHITECTURE.md](ARCHITECTURE.md) owns the modular-monolith package layout, dependency graph, composition roots, domain modules, production Worker placement, and architecture decision register. This proposal owns the product surfaces and acceptance contract rather than a second copy of that tree.

The local consequence is that every surface still has a service, a public HTTP API, and a React client; the server composes logical modules without turning them into premature microservices; the web application uses HTTP only; and the deferred JUEL evaluator remains a production Activity Worker outside the external-oracle runner tree.

## Non-functional requirements

[The dependency posture](PROJECT-DESIGN.md#dependency-posture) and [the product division](PROJECT-DESIGN.md#product-division) govern footprint, licence direction, and MIT distributability. Two requirements this proposal adds on top of them, because they are selection criteria for the platform rather than repository-wide rules:

**Longevity.** Dependency backing and maintainer concentration are first-class selection criteria, not tie-breakers. [The stack research](research/BPM-PLATFORM-STACK-RESEARCH.md#73-maintainer-concentration-and-backing) records the measurements this turns on and the one candidate it eliminated.

**Adopter-first.** The platform is optimized for an adopter who uses the UI as it ships and brands it, not for one who substitutes their own component library.

## Acceptance conditions

**The product acceptance test the owner set on 2026-08-07 is that a third party can deploy their own BPMN file.** This condition defines M1 in the [showcase milestone ladder](SHOWCASE-MILESTONE-LADDER-DECISION.md#showcase-milestone-ladder) and required admission to accept the selected safe modeler notation without assigning unsupported execution meaning. No platform surface satisfies it alone.

A surface is accepted when it has a runnable demonstration under `showcase/`, registered as a gate so a landed milestone cannot silently rot, and when the boundary guards and the cross-product agreement test that [PROJECT-DESIGN.md](PROJECT-DESIGN.md#one-repository-for-products-1-and-2) requires are green. Each guard is verified by a planted violation, as this repository verifies every guard.

**No product lane is an independent semantic evidence lane.** The platform composes the already-evidenced compiler, program, semantic core, Workflow, and client. Nothing here supports a BPMN conformance or CIB compatibility claim.

## Explicit exclusions

- BPMN modeling or editing in the browser, DMN authoring or execution, and any form designer;
- A12 widgets, A12 models, A12 delegates, and A12 façade adaptation, all of which belong to product 3;
- authentication providers, single sign-on, directory integration, and any authorization model beyond the pluggable boundary;
- multi-tenancy, clustering, horizontal scaling, high-availability claims, and production release packaging;
- conformance checking, variant analysis, and predictive process mining beyond frequency and duration overlays;
- reimplementation of Temporal's own operator surfaces, which are linked out to;
- any semantic capability the engine does not publish;
- migration of running instances between definition versions;
- a second Process-state representation, a semantic assertion language, and any platform-side interpretation of BPMN meaning.

## Open decisions

1. Charting, if hand-rolled SVG proves insufficient.
2. Whether platform-only dependencies follow the same per-item approval as engine dependencies. Currently they do, unchanged.

## Reopen conditions

Reopen this proposal before adding a second Process-state representation, any platform-side semantic interpretation, an authentication provider, multi-tenancy, browser-based modeling, mining beyond frequency and duration, an EUPL dependency, or any path that bypasses the engine's four-operation boundary or constructs an occurrence identity.

## Independent cold-review receipt

| Stage | Review target | Isolation | Verdict | Correction audit |
|---|---|---|---|---|
| Proposal | `4bfe36d` | `fork-turns-none` | `approve-with-required-edits` | `af66ee3` |
| Semantic checkpoint | `not-applicable` | `not-applicable` | `not-required` | `not-applicable` |
| Closure | `not-applicable` | `not-applicable` | `not-reached` | `not-applicable` |

The proposal stage used **one correction round**. The cold review of target `4bfe36d` returned thirteen required findings; correction `af66ee3` closed all thirteen and the same reviewer's audit confirmed each. That audit raised six residual defects of its own, three required, of which three were topic sentences and a receipt clause still asserting a claim the correction had removed from the surrounding paragraphs. Those were applied at `0c07ed6` and were not re-audited, on the reviewer's explicit statement that no third round was warranted if applied verbatim. The review's routed sections included the assurance-lane rule in [PROJECT-DESIGN.md](kernel/ARCHITECTURE-SPEC.md#lean-assurance-lane), so this cycle is the one owning that rule's material supersession, as the [semantic increment preservation gate](kernel/ENGINEERING-POLICY.md#redgreen-semantic-workflow) records.

The semantic-checkpoint stage is classified as not required because this proposal itself changes no BPMN meaning, no semantic profile or CIB relationship, no checked-source or Semantic Process representation, no runtime or public observation, no admission or profile capability, no transition family or proof boundary, and no Temporal refinement claim. The two engine requirements it records, E1 and E2, are engine work outside its scope and carry their own governed cycles; E2 is an admission and profile capability, which is precisely why it is not proposed here. A docs-only follow-up records the immutable proposal target before the review prompt is handed off, because a commit cannot contain its own Git identity.
