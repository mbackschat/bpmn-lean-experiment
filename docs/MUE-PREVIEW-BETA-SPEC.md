# MUE Preview Beta integration specification

## Status

Implemented, independently closure-reviewed, and evidence-closed. The exact implemented and absent Product 2 boundary is maintained by [`implementation-status-owner:BPM-PLATFORM`](BPM-PLATFORM-IMPLEMENTATION-MAP.md), the release-assurance boundary by [kernel status map](kernel/KERNEL-STATUS-MAP.md), and the governed review history is retained in the receipt below.

## Implemented boundary

MUE Preview Beta is one Product 2 delivery checkpoint over seven already reviewed content boundaries. It provides a read-only seven-row checkpoint disclosure in the existing About destination and one release-acceptance command that composes the existing production-backed Sequential Multi-Instance and definition-scoped Message-correlation journeys with the existing responsive UI-quality lane. It adds no BPMN meaning, semantic profile, source admission, runtime transition, Temporal hosting mechanism, public engine operation, or new interactive product workflow.

The checkpoint catalog is separate from the canonical executable-capability catalog. Its purpose is to state which exact evidence boundary Beta consumes, how that boundary is visible in Product 2, and what remains open. It must not change the executable-capability count, turn a proof checkpoint into a product capability, or combine BPMN, CIB, platform, and assurance evidence into one percentage.

## Contract and exclusions

The implemented contract requires:

- exactly the seven content IDs and order retained by [the historical Beta content boundary](#historical-beta-content-boundary);
- a closed evidence classification that distinguishes a production journey, a registered executable capability disclosed in About, generated evidence, and a reviewed checkpoint with no Product 2 executable surface;
- one explicit Product 2 surface and one remaining-limit statement per row;
- a visible statement that Beta is a delivery checkpoint, not full MUE closure or BPMN conformance;
- responsive and accessible browser evidence for the complete row set;
- one build-once Beta release command that reuses the existing Alpha, correlated-Message, and UI-quality gates;
- a clean committed target, governed closure review, and immutable annotated `phase/mue-preview-beta` tag.

The presentation may use:

- compact status styling that reuses existing tokens and keeps every classification available as text.

The following remain excluded:

- a new navigation destination, dashboard, workflow, engine API, server route, persistence record, runtime query, or Temporal service;
- another real-Temporal showcase package or duplicated actor/runtime harness;
- a public Compensation capability, a Product 2 Compensation workflow, or Temporal scheduled-mode admission for Internal Commutation;
- treating the generated mechanism-maturity vector as semantic support;
- claiming that any underlying content family is fully closed;
- a package SemVer release or any automatic tag push.

## Public checkpoint catalog

Product 2 owns one immutable catalog with this closed shape:

```ts
type MuePreviewBetaCheckpoint = Readonly<{
  id:
    | "SEQUENTIAL-MULTI-INSTANCE"
    | "INTERNAL-COMMUTATION"
    | "PARALLEL-MULTI-INSTANCE"
    | "MECHANISM-MATURITY-EVIDENCE"
    | "DATA-AND-TASK-MECHANISMS"
    | "EVENT-SUBSCRIPTIONS"
    | "COMPENSATION-TRANSACTIONS";
  title: string;
  evidenceKind:
    | "productionJourney"
    | "registeredExecutableCapability"
    | "generatedEvidence"
    | "reviewedCheckpointOnly";
  productSurface: "Operations" | "Definitions / Triggers" | "About" | "None";
  boundary: string;
  remainingLimit: string;
}>;
```

The seven rows carry these exact classifications:

| Content ID | Evidence kind | Product 2 surface | Exact boundary and remaining limit |
|---|---|---|---|
| `SEQUENTIAL-MULTI-INSTANCE` | `productionJourney` | Operations | Closure-reviewed bounded natural and Timer-interrupted Sequential Multi-Instance journey; broader Multi-Instance behavior remains outside the slice. |
| `INTERNAL-COMMUTATION` | `reviewedCheckpointOnly` | None | Approved first green final-implementation semantic checkpoint; scheduled-mode admission, region footprints, and arbitrary-batch theorem remain open. |
| `PARALLEL-MULTI-INSTANCE` | `registeredExecutableCapability` | About | Closure-reviewed bounded parallel User Task capability; no dedicated journey in the platform is claimed. |
| `MECHANISM-MATURITY-EVIDENCE` | `generatedEvidence` | About | Complete generated family vector with separate dimensions; it is not a support percentage or semantic capability. |
| `DATA-AND-TASK-MECHANISMS` | `registeredExecutableCapability` | About | Closure-reviewed direct Activity input and output slices; no Work form or browser data-editing workflow is claimed. |
| `EVENT-SUBSCRIPTIONS` | `productionJourney` | Definitions / Triggers | Closure-reviewed one-key definition-scoped Message correlation; composite keys, buffering, broadcast, and other Message loci remain open. |
| `COMPENSATION-TRANSACTIONS` | `reviewedCheckpointOnly` | None | First reviewed end-to-end private Compensation checkpoint; profile registration, public commands, corpus, and platform capability remain absent. |

The implementation exports the immutable row array from a bounded Product 2 source owner. An executable integration guard derives the seven IDs from this specification’s historical content boundary, compares them with that array, requires the exact evidence-kind and surface matrix above, and rejects duplicate or missing rows. This specification owns the frozen Beta denominator and reviewed classifications; Product 2 owns its presentation, so either side must fail when they drift.

## Product surface

The existing About page places a `MUE Preview Beta` section after the coverage-boundary warning and before the executable-capability table. It uses a native table with the columns Checkpoint, Evidence, Product surface, and Remaining limit. Each body row carries `data-beta-content-id` for exact browser assertions. At narrower container widths it reflows with the same labelled-row pattern as the capability table, with no horizontal page overflow.

The section states that all seven reviewed checkpoint boundaries are integrated, while the row text preserves which items are public executable journeys, About-only registered capabilities, generated evidence, or private reviewed checkpoints. “None” is rendered as “No executable surface in the platform.” Neither color, placement, nor the word Beta may imply a stronger evidence kind than the row text.

The existing [version and capability disclosure preflight](research/BPM-PLATFORM-UI-UX-INFORMATION-ARCHITECTURE-RESEARCH.md#version-and-capability-disclosure-preflight) settles the UI precedent. Beta extends the same read-only About reference; it does not select another analogous CIB interaction or operational workflow. The research record names this reuse explicitly before production code changes.

## Acceptance and tag boundary

`test:release:mue-preview-beta` builds the Product 2 release graph once, then runs the prebuilt MUE Preview Alpha real-Temporal browser gate, the prebuilt M2 correlated-Message real-Temporal browser gate, and the prebuilt UI-quality gate. It does not rerun all seven content programmes: their immutable review receipts are Beta inputs, while this command verifies only the new integration and the two public production journeys Beta presents.

The platform-web component test and UI-quality browser test require the exact seven-row order, text classifications, checkpoint-only absences, capability-catalog separation, and responsive containment. They and the cross-owner integration guard consume one shared test-only oracle that is independent of the production catalog. The oracle neither owns nor generates any artifact it checks: this specification owns the denominator and reviewed evidence matrix, and Product 2 owns its presentation catalog. The integration guard also requires the build-once release command and the relevant documentation owners to agree.

Release acceptance requires a clean committed target to pass the complete path-selected pre-push gate and `test:release:mue-preview-beta`. Independent closure review must approve that immutable target before `node scripts/project-tags.ts create phase mue-preview-beta --message "MUE Preview Beta"` creates or verifies the local annotated tag. Tag creation never implies a push.

## Owners and reopen conditions

Changes to this boundary update the Product 2 web catalog, About panel and CSS, component and browser tests, root release graph, feedback-efficiency guard, [web source map](../platform/apps/web/SOURCE-MAP.md), [web guide](../platform/apps/web/README.md), [showcase registry](../showcase/README.md), [UI-quality acceptance guide](../showcase/platform-ui-quality/README.md), [testing specification](kernel/ENGINEERING-POLICY.md#verification), [contributor setup guide](CONTRIBUTOR-SETUP-GUIDE.md), [architecture](ARCHITECTURE.md), [root contributor guidance](../CLAUDE.md), [`implementation-status-owner:BPM-PLATFORM`](BPM-PLATFORM-IMPLEMENTATION-MAP.md), [kernel status map](kernel/KERNEL-STATUS-MAP.md), [documentation registry](README.md), and [PLAN.md](PLAN.md). The other five routed detail maps change only if implementation evidence invalidates one of their current claims.

Reopen before changing the seven-item denominator or order, reclassifying an item, adding an interactive Beta workflow, using runtime state to populate the catalog, adding another production journey, changing a content boundary, replacing the existing capability catalog, making a release-version claim, or pushing the tag.

## Closure evidence

Closure-review target `361911b874ddc50472554c7d5dd6c7d7f9e9978e` contains the separate immutable seven-row Product 2 catalog, native responsive About table, cross-owner integration guard, and build-once release composition first implemented at `b7ac924d1bfde62ef1f2bd4b96443e40652d3713`. The existing executable-capability catalog remains unchanged, no Beta showcase package or runtime data source exists, and every checkpoint-only or deferred boundary remains explicit. The exact release acceptance passed with output SHA-256 `1ad1246cbe240837141ac0f7e0f758fffbe4f625cdca78aad420f32fdb83abfa`; the complete path-selected clean-commit pre-push boundary passed Product 1, Product 2 including PostgreSQL 18, showcase compatibility, and all 83 responsive UI tests with output SHA-256 `f342fad26f5055a5d5c098e1819eb5c2097ae20b4c55203fa0b71e65efab4469`.

The closure reviewer found that both presentation tests derived row identities from the production checkpoint catalog and asserted labels only globally, so a label-to-row swap could pass. Correction `8bcd8746` gave both the component test and the two-width browser test independent seven-row oracles and scoped each exact title, evidence label, Product 2 surface, and combined boundary/limit assertion to its content ID. The later shared test-only fixture removes the duplicate test copies without importing or generating from the production catalog, so the independence established by the correction remains intact. A planted evidence-label swap failed at `SEQUENTIAL-MULTI-INSTANCE`; after reversion, the same reviewer approved the correction with no remaining findings.

The retained gate digests above bind closure target `361911b8`, while the original local tag object `6a56a28489afae649b1dede5f4ce6180290e008a` targeted `1c3243e8`; they therefore did not establish an exact-HEAD gate result after correction `8bcd8746`. This is an evidence-record gap rather than a retrospective semantic-failure claim. The owner-directed pre-publication correction verifies that the remote reference is absent, reruns both applicable gates into exact-target receipts, and recreates the local tag through the guarded project-tag command; no published reference moves, and the replacement tag object is the canonical target record. Tag creation now requires successful command receipts bound to the exact target commit, preventing the same gap at future phase and release boundaries.

The implementation adds no BPMN meaning, semantic profile, checked-source or IL shape, runtime transition, Temporal hosting mechanism, public engine operation, persistence record, interactive Product 2 workflow, package release, or tag push. The immutable phase tag is local by contract and never implies a push.

The reproducible implementation range is `553adfb3..b7ac924d`: `+391/-14` nonblank code lines and `+30/-15` nonblank documentation lines, with elapsed implementation time unknown. The nearest same-layer comparator is MUE Preview Alpha at `+4182/-168` code and `+181/-168` documentation because both integrate already-reviewed engine behavior into a Product 2 preview and a production release gate. Beta additions fell by 3,791 code lines and 151 documentation lines because it composes the existing Alpha and correlated-Message journeys and adds only a static disclosure surface rather than another transport, actor, host, or replay boundary. Both addition measures fell, so the reflection requires no manufactured process-weight removal. The [capsule-cost ledger](https://github.com/mbackschat/bpmn-lean-experiment/blob/404a39d7/docs/CAPSULE-COST-LEDGER.md) owns the reproducible row.

### Historical Beta content boundary

`MUE-PREVIEW-BETA` is a delivery checkpoint, not an eighth content ID. Its exhaustive content gate is the seven rows below; each row names the smallest independently evidenced boundary Beta consumes.

| Content ID | State | Exact Beta boundary | Evidence or next-gate owner |
|---|---|---|---|
| `SEQUENTIAL-MULTI-INSTANCE` | `satisfied` | Closure-reviewed end-to-end vertical slice. | [Sequential Multi-Instance specification](kernel/semantics/MULTI-INSTANCE-SEMANTICS-SPEC.md) |
| `INTERNAL-COMMUTATION` | `satisfied` | Approved first green final-implementation semantic checkpoint. | [Internal Commutation review receipt](https://github.com/mbackschat/bpmn-lean-experiment/blob/404a39d7/docs/INTERNAL-COMMUTATION-PROPOSAL.md#independent-cold-review-receipt) |
| `PARALLEL-MULTI-INSTANCE` | `satisfied` | Closure-reviewed end-to-end vertical slice. | [Parallel Multi-Instance specification](kernel/semantics/MULTI-INSTANCE-SEMANTICS-SPEC.md) |
| `MECHANISM-MATURITY-EVIDENCE` | `satisfied` | Complete generated family evidence vector with no combined coverage claim. | [Mechanism-maturity classifications](kernel/ENGINEERING-POLICY.md#contracts-and-evidence) |
| `DATA-AND-TASK-MECHANISMS` | `satisfied` | Closure-reviewed direct Activity input and output vertical slices. | [Input specification](kernel/semantics/DATA-SEMANTICS-SPEC.md) and [output specification](kernel/semantics/DATA-SEMANTICS-SPEC.md) |
| `EVENT-SUBSCRIPTIONS` | `satisfied` | Closure-reviewed Message key-correlation vertical slice across source, both semantic accounts, and Temporal. | [Message key-correlation specification](kernel/semantics/POPULATION-SEMANTICS-SPEC.md) |
| `COMPENSATION-TRANSACTIONS` | `satisfied` | First independently reviewed end-to-end compensation or Transaction vertical checkpoint. | [Compensation trigger and handler proposal](kernel/semantics/COMPENSATION-SEMANTICS-SPEC.md) |

`satisfied` means only that the exact Beta boundary in that row is green; it does not claim full MUE closure.

#### Risk-first execution bands

These closed bands are the historical record of the Beta evidence boundary, reached on the deleted adapter: the subscription, correlation-ingress continuation and Worker-replacement checkpoints of rows 1, 2 and 6 make no claim about the generic host, whose [population ingress](kernel/ARCHITECTURE-SPEC.md#population-ingress) replaced the per-definition correlation ingress. The closure evidence above owns their integration.

| Order | State | Band | Exit condition; deferred work |
|---|---|---|---|
| 1 | `satisfied` | Subscription population/concurrency | Barrier-linearized complete discovery, pending-registration exclusion, all-or-infrastructure fanout, result reservation, and settle-before-next order. |
| 2 | `satisfied` | Subscription delivery/recovery | Same-target response-loss recovery, contradiction quarantine without rematch, Worker replacement, and replay. |
| 3 | `satisfied` | Boundary-handler eligibility/lifetime | Exact ordinary/current Multi-Instance User Task eligibility, zero-item identity, all-success priority and capacity; no Multi-Instance Sub-Process retention. |
| 4 | `satisfied` | Event Sub-Process snapshots | Preserve complete Process/Sub-Process parent context, provisional per-instance snapshots, promotion, and exact failed/interrupted/cancelled purge before triggering. |
| 5 | `satisfied` | Compensation order/cancellation | Execute deterministic dependency-aware handlers, nested cancellation, and failure outcomes through the first semantic vertical checkpoint. |
| 6 | `satisfied` | Cross-Workflow durability | Compensation and correlation-ingress continuation, capacity, replacement, and replay have independently reviewed private checkpoints. |
| 7 | `satisfied` | Capability and evidence closure | Registered evidence, corpus/disclosure, Product 2, cost and independent closure; broader Compensation deferred. |
| 8 | `satisfied` | Beta integration | Compose the Product 2 preview, disclose limits, pass the clean complete gate and review, and tag Beta. |

Integration state: `satisfied`.

## Independent cold-review receipt

| Stage | Review target | Isolation | Verdict | Correction audit |
|---|---|---|---|---|
| Proposal | `37020ccc3f5ca58a3118b55427a87d7bb484cbfb` | `fork-turns-none` | `approve-with-required-edits` | `3f846c9101c3e86610370fd3f4fea5e53ab087a7` |
| Semantic checkpoint | `not-applicable` | `not-applicable` | `not-required` | `not-applicable` |
| Closure | `361911b874ddc50472554c7d5dd6c7d7f9e9978e` | `fork-turns-none` | `approve-with-required-edits` | `8bcd8746` |
