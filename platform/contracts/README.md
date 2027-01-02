# Platform public contracts

`@bpmn-lean/platform-contracts` owns Product 2's transport-visible HTTP and event shapes. It provides strict route builders, request and response types, canonical encoders, and recursive decoders without service implementation or BPMN interpretation.

## What you can do

Build or decode public definition, start, schedule, Message Start publication, definition-scoped correlated Message publication, Process search, human-work, incident, committed-execution, flow-node-metrics, operator-audit, and unknown-instance requests and results. A deployed definition's answer is `{ status: "deployed", definition, notices, historyDays, timerStart }`: `historyDays` tells [how long the model lets ended instances be kept](../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-ext-0081--product-2-reads-the-days-of-history-that-a-process-names), `timerStart` tells [the state of the version's timer](../../docs/BPM-PLATFORM-DEFINITION-SCHEDULING-SPEC.md#timers-that-start-instances-by-themselves), `null` for a version without a Timer start, and `notices` is always present, empty when there is none, and each `{ code, element, detail }` tells the author about something accepted that does not execute, in that answer and later in the version's `DefinitionNoticesResponse`; a client must take a code it does not know. A rejected answer carries `diagnostics` instead. The correlated Message contract publishes no Process locator: a route-selected capability and one string payload produce a typed committed, no-match, ambiguous, capacity, or infrastructure-indeterminate resolution. Human Work includes the exact-source-bound catalog, six-kind structured form detail, closed legacy/structured completion union, and typed validation issues. The decoders fail closed on malformed JSON, duplicate keys, unknown fields, noncanonical identities or ordering, and private host facts.

## Quick start

```sh
./scripts/pnpm.sh --filter @bpmn-lean/platform-contracts test
```

## Learn more

- [Architecture](../../docs/ARCHITECTURE.md#public-contracts) owns the package boundary and dependency direction.
- [Platform proposal](../../docs/BPM-PLATFORM-PROPOSAL.md) owns the definition and start contract.
- [Human-work specification](../../docs/BPM-PLATFORM-HUMAN-WORK-SPEC.md) owns task discovery, claim, completion, and audit behavior.
- [Structured Human Work specification](../../docs/BPM-PLATFORM-STRUCTURED-HUMAN-WORK-SPEC.md) owns the M6 public form boundary and the richer semantic values that committed-execution publications must preserve.
- [Incident-operations specification](../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md) owns incident resources and actions.
- [Process-instance search specification](../../docs/BPM-PLATFORM-PROCESS-INSTANCE-SEARCH-SPEC.md), [committed-execution publication specification](../../docs/kernel/semantics/PUBLICATION-AND-OBSERVATION-SEMANTICS-SPEC.md), and [flow-node occurrence metrics specification](../../docs/kernel/semantics/PUBLICATION-AND-OBSERVATION-SEMANTICS-SPEC.md) own the Operations contracts.
- [Operator history and audit export specification](../../docs/BPM-PLATFORM-OPERATOR-HISTORY-AUDIT-EXPORT-SPEC.md) owns the independently ordered Work and incident-action export contract.
- [Failed-Process contract](../../docs/BPM-PLATFORM-FAILED-PROCESS-SPEC.md#public-contract) owns mandatory Compensation failure decoding and the terminal incident-result extension.
- [`implementation-status-owner:BPM-PLATFORM`](../../docs/BPM-PLATFORM-IMPLEMENTATION-MAP.md) records the exact current public surface.
