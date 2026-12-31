# Definitions module

`@bpmn-lean/platform-definitions` owns Product 2 definition deployment, exact-version source and diagram retrieval, direct start under an identity of the caller's, one-shot Timer Start scheduling, the timers that start instances by themselves, Message Start publication, definition-scoped correlated Message publication, and durable confirmed-start delivery to downstream modules.

## What you can do

Deploy exact BPMN bytes, list and inspect versioned definitions, retrieve source or presentation, start an exact version, manage one-shot schedules, publish an addressed Message Start, publish a target-free correlated Message through exact-byte capability reconstruction, and recover confirmed starts without redispatching uncertain host work. Correlation capability is not persisted or reconstructed by Product 2: the engine gateway recompiles the immutable admitted source for discovery and again for content-bound publication. For a source that carries the structured Human Work rendering, deployment also projects and atomically retains the exact-source-bound Human Task catalog after engine admission.

A start can name a [business key](../../../docs/BPM-PLATFORM-HUMAN-WORK-SPEC.md#business-keys) for its instance, which belongs to the stored command that a repeat is compared by. Delivery hands it to Operate, and Work asks there.

A version with a Timer start [starts instances by itself](../../../docs/BPM-PLATFORM-DEFINITION-SCHEDULING-SPEC.md#timers-that-start-instances-by-themselves) unless its timer is held; the deployment chooses in the part `timerStart`, and its answer tells the state and who decided it.

A successful deployment answers the engine's `notices` with the definition and stores none of them. `GET …/versions/{version}/notices` tells those about the model later, by reading the version's retained files again, so versions deployed before a notice existed tell it too. Whether the engine would still admit the version is not asked, so an engine that is busy or slow keeps no notice back. The route answers `null` for them where the engine cannot read the files as it is set up now, which asking again does not change; a passing failure is an error answer, after which the page offers to ask again. What a deployment tells of the platform and its engine, such as a restored version, is told only then.

Deployment can retain an explicitly selected source overlay alongside BPMN bytes. Exact-version starts and capability reconstruction reuse that retained selection; the [public-delivery contract](https://github.com/mbackschat/bpmn-lean-experiment/blob/404a39d7/docs/BUSINESS-PROCESS-PUBLIC-DELIVERY-PROPOSAL.md#public-deployment-contract) specifies the closed multipart transport and its identity requirements.

The store also keeps, for each engine by its first Run, the number under which it registered a version, once somebody asked it for that; the engine confirms a number before an instance is recorded by it. It is all that an instance [the engine began by itself](../../../docs/BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#instances-the-engine-began-by-itself) tells of its version.

Deployment also takes DMN files, each a multipart part `dmn` with the file's name, beside the part `bpmn`; the server computes their digests. A deployment has at most 16, of the types `application/xml`, `text/xml`, `application/dmn+xml`, `application/octet-stream` or `text/plain`, or of none, and the configured source limit bounds the BPMN file and its DMN files together. The version keeps its files: every operation that compiles the stored version, a start, a Message start, a schedule's occurrences, a correlated Message, a registration and the recovery of each, reads them again by the version and checks length and digest first. A changed file needs a new version, and running instances keep theirs. `GET …/versions/{version}/decision-files` lists a version's files with their digests and decisions, and for each decision the other processes whose newest version has a decision of the same id in another file; `GET …/decision-files/{name}` answers the exact bytes. A version from before the files were stored lists none; such a version calls no decision, because its deployment would have been refused.

A file may call processes of other files. A deployment that names one the platform does not have is refused, and stores nothing, unless a version of that process is stored and waits for the engine: then the caller is stored too and waits for it. The engine gets the pending versions of a process in the order of their numbers, and a called process before its caller. A version that the engine does not take with the processes it calls stays pending, since a deployment of one of those can end the reason; it holds up no later version of its own process, and once a later one is registered it ends as refused with `platform.version.replaced`. The answer to a deployment names the versions that it calls, by the engine's numbers, with the number of the uploaded file where that is another.

`GET …/versions/{version}/calls` tells what one version calls and who calls the processes of its file, in any version of them, all from the store and by the engine's numbers. Each called version comes with the way to it and with the newest number where that is later. The versions that starts and calls use now are listed apart from the older ones that a start can still name, and each of them, as the version itself, with every called version that deploying its file again as it is would change, and with the files to deploy in their order: a called process first, because a version calls for good what was the newest when it was deployed. Each list ends at 50 entries, changes and files at 20, and says how many more there are; the callers that use an older version come first. A caller beyond that is in no answer for the called process: its own answer still tells what it calls. A version registered before these facts were stored calls no other file, since the engine took none that did.

A version that is stored and has no answer of the engine's yet is answered 409 `versionPending`. The message says what holds it up and that the file is not to be sent again: local mode asks the engine again about every ten seconds, and shared mode's recovery Workers after their pauses.

The module reaches Product 1 only through the [engine gateway](../../foundation/engine-gateway/README.md) and stores exact bytes only through the [artifact store](../../foundation/artifact-store/README.md).

Local mode uses the existing SQLite repositories. Shared mode uses caller-owned PostgreSQL runtime sessions and the Definitions-owned ordinal-0002 migration after the artifact-store migration. Both modes execute the same environment-neutral repository contract. PostgreSQL stores unrestricted exact Unicode identifiers as UTF-8 `bytea`, so the shared adapter does not narrow SQLite's accepted value domain.

Shared recovery discovers bounded, read-only candidate keys for confirmed delivery, direct start, Schedule, Message Start, and the timers that start instances by themselves. The exported canonical key codec and exact-key service methods let the recovery worker lease work outside this module, while Definitions re-reads durable state before any host call and retains ownership of lifecycle meaning.

## Quick start

```sh
./scripts/pnpm.sh --filter @bpmn-lean/platform-definitions test
```

The ordinary command is database-free. Run the explicit real-PostgreSQL witness separately:

```sh
./scripts/with-postgresql-18.sh ./scripts/pnpm.sh --filter @bpmn-lean/platform-definitions test:postgresql
```

## Learn more

- [Source map](SOURCE-MAP.md) maps services, repositories, routes, and value owners.
- [Platform proposal](../../../docs/BPM-PLATFORM-PROPOSAL.md) owns definition deployment and exact-version start behavior.
- [Diagram presentation decision](../../../docs/BPMN-DIAGRAM-PRESENTATION-DECISION.md) owns source and generated presentation provenance.
- [Structured Human Work specification](../../../docs/BPM-PLATFORM-STRUCTURED-HUMAN-WORK-SPEC.md) owns the catalog identity and Product 2 deployment boundary.
- [Architecture](../../../docs/ARCHITECTURE.md#business-modules) owns module boundaries, persistence, and composition.
- [`implementation-status-owner:BPM-PLATFORM`](../../../docs/BPM-PLATFORM-IMPLEMENTATION-MAP.md) records the exact current Definitions surface.
