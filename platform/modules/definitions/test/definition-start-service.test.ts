import assert from "node:assert/strict";
import { test } from "node:test";

import {
  ArtifactPutStatus,
} from "@bpmn-lean/platform-artifact-store";
import type {
  ArtifactPutRequest,
  ArtifactPutResult,
} from "@bpmn-lean/platform-artifact-store";
import {
  DefinitionStartReadinessStatus,
  DefinitionStartStatus as EngineDefinitionStartStatus,
} from "@bpmn-lean/platform-engine-gateway";
import type {
  DefinitionStartDescriptionResult,
  DefinitionVersionStartRequest,
  DefinitionVersionStarter,
} from "@bpmn-lean/platform-engine-gateway";
import {
  ConfirmedProcessInstanceIntegrityError,
  ConfirmedProcessInstancePublicationService,
  ConfirmedProcessInstanceState,
  DefinitionArtifactIntegrityError,
  DefinitionStartIntegrityError,
  DefinitionStartUndecidedError,
  DefinitionStartService,
  DefinitionVersionStartStatus,
  InMemoryConfirmedProcessInstanceRepository,
} from "@bpmn-lean/platform-definitions";
import type {
  DefinitionMetadata,
  DefinitionReference,
  DefinitionRepository,
  DefinitionStartReference,
  ExactArtifactStore,
  NewDefinitionMetadata,
} from "@bpmn-lean/platform-definitions";
import { serializeDefinitionVersionStartCommand } from "@bpmn-lean/platform-contracts";
import type { DefinitionVersionStartCommand } from "@bpmn-lean/platform-contracts";
import { testDeployment } from "./support/direct-start-host.ts";

const encoder = new TextEncoder();
const emptyStartCommand = { initialVariables: [] } as const;

test("starts the exact requested stored version instead of the latest version", async () => {
  const versionOneBytes = encoder.encode("<process version='one'/>");
  const versionTwoBytes = encoder.encode("<process version='two'/>");
  const versionOne = definition(1, "source-v1", "1".repeat(64), versionOneBytes);
  const versionTwo = definition(2, "source-v2", "2".repeat(64), versionTwoBytes);
  const fixture = createFixture([versionOne, versionTwo], new Map([
    [versionOne.source.sha256, versionOneBytes],
    [versionTwo.source.sha256, versionTwoBytes],
  ]));

  const command = {
    initialVariables: [{
      name: "DataObject_InputItems",
      value: { kind: "stringList", value: ["contract", "invoice", "receipt"] },
    }],
  } as const;
  const result = await fixture.service.start(
    { processId: "Process_A", version: 1, startId: "start" },
    command,
  );

  assert.equal(result.status, DefinitionVersionStartStatus.Started);
  assert.deepEqual(fixture.repositoryReferences, [{ processId: "Process_A", version: 1 }]);
  assert.deepEqual(fixture.startReferences, [{ processId: "Process_A", version: 1, startId: "start" }]);
  assert.deepEqual(fixture.startCalls, [{
    bytes: versionOneBytes,
    sourceId: "source-v1",
    expectedSha256: "1".repeat(64),
    semanticProfile: "profile-v1",
    expectedProcessId: "Process_A",
    version: 1,
    processInstanceId: "instance-1",
    initialVariables: command.initialVariables,
    resources: [],
  }]);
  assert.deepEqual(result, {
    status: DefinitionVersionStartStatus.Started,
    created: true,
    contentCompared: true,
    instance: {
      processInstanceId: "instance-1",
      definition: versionOne,
    },
  });
});

test("a start names its business key to the engine and to Operate alone, and a repeat with another key is a conflict", async () => {
  const bytes = encoder.encode("exact-source");
  const stored = definition(1, "source-v1", "3".repeat(64), bytes);
  const fixture = createFixture([stored], new Map([[stored.source.sha256, bytes]]));
  const start = async (command: DefinitionVersionStartCommand) =>
    await fixture.service.start({ processId: "Process_A", version: 1, startId: "start" }, command);
  const started = await start({ initialVariables: [], businessKey: "4711" });
  assert.equal(started.status, DefinitionVersionStartStatus.Started);
  assert.equal(fixture.startCalls[0]?.businessKey, "4711");
  const { instance, locator } = (await fixture.starts.get("instance-1"))!;
  assert.deepEqual(fixture.delivered, { operate: [{ instance, locator, businessKey: "4711" }], work: [{ instance, locator }] });
  const repeated = await start({ initialVariables: [], businessKey: "4711" });
  assert.deepEqual([repeated.status, "created" in repeated && repeated.created], [DefinitionVersionStartStatus.Started, false]);
  for (const other of [{ initialVariables: [], businessKey: "4712" }, emptyStartCommand]) {
    assert.equal((await start(other)).status, DefinitionVersionStartStatus.Conflict);
  }
});

test("a repeat of a start stored before there were business keys is still answered with its instance, its values compared", async () => {
  const bytes = encoder.encode("exact-source");
  const stored = definition(1, "source-v1", "3".repeat(64), bytes);
  const fixture = createFixture([stored], new Map([[stored.source.sha256, bytes]]));
  await fixture.starts.reserveDirect({
    instance: { processInstanceId: "instance-1", definition: stored }, locator: "earlier-locator",
    intent: { protocol: "bpmn-kernel-direct-start", intentSha256: "e".repeat(64) },
    startCommandBytes: encoder.encode('{"initialVariables":[{"name":"item","value":{"kind":"string","value":"contract"}}]}'),
  });
  for (const state of ["starting", "confirmed"] as const) {
    await fixture.starts.compareAndSetState((await fixture.starts.get("instance-1"))!, state);
  }
  const result = await fixture.service.start({ processId: "Process_A", version: 1, startId: "start" },
    { initialVariables: [{ name: "item", value: { kind: "string", value: "contract" } }] });
  assert.deepEqual(result, {
    status: DefinitionVersionStartStatus.Started, created: false, contentCompared: true,
    instance: { processInstanceId: "instance-1", definition: stored },
  });
  const withKey = await fixture.service.start({ processId: "Process_A", version: 1, startId: "start" },
    { initialVariables: [{ name: "item", value: { kind: "string", value: "contract" } }], businessKey: "4711" });
  assert.equal(withKey.status, DefinitionVersionStartStatus.Conflict);
  assert.deepEqual(fixture.startCalls, []);
});

test("returns not found without reading artifacts or starting", async () => {
  const fixture = createFixture([], new Map());

  const result = await fixture.service.start(
    { processId: "Missing", version: 3, startId: "start" },
    emptyStartCommand,
  );

  assert.deepEqual(result, {
    status: DefinitionVersionStartStatus.NotFound,
    reference: { processId: "Missing", version: 3 },
  });
  assert.deepEqual(fixture.artifactGets, []);
  assert.deepEqual(fixture.startCalls, []);
});

test("refuses a repository that redirects an exact reference to the latest version", async () => {
  const versionOneBytes = encoder.encode("version-one");
  const versionTwoBytes = encoder.encode("version-two");
  const versionOne = definition(1, "source-v1", "1".repeat(64), versionOneBytes);
  const versionTwo = definition(2, "source-v2", "2".repeat(64), versionTwoBytes);
  const fixture = createFixture(
    [versionOne, versionTwo],
    new Map([[versionTwo.source.sha256, versionTwoBytes]]),
    { redirectExactGetToLatest: true },
  );

  await assert.rejects(
    fixture.service.start({ processId: "Process_A", version: 1, startId: "start" }, emptyStartCommand),
    (error: unknown) => error instanceof DefinitionStartIntegrityError,
  );
  assert.deepEqual(fixture.artifactGets, []);
  assert.deepEqual(fixture.startCalls, []);
});

test("rejects missing and wrong-length artifacts before a start", async () => {
  const expectedBytes = encoder.encode("exact-source");
  const stored = definition(1, "source-v1", "3".repeat(64), expectedBytes);
  const cases = [
    { name: "missing", artifacts: new Map<string, Uint8Array>() },
    {
      name: "wrong length",
      artifacts: new Map([[stored.source.sha256, encoder.encode("wrong")]]),
    },
  ] as const;

  for (const candidate of cases) {
    const fixture = createFixture([stored], candidate.artifacts);

    await assert.rejects(
      fixture.service.start({ processId: "Process_A", version: 1, startId: "start" }, emptyStartCommand),
      (error: unknown) => {
        assert.ok(error instanceof DefinitionArtifactIntegrityError, candidate.name);
        assert.deepEqual(error.definition, { processId: "Process_A", version: 1 });
        assert.equal(error.sourceSha256, stored.source.sha256);
        return true;
      },
    );
    assert.deepEqual(fixture.startCalls, [], candidate.name);
  }
});

test("snapshots the selected metadata and returned artifact before the starter yields", async () => {
  const bytes = encoder.encode("snapshot-source");
  const stored = mutableDefinition(1, "snapshot-source", "4".repeat(64), bytes);
  let releaseStart = (): void => {};
  const startGate = new Promise<void>((resolve) => {
    releaseStart = resolve;
  });
  const fixture = createFixture([stored], new Map([[stored.source.sha256, bytes]]), {
    startGate,
  });

  const mutableCommand = {
    initialVariables: [{
      name: "items",
      value: { kind: "stringList" as const, value: ["captured"] },
    }],
  };
  const started = fixture.service.start(
    { processId: "Process_A", version: 1, startId: "start" },
    mutableCommand,
  );
  await fixture.startEntered;
  stored.source.id = "redirected-source";
  stored.semanticProfile = "redirected-profile";
  bytes.fill(0);
  mutableCommand.initialVariables[0]!.value.value[0] = "redirected";
  releaseStart();

  const result = await started;
  assert.equal(result.status, DefinitionVersionStartStatus.Started);
  assert.deepEqual(fixture.startCalls[0], {
    bytes: encoder.encode("snapshot-source"),
    sourceId: "snapshot-source",
    expectedSha256: "4".repeat(64),
    semanticProfile: "profile-v1",
    expectedProcessId: "Process_A",
    version: 1,
    processInstanceId: "instance-1",
    initialVariables: [{
      name: "items",
      value: { kind: "stringList", value: ["captured"] },
    }],
    resources: [],
  });
  assert.equal(result.instance.definition.source.id, "snapshot-source");
  assert.equal(result.instance.definition.semanticProfile, "profile-v1");
});

test("returns a cloned rejection bound to the exact stored definition", async () => {
  const bytes = encoder.encode("rejected-source");
  const stored = definition(1, "rejected-source", "5".repeat(64), bytes);
  const failure = { code: "unsupportedHostShape", evidence: "exact evidence" };
  const fixture = createFixture([stored], new Map([[stored.source.sha256, bytes]]), {
    resultStatus: EngineDefinitionStartStatus.Rejected,
    failure,
  });

  const result = await fixture.service.start(
    { processId: "Process_A", version: 1, startId: "start" },
    emptyStartCommand,
  );

  assert.deepEqual(result, {
    status: DefinitionVersionStartStatus.Rejected,
    definition: stored,
    failure,
  });
  if (result.status !== DefinitionVersionStartStatus.Rejected) {
    assert.fail("expected rejected start");
  }
  Object.assign(result.definition.source, { id: "mutated-return" });
  Object.assign(result.failure, { evidence: "mutated-return" });
  assert.equal(stored.source.id, "rejected-source");
  assert.equal(failure.evidence, "exact evidence");
});

test("treats every started identity drift and gateway integrity result as an integrity failure", async () => {
  const bytes = encoder.encode("identity-source");
  const stored = definition(1, "identity-source", "6".repeat(64), bytes);
  const driftCases = [
    { processInstanceId: "other-instance" },
    { sourceId: "other-source" },
    { sourceSha256: "7".repeat(64) },
    { sourceByteLength: bytes.byteLength + 1 },
    { processId: "Other_Process" },
    { semanticProfile: "other-profile" },
  ] as const;
  for (const drift of driftCases) {
    const fixture = createFixture([stored], new Map([[stored.source.sha256, bytes]]), {
      startedDrift: drift,
    });
    await assert.rejects(
      fixture.service.start({ processId: "Process_A", version: 1, startId: "start" }, emptyStartCommand),
      (error: unknown) => error instanceof DefinitionStartIntegrityError,
    );
  }
  const returnedDrift = createFixture(
    [stored],
    new Map([[stored.source.sha256, bytes]]),
    { startedDrift: { processInstanceId: "returned-other-instance" }, startOnlyDrift: true },
  );
  await assert.rejects(
    returnedDrift.service.start(
      { processId: "Process_A", version: 1, startId: "start" },
      emptyStartCommand,
    ),
    (error: unknown) => error instanceof DefinitionStartIntegrityError,
  );

  const integrityFixture = createFixture(
    [stored],
    new Map([[stored.source.sha256, bytes]]),
    {
      resultStatus: EngineDefinitionStartStatus.IntegrityFailure,
      failure: { code: "sourceIdentityDrift", evidence: "compiler drift" },
    },
  );
  await assert.rejects(
    integrityFixture.service.start(
      { processId: "Process_A", version: 1, startId: "start" },
      emptyStartCommand,
    ),
    (error: unknown) => error instanceof DefinitionStartIntegrityError,
  );
});

test("an unresolved start keeps the engine failure that left it indeterminate as its cause", async () => {
  const bytes = encoder.encode("lost-answer-source");
  const stored = definition(1, "lost-answer-source", "8".repeat(64), bytes);
  const lost = new Error("engine answer lost");
  const fixture = createFixture([stored], new Map([[stored.source.sha256, bytes]]), { startThrows: lost });
  await assert.rejects(
    fixture.service.start({ processId: "Process_A", version: 1, startId: "start" }, emptyStartCommand),
    (error: unknown) => error instanceof DefinitionStartUndecidedError && error.cause === lost,
  );
});

test("a start the publication lifecycle failed keeps that failure and the host's evidence as its cause", async () => {
  const bytes = encoder.encode("divergent-answer-source");
  const stored = definition(1, "divergent-answer-source", "9".repeat(64), bytes);
  const fixture = createFixture([stored], new Map([[stored.source.sha256, bytes]]), {
    startedDrift: { processInstanceId: "returned-other-instance" },
    startOnlyDrift: true,
  });
  await assert.rejects(
    fixture.service.start({ processId: "Process_A", version: 1, startId: "start" }, emptyStartCommand),
    (error: unknown) =>
      error instanceof DefinitionStartIntegrityError &&
      error.cause instanceof ConfirmedProcessInstanceIntegrityError &&
      error.cause.message.includes("integrityFailure: prepared direct start returned divergent identity"),
  );
});

for (const state of [ConfirmedProcessInstanceState.Reserved, ConfirmedProcessInstanceState.Indeterminate]) {
  test(`a repeat of a start stored as ${state} asks for the stored intent, though the engine would prepare another one now`, async () => {
    const bytes = encoder.encode("changed-engine-source");
    const stored = definition(1, "changed-engine-source", "a".repeat(64), bytes);
    const fixture = createFixture([stored], new Map([[stored.source.sha256, bytes]]), { preparedIntentSha256: "b".repeat(64) });
    const { record } = await fixture.starts.reserveDirect({
      instance: { processInstanceId: "instance-1", definition: stored },
      locator: "private-direct-locator",
      intent: { protocol: "bpmn-direct-start-v1", intentSha256: "a".repeat(64) },
      startCommandBytes: serializeDefinitionVersionStartCommand(emptyStartCommand),
    });
    if (state === ConfirmedProcessInstanceState.Indeterminate) {
      const starting = await fixture.starts.compareAndSetState(record, ConfirmedProcessInstanceState.Starting);
      assert.ok(await fixture.starts.compareAndSetState(starting!, state));
    }

    const result = await fixture.service.start({ processId: "Process_A", version: 1, startId: "start" }, emptyStartCommand);

    // Only the reserved one was still to be sent.
    assert.deepEqual(result, {
      status: DefinitionVersionStartStatus.Started,
      created: state === ConfirmedProcessInstanceState.Reserved,
      contentCompared: true,
      instance: { processInstanceId: "instance-1", definition: stored },
    });
    assert.deepEqual(fixture.startCalls, []);
    assert.deepEqual(fixture.intentsAsked, ["a".repeat(64)]);
  });
}

test("requires a nonempty well-formed instance identity", async () => {
  const bytes = encoder.encode("identity-source");
  const stored = definition(1, "identity-source", "8".repeat(64), bytes);
  for (const invalidId of ["", "\ud800"] as const) {
    const fixture = createFixture([stored], new Map([[stored.source.sha256, bytes]]), {
      instanceId: invalidId,
    });
    await assert.rejects(
      fixture.service.start({ processId: "Process_A", version: 1, startId: "start" }, emptyStartCommand),
      /nonempty well-formed Unicode/u,
    );
    assert.deepEqual(fixture.startCalls, []);
  }
});

type MutableDefinition = {
  sourceOverlay: null;
  processId: string;
  version: number;
  source: {
    kind: "bpmnSource";
    id: string;
    sha256: string;
    byteLength: number;
    declaredEncoding: null;
    decodedAs: "UTF-8";
  };
  semanticProfile: string;
  startCapabilities: {
    messageStarts: Array<{
      startEventId: string;
      channel: {
        kind: "operationMessage";
        interfaceId: string;
        interfaceOperationId: string;
        messageId: string;
      };
    }>;
    timerStarts: Array<{ startEventId: string; durationMs: number }>;
  };
};

function definition(
  version: number,
  sourceId: string,
  digest: string,
  bytes: Uint8Array,
): DefinitionMetadata {
  return mutableDefinition(version, sourceId, digest, bytes);
}

function mutableDefinition(
  version: number,
  sourceId: string,
  digest: string,
  bytes: Uint8Array,
): MutableDefinition {
  return {
    processId: "Process_A",
    version,
    source: {
      kind: "bpmnSource",
      id: sourceId,
      sha256: digest,
      byteLength: bytes.byteLength,
      declaredEncoding: null,
      decodedAs: "UTF-8",
    },
    semanticProfile: `profile-v${version}`,
    startCapabilities: { messageStarts: [], timerStarts: [] },
    sourceOverlay: null,
  };
}

type StartFixtureOptions = Readonly<{
  instanceId?: string;
  resultStatus?:
    | typeof EngineDefinitionStartStatus.Started
    | typeof EngineDefinitionStartStatus.Rejected
    | typeof EngineDefinitionStartStatus.IntegrityFailure;
  failure?: Readonly<{ code: string; evidence: string }>;
  startGate?: Promise<void>;
  redirectExactGetToLatest?: boolean;
  startOnlyDrift?: boolean;
  /** Thrown by the prepared start, as a lost engine answer is; the description then answers `missing`. */
  startThrows?: Error;
  /** The intent the engine prepares for every start, by default `a` 64 times. */
  preparedIntentSha256?: string;
  startedDrift?: Readonly<{
    processInstanceId?: string;
    sourceId?: string;
    sourceSha256?: string;
    sourceByteLength?: number;
    processId?: string;
    semanticProfile?: string;
  }>;
}>;

function createFixture(
  definitions: ReadonlyArray<DefinitionMetadata>,
  artifacts: Map<string, Uint8Array>,
  options: StartFixtureOptions = {},
): Readonly<{
  artifactGets: string[];
  startReferences: DefinitionStartReference[];
  repositoryReferences: DefinitionReference[];
  service: DefinitionStartService;
  startCalls: DefinitionVersionStartRequest[];
  startEntered: Promise<void>;
  starts: InMemoryConfirmedProcessInstanceRepository;
  /** What each subscriber got of a confirmed instance. */
  delivered: Readonly<Record<"operate" | "work", unknown[]>>;
  /** The intents the engine was asked to make ready or to describe. */
  intentsAsked: string[];
}> {
  const starts = new InMemoryConfirmedProcessInstanceRepository();
  const intentsAsked: string[] = [];
  const delivered: Record<"operate" | "work", unknown[]> = { operate: [], work: [] };
  const repositoryReferences: DefinitionReference[] = [];
  const repository: DefinitionRepository = {
    allocateNext: async (_metadata: NewDefinitionMetadata) => {
      throw new Error("deployment is outside this fixture");
    },
    listLatest: async () => definitions.length === 0
      ? []
      : [definitions[definitions.length - 1]!],
    decisionFiles: async () => [], decisionsElsewhere: async () => [], listVersions: async (processId) => definitions.filter(
      (candidate) => candidate.processId === processId,
    ),
    get: async (reference) => {
      repositoryReferences.push({ ...reference });
      if (options.redirectExactGetToLatest === true) {
        return definitions[definitions.length - 1] ?? null;
      }
      return definitions.find(
        (candidate) =>
          candidate.processId === reference.processId &&
          candidate.version === reference.version,
      ) ?? null;
    },
  };
  const artifactGets: string[] = [];
  const artifactStore: ExactArtifactStore = {
    put: async (_request: ArtifactPutRequest): Promise<ArtifactPutResult> => ({
      status: ArtifactPutStatus.Stored,
    }),
    get: async (digest) => {
      artifactGets.push(digest);
      return artifacts.get(digest) ?? null;
    },
  };
  const startCalls: DefinitionVersionStartRequest[] = [];
  let markStartEntered = (): void => {};
  const startEntered = new Promise<void>((resolve) => {
    markStartEntered = resolve;
  });
  const starter: DefinitionVersionStarter = {
    prepareDefinitionVersion: async (request) => {
      startCalls.push({ ...request, bytes: Uint8Array.from(request.bytes) });
      const failure = options.failure ?? {
        code: "unsupportedHostShape",
        evidence: "rejected by host admission",
      };
      const common = {
        source: {
          kind: "bpmnSource",
          id: options.startOnlyDrift ? request.sourceId :
            options.startedDrift?.sourceId ?? request.sourceId,
          sha256: options.startOnlyDrift ? request.expectedSha256 :
            options.startedDrift?.sourceSha256 ?? request.expectedSha256,
          byteLength:
            options.startOnlyDrift ? request.bytes.byteLength :
              options.startedDrift?.sourceByteLength ?? request.bytes.byteLength,
          declaredEncoding: null,
          decodedAs: "UTF-8",
        },
        definition: {
        sourceOverlay: null,
          processId: options.startOnlyDrift ? request.expectedProcessId :
            options.startedDrift?.processId ?? request.expectedProcessId,
          semanticProfile:
            options.startOnlyDrift ? request.semanticProfile :
              options.startedDrift?.semanticProfile ?? request.semanticProfile,
        },
      } as const;
      switch (options.resultStatus ?? EngineDefinitionStartStatus.Started) {
        case EngineDefinitionStartStatus.Started:
          return {
            status: EngineDefinitionStartStatus.Admitted,
            ...common,
            processInstanceId:
              options.startOnlyDrift ? request.processInstanceId :
                options.startedDrift?.processInstanceId ?? request.processInstanceId,
            locator: "private-direct-locator",
            intent: {
              protocol: "bpmn-direct-start-v1",
              intentSha256: options.preparedIntentSha256 ?? "a".repeat(64),
            },
            deployment: testDeployment,
          };
        case EngineDefinitionStartStatus.Rejected:
          return {
            status: EngineDefinitionStartStatus.Rejected,
            ...common,
            failure: { ...failure },
          };
        case EngineDefinitionStartStatus.IntegrityFailure:
          return {
            status: EngineDefinitionStartStatus.IntegrityFailure,
            ...common,
            failure: { ...failure },
          };
      }
    },
    readyDefinitionVersionStart: async (request) => {
      intentsAsked.push(request.expectedIntent.intentSha256);
      return {
        status: DefinitionStartReadinessStatus.Ready,
        send: async () => {
          markStartEntered();
          await options.startGate;
          if (options.startThrows !== undefined) throw options.startThrows;
          return {
            status: EngineDefinitionStartStatus.Started,
            source: {
              kind: "bpmnSource",
              id: options.startedDrift?.sourceId ?? request.sourceId,
              sha256: options.startedDrift?.sourceSha256 ?? request.expectedSha256,
              byteLength:
                options.startedDrift?.sourceByteLength ?? request.bytes.byteLength,
              declaredEncoding: null,
              decodedAs: "UTF-8",
            },
            definition: {
              sourceOverlay: null,
              processId: options.startedDrift?.processId ?? request.expectedProcessId,
              semanticProfile:
                options.startedDrift?.semanticProfile ?? request.semanticProfile,
            },
            processInstanceId:
              options.startedDrift?.processInstanceId ?? request.processInstanceId,
          };
        },
      };
    },
    describeDefinitionVersionStart: async ({ expectedIntent }) => {
      intentsAsked.push(expectedIntent!.intentSha256);
      return { status: (options.startThrows === undefined ? "matching" : "missing") as DefinitionStartDescriptionResult["status"] };
    },
    startDefinitionVersion: async () => {
      throw new Error("legacy direct start is outside this fixture");
    },
  };
  const startReferences: DefinitionStartReference[] = [];
  const service = new DefinitionStartService(
    starter,
    artifactStore,
    repository,
    (reference) => {
      startReferences.push(reference);
      return options.instanceId ?? "instance-1";
    },
    new ConfirmedProcessInstancePublicationService({
      reportFailure: () => undefined,
      repository: starts,
      operate: { recordConfirmedProcessInstance: async (publication) => { delivered.operate.push(publication); } },
      work: { recordConfirmedProcessInstance: async (publication) => { delivered.work.push(publication); } },
    }),
  );
  return {
    delivered,
    artifactGets,
    startReferences,
    repositoryReferences,
    service,
    startCalls,
    startEntered,
    starts,
    intentsAsked,
  };
}
