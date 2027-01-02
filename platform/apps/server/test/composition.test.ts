import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { createServer } from "node:http";
import { mkdir, mkdtemp, readFile, rm, stat, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";
import { test } from "node:test";

import {
  AuditSearchService,
  SqliteAuditRepository,
} from "@bpmn-lean/platform-audit";
import {
  claimedTasksPath,
  decodeProcessInstanceSearchPage,
  decodePublicIncidentSnapshot,
  decodeResolvedBpmnDiagramPresentation,
  decodeWorkAuditPage,
  decodeWorkTaskSnapshot,
  DefinitionDeployStatus,
  definitionScheduleOccurrencesPath,
  definitionSchedulePath,
  definitionVersionStartPath,
  definitionSchedulesPath,
  DiagnosedFailure,
  FailureDiagnosis,
  freedClaimPath,
  historyLossesPath,
  incidentsPath,
  messageStartPublicationPath,
  mePath,
  personHeaderName,
  processInstancesPath,
  stoppedInstancesPath,
  unknownInstancesPath,
  workAuditPath,
  workTaskClaimPath,
  workTaskCompletionPath,
  workTaskPath,
  workTasksPath,
} from "@bpmn-lean/platform-contracts";
import type { InternalFailureReport } from "@bpmn-lean/platform-contracts";
import { createMemoryEngineHostRuntime, sendingOnce } from "@bpmn-lean/platform-engine-gateway/testing";
import {
  createPlatformServer,
} from "@bpmn-lean/platform-server";
import {
  SqliteWorkRepository,
  WorkAuditOutboxService,
} from "@bpmn-lean/platform-work";

const messageStartSourcePath = new URL("../../../../scenarios/message-start-event/process.bpmn", import.meta.url);
const timerStartSourcePath = new URL("../../../../scenarios/timer-start-event/process.bpmn", import.meta.url);
const profilePath = new URL("../../../../profiles/cibseven-2.2.0/profile.json", import.meta.url);
const metadataSourcePath = new URL(
  "../../../../scenarios/user-task-assignment-form-metadata/process.bpmn",
  import.meta.url,
);

test("composes the definition route and closes its HTTP and SQLite owners idempotently", () => sendingOnce(async () => {
  const dataDirectory = await mkdtemp(join(tmpdir(), "bpmn-lean-server-"));
  const port = await allocatePort();
  const origin = `http://127.0.0.1:${port}`;
  const runtime = await createPlatformServer({
    host: "127.0.0.1",
    port,
    publicOrigin: origin,
    dataDirectory,
    maxSourceBytes: 1024,
    temporalAddress: "127.0.0.1:7233",
    temporalTls: null,
    temporalNamespace: "default",
    temporalTaskQueue: "bpmn-semantic",
    temporalConnectTimeoutMs: 5000,
    engineDeployment: { profiles: {}, servedRequirements: { timers: true, messages: true, effects: true, userTasks: true, calls: true } },
    fakeActorId: "demo-user",
    fakeActorGroups: ["reviewers", "operators"],
    operationsGroupId: "operators",
    maxWorkProcesses: 100,
    maxWorkTasks: 1000,
  });
  try {
    assert.equal(await runtime.listen(), origin);
    const response = await fetch(`${origin}/api/v1/definitions`, {
      signal: AbortSignal.timeout(1_000),
    });
    assert.equal(response.status, 200);
    assert.deepEqual(await response.json(), { definitions: [] });
    const ready = await fetch(`${origin}/readyz`, { signal: AbortSignal.timeout(1_000) });
    assert.deepEqual([ready.status, await ready.text()], [200, ""]);
    const me = await fetch(`${origin}${mePath()}`, { headers: { "Bpmn-Gateway-Person": "Anna" }, signal: AbortSignal.timeout(1_000) });
    assert.deepEqual([me.status, me.headers.get(personHeaderName), await me.json()], [200, "demo-user", {
      person: "demo-user", groups: ["operators", "reviewers"], isOperator: true, signIn: { kind: "singleUser" },
    }]);
    const processInstances = await fetch(
      `${origin}/api/v1/process-instances`,
      { signal: AbortSignal.timeout(1_000) },
    );
    assert.equal(processInstances.status, 200);
    assert.deepEqual(await processInstances.json(), {
      instances: [],
      takenUp: [], released: [], businessKeys: [], startedBy: [], nextCursor: null,
    });
    const execution = await fetch(
      `${origin}/api/v1/process-instances/missing/execution?afterRevision=0`,
      { signal: AbortSignal.timeout(1_000) },
    );
    assert.equal(execution.status, 404);
    assert.deepEqual(await execution.json(), {
      error: {
        code: "notFound",
        message: "The Process instance was not found.",
      },
    });
    const metrics = await fetch(
      `${origin}/api/v1/definitions/missing/versions/1/flow-node-metrics`,
      { signal: AbortSignal.timeout(1_000) },
    );
    assert.equal(metrics.status, 404);
    assert.deepEqual(await metrics.json(), {
      error: {
        code: "notFound",
        message: "The definition version was not found.",
      },
    });
    const incidents = await fetch(
      `${origin}/api/v1/incidents`,
      { signal: AbortSignal.timeout(1_000) },
    );
    assert.equal(incidents.status, 200);
    assert.deepEqual(await incidents.json(), { incidents: [] });
    const incidentAudit = await fetch(
      `${origin}/api/v1/incident-audit`,
      { signal: AbortSignal.timeout(1_000) },
    );
    assert.equal(incidentAudit.status, 200);
    assert.deepEqual(await incidentAudit.json(), {
      events: [],
      nextCursor: null,
      marks: [],
      completeness: { comparison: "oneRecordRead", damaged: 0, missing: 0, notCopied: 0 },
    });
    const tasks = await fetch(
      `${origin}/api/v1/work-tasks`,
      { signal: AbortSignal.timeout(1_000) },
    );
    assert.equal(tasks.status, 200);
    assert.deepEqual(await tasks.json(), { tasks: [] });
    const audit = await fetch(
      `${origin}/api/v1/work-audit`,
      { signal: AbortSignal.timeout(1_000) },
    );
    assert.equal(audit.status, 200);
    assert.deepEqual(await audit.json(), {
      events: [],
      nextCursor: null,
      marks: [],
      completeness: { comparison: "oneRecordRead", damaged: 0, missing: 0, notCopied: 0 },
    });
    const schedules = await fetch(
      `${origin}/api/v1/definitions/missing/versions/1/schedules`,
      { signal: AbortSignal.timeout(1_000) },
    );
    assert.equal(schedules.status, 404);
    assert.deepEqual(await schedules.json(), {
      error: {
        code: "notFound",
        message: "The definition version was not found.",
      },
    });
    const publication = await fetch(
      `${origin}/api/v1/message-start-publications/missing`,
      { signal: AbortSignal.timeout(1_000) },
    );
    assert.equal(publication.status, 404);
    assert.deepEqual(await publication.json(), {
      error: {
        code: "notFound",
        message: "The Message Start publication was not found. If its request was sent, it may still be under way, also at another server. Send the same PUT again, with the same publication ID: that tells what became of it, whereas another ID can start a second instance.",
      },
    });
    const correlatedMessages = await fetch(
      `${origin}/api/v1/definitions/missing/versions/1/correlated-messages`,
      { signal: AbortSignal.timeout(1_000) },
    );
    assert.equal(correlatedMessages.status, 404);
    assert.deepEqual(await correlatedMessages.json(), {
      error: {
        code: "notFound",
        message: "The definition version was not found.",
      },
    });

    await Promise.all([runtime.close(), runtime.close()]);
    await runtime.close();
    const database = await readFile(join(dataDirectory, "definitions.sqlite"));
    assert.ok(database.byteLength > 0);
    const processInstanceDatabase = await readFile(
      join(dataDirectory, "process-instances.sqlite"),
    );
    assert.ok(processInstanceDatabase.byteLength > 0);
    const workDatabase = await readFile(join(dataDirectory, "work.sqlite"));
    assert.ok(workDatabase.byteLength > 0);
    const auditDatabase = await readFile(join(dataDirectory, "audit.sqlite"));
    assert.ok(auditDatabase.byteLength > 0);
    const incidentAuditDatabase = await readFile(
      join(dataDirectory, "incident-audit.sqlite"),
    );
    assert.ok(incidentAuditDatabase.byteLength > 0);
    await assert.rejects(runtime.listen(), /runtime is closed/u);
  } finally {
    await runtime.close();
    await rm(dataDirectory, { recursive: true, force: true });
  }
}));

test("serves a generated presentation while retaining exact admitted M3 source", async () => {
  const dataDirectory = await mkdtemp(join(tmpdir(), "bpmn-lean-presentation-"));
  const port = await allocatePort();
  const origin = `http://127.0.0.1:${port}`;
  const sourceBytes = await readFile(metadataSourcePath);
  // Deploying registers the version with the engine, so this composition runs on the in-process engine host.
  const runtime = await createPlatformServer(
    platformConfig(origin, port, dataDirectory),
    { engineHostRuntime: createMemoryEngineHostRuntime({ taskQueue: "bpmn-semantic" }) },
  );
  try {
    assert.equal(await runtime.listen(), origin);
    const deploy = await fetch(
      `${origin}/api/v1/definitions?sourceId=m3.bpmn&semanticProfile=cibseven-2.2.0`,
      {
        method: "POST",
        headers: { "content-type": "application/bpmn+xml" },
        body: sourceBytes,
        signal: AbortSignal.timeout(2_000),
      },
    );
    assert.equal(deploy.status, 201);
    const deployed = await deploy.json() as Readonly<{
      status: string;
      definition: Readonly<{ processId: string; version: number }>;
    }>;
    assert.equal(deployed.status, DefinitionDeployStatus.Deployed);

    const presentationResponse = await fetch(
      `${origin}/api/v1/definitions/${deployed.definition.processId}/versions/${deployed.definition.version}/presentation`,
      { signal: AbortSignal.timeout(2_000) },
    );
    assert.equal(presentationResponse.status, 200);
    const presentation = decodeResolvedBpmnDiagramPresentation(
      await presentationResponse.json(),
    );
    assert.equal(presentation.provenance.kind, "generated");
    assert.match(presentation.presentationBpmnXml, /<bpmndi:BPMNDiagram\b/u);

    const sourceResponse = await fetch(
      `${origin}/api/v1/definitions/${deployed.definition.processId}/versions/${deployed.definition.version}/source`,
      { signal: AbortSignal.timeout(2_000) },
    );
    assert.deepEqual(Buffer.from(await sourceResponse.arrayBuffer()), sourceBytes);
  } finally {
    await runtime.close();
    await rm(dataDirectory, { recursive: true, force: true });
  }
});

test("reports an unexpected request failure through the composed reporter while answering the generic 500", async () => {
  const dataDirectory = await mkdtemp(join(tmpdir(), "bpmn-lean-internal-failure-"));
  const port = await allocatePort();
  const origin = `http://127.0.0.1:${port}`;
  const reports: InternalFailureReport[] = [];
  const webAssetDirectory = join(dataDirectory, "web");
  await mkdir(webAssetDirectory);
  await writeFile(join(webAssetDirectory, "index.html"), "<head></head>");
  const runtime = await createPlatformServer(
    { ...platformConfig(origin, port, dataDirectory), webAssetDirectory },
    {
      engineHostRuntime: createMemoryEngineHostRuntime({ taskQueue: "bpmn-semantic" }),
      reportInternalFailure: (report) => reports.push(report),
    },
  );
  try {
    assert.equal(await runtime.listen(), origin);
    const deploy = await fetch(
      `${origin}/api/v1/definitions?sourceId=m3.bpmn&semanticProfile=cibseven-2.2.0`,
      {
        method: "POST",
        headers: { "content-type": "application/bpmn+xml" },
        body: await readFile(metadataSourcePath),
        signal: AbortSignal.timeout(2_000),
      },
    );
    assert.equal(deploy.status, 201);
    const { definition } = await deploy.json() as Readonly<{
      definition: Readonly<{ processId: string; version: number }>;
    }>;
    assert.equal(reports.length, 0);

    // The retained artifact is the one collaborator whose loss no route can answer except with an internal failure.
    await rm(join(dataDirectory, "artifacts"), { recursive: true });
    const sourcePath = `/api/v1/definitions/${definition.processId}/versions/${definition.version}/source`;
    const response = await fetch(`${origin}${sourcePath}`, {
      signal: AbortSignal.timeout(2_000),
    });

    assert.equal(response.status, 500);
    assert.equal(response.headers.get("bpmn-web-build"), createHash("sha256").update("<head></head>").digest("hex"));
    assert.deepEqual(await response.json(), {
      error: {
        code: "internalFailure",
        message: "The definition request could not be completed.",
      },
    });
    assert.equal(reports.length, 1);
    assert.equal(reports[0]!.route, "DefinitionHttpRoutes");
    assert.equal(reports[0]!.method, "GET");
    assert.equal(reports[0]!.path, sourcePath);
    assert.ok(reports[0]!.error instanceof Error);
  } finally {
    await runtime.close();
    await rm(dataDirectory, { recursive: true, force: true });
  }
});

test("lists and claims the readable tasks beside one Product 2 cannot present, which only operations are told of", async () => {
  const profile = JSON.parse(await readFile(profilePath, "utf8")) as Readonly<{ id: string; bpmn: Readonly<{ relationships: string[] }> }>;
  for (const fakeActorGroups of [["reviewers", "operators"], ["reviewers"]]) {
    const dataDirectory = await mkdtemp(join(tmpdir(), "bpmn-lean-unpresentable-task-"));
    const port = await allocatePort();
    const origin = `http://127.0.0.1:${port}`;
    const reports: InternalFailureReport[] = [];
    const base = platformConfig(origin, port, dataDirectory);
    const engineHostRuntime = createMemoryEngineHostRuntime({ taskQueue: "bpmn-semantic" });
    const serverFor = async (groups: readonly string[]) => await createPlatformServer(
      { ...base, fakeActorGroups: groups, engineDeployment: { ...base.engineDeployment, profiles: { [profile.id]: profile.bpmn.relationships } } },
      { engineHostRuntime, reportInternalFailure: (report) => reports.push(report) },
    );
    // Only the operations group deploys.
    let runtime = await serverFor(["operators"]);
    const send = async (method: string, path: string, body?: string, contentType = "application/json") => {
      const response = await fetch(`${origin}${path}`, {
        method,
        ...(body === undefined ? {} : { headers: { "content-type": contentType }, body }),
        signal: AbortSignal.timeout(2_000),
      });
      return { status: response.status, body: await response.json() as unknown };
    };
    const startWith = async (processId: string, assignment: string): Promise<string> => {
      const deployed = await send("POST", `/api/v1/definitions?sourceId=${processId}.bpmn&semanticProfile=${profile.id}`, `<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="Definitions" targetNamespace="urn:test:assignment">
          <bpmn:process id="${processId}" isExecutable="true">
            <bpmn:startEvent id="Start"/><bpmn:userTask id="Review" name="Review" ${assignment}/><bpmn:endEvent id="End"/>
            <bpmn:sequenceFlow id="In" sourceRef="Start" targetRef="Review"/><bpmn:sequenceFlow id="Out" sourceRef="Review" targetRef="End"/>
          </bpmn:process>
        </bpmn:definitions>`, "application/bpmn+xml");
      assert.equal(deployed.status, 201, JSON.stringify(deployed.body));
      const started = await send("PUT", definitionVersionStartPath(processId, 1, "start"), JSON.stringify({ initialVariables: [] }));
      assert.equal(started.status, 201, JSON.stringify(started.body));
      return (started.body as Readonly<{ instance: Readonly<{ processInstanceId: string }> }>).instance.processInstanceId;
    };
    try {
      await runtime.listen();
      const assigned = await startWith("Assigned_Process", `camunda:candidateUsers="mary"`);
      const readable = await startWith("Readable_Process", `camunda:candidateGroups="reviewers"`);
      await runtime.close();
      runtime = await serverFor(fakeActorGroups);
      await runtime.listen();

      const listed = await send("GET", workTasksPath());
      assert.equal(listed.status, 200, JSON.stringify(listed.body));
      const { tasks, unsupportedTasks } = decodeWorkTaskSnapshot(listed.body);
      assert.deepEqual(tasks.map(({ task }) => task.id.processInstanceId), [readable]);
      assert.deepEqual(unsupportedTasks?.map(({ hostingInstance, entry }) => [hostingInstance.processInstanceId, entry]),
        fakeActorGroups.includes("operators")
          ? [[assigned, { processInstanceId: assigned, elementId: "Review", reason: "candidateUsers" }]]
          : undefined);
      assert.equal(JSON.stringify(listed.body).includes("mary"), false);

      const claimed = await send("PUT", workTaskClaimPath(tasks[0]!.task.id), JSON.stringify({ actionId: "claim-1", expectedGeneration: 0 }));
      assert.equal(claimed.status, 201, JSON.stringify(claimed.body));
      const hidden = await send("GET", workTaskPath({ processInstanceId: assigned, elementId: "Review", activation: 1 }));
      assert.equal(hidden.status, 404);

      const taskId = tasks[0]!.task.id;
      const held = await send("GET", claimedTasksPath("demo-user"));
      const free = async () => await send("PUT", freedClaimPath("free-1"), JSON.stringify({ taskId, heldBy: "demo-user", generation: 1 }));
      if (fakeActorGroups.includes("operators")) {
        assert.deepEqual(decodeWorkTaskSnapshot(held.body).tasks.map(({ task, claim }) => [task.id, claim?.actorId]), [[taskId, "demo-user"]]);
        const freed = { status: 200, body: { taskId, claimGeneration: 2, released: true, heldBy: "demo-user" } };
        assert.deepEqual([await free(), await free()], [freed, freed]);
        assert.deepEqual(decodeWorkTaskSnapshot((await send("GET", claimedTasksPath())).body).tasks, []);
      } else {
        assert.deepEqual([held.status, (await free()).status], [403, 403]);
        assert.equal(decodeWorkTaskSnapshot((await send("GET", workTasksPath())).body).tasks[0]?.claim?.actorId, "demo-user");
      }
      assert.deepEqual(reports, []);
    } finally {
      await runtime.close();
      await rm(dataDirectory, { recursive: true, force: true });
    }
  }
});

test("publishes a Message start to a deployed version on the in-process engine host", async () => {
  const dataDirectory = await mkdtemp(join(tmpdir(), "bpmn-lean-message-start-"));
  const port = await allocatePort();
  const origin = `http://127.0.0.1:${port}`;
  const runtime = await createPlatformServer(
    platformConfig(origin, port, dataDirectory),
    { engineHostRuntime: createMemoryEngineHostRuntime({ taskQueue: "bpmn-semantic" }) },
  );
  try {
    assert.equal(await runtime.listen(), origin);
    const deploy = await fetch(
      `${origin}/api/v1/definitions?sourceId=message-start.bpmn&semanticProfile=cibseven-2.2.0`,
      {
        method: "POST",
        headers: { "content-type": "application/bpmn+xml" },
        body: await readFile(messageStartSourcePath),
        signal: AbortSignal.timeout(2_000),
      },
    );
    assert.equal(deploy.status, 201);
    const { definition } = await deploy.json() as Readonly<{
      definition: Readonly<{ processId: string; version: number; startCapabilities: Readonly<{ messageStarts: readonly unknown[] }> }>;
    }>;
    const publication = await fetch(`${origin}${messageStartPublicationPath("publication-1")}`, {
      method: "PUT",
      headers: { accept: "application/json", "content-type": "application/json" },
      body: JSON.stringify({
        definition: { processId: definition.processId, version: definition.version },
        messageStart: definition.startCapabilities.messageStarts[0],
      }),
      signal: AbortSignal.timeout(2_000),
    });
    assert.equal(publication.status, 201, await publication.clone().text());
  } finally {
    await runtime.close();
    await rm(dataDirectory, { recursive: true, force: true });
  }
});

test("a restarted server decides a completion whose answer was lost before anyone asks again", async () => {
  const dataDirectory = await mkdtemp(join(tmpdir(), "bpmn-lean-completion-recovery-"));
  const port = await allocatePort();
  const origin = `http://127.0.0.1:${port}`;
  const engineHostRuntime = createMemoryEngineHostRuntime({ taskQueue: "bpmn-semantic" });
  const { processes } = engineHostRuntime.host;
  const command = processes.command.bind(processes);
  const sent: (string | undefined)[] = [];
  let lose = true;
  Object.defineProperty(processes, "command", {
    value: async (...[workflowId, stimulus, updateId]: Parameters<typeof command>) => {
      sent.push(updateId);
      const result = await command(workflowId, stimulus, updateId);
      if (lose) throw new Error("the answer was lost");
      return result;
    },
  });
  const request = async (method: string, path: string, body?: unknown) => {
    const response = await fetch(`${origin}${path}`, {
      method,
      headers: { accept: "application/json", ...(body === undefined ? {} : { "content-type": "application/json" }) },
      ...(body === undefined ? {} : { body: JSON.stringify(body) }),
      signal: AbortSignal.timeout(2_000),
    });
    return { status: response.status, body: await response.json() };
  };
  const base = platformConfig(origin, port, dataDirectory);
  // Only the catalog's own selection installs a submitted form value that the task maps to no output.
  const profile = JSON.parse(await readFile(profilePath, "utf8")) as Readonly<{ id: string; bpmn: Readonly<{ relationships: string[] }> }>;
  const config = { ...base, engineDeployment: { ...base.engineDeployment, profiles: { [profile.id]: profile.bpmn.relationships } } };
  let runtime = await createPlatformServer(config, { engineHostRuntime });
  try {
    await runtime.listen();
    const deploy = await fetch(`${origin}/api/v1/definitions?sourceId=m3.bpmn&semanticProfile=cibseven-2.2.0`, {
      method: "POST",
      headers: { "content-type": "application/bpmn+xml" },
      body: await readFile(metadataSourcePath),
      signal: AbortSignal.timeout(2_000),
    });
    assert.equal(deploy.status, 201, await deploy.clone().text());
    const { definition } = await deploy.json() as Readonly<{ definition: Readonly<{ processId: string; version: number }> }>;
    const started = await request("PUT", definitionVersionStartPath(definition.processId, definition.version, "start"), { initialVariables: [] });
    assert.equal(started.status, 201, JSON.stringify(started.body));
    const listed = await request("GET", workTasksPath());
    assert.equal(listed.status, 200, JSON.stringify(listed.body));
    const [open] = decodeWorkTaskSnapshot(listed.body).tasks;
    assert.ok(open !== undefined);
    const claimed = await request("PUT", workTaskClaimPath(open.task.id), { actionId: "claim-1", expectedGeneration: 0 });
    assert.equal(claimed.status, 201, JSON.stringify(claimed.body));
    const completion = {
      taskId: open.task.id,
      expectedClaimGeneration: 1,
      submittedValues: [{ key: "approved", value: { kind: "boolean", value: true } }],
    };
    const uncertain = await request("PUT", workTaskCompletionPath("complete-1"), completion);
    assert.deepEqual([uncertain.status, (uncertain.body as { state: unknown }).state], [202, "indeterminate"]);
    await runtime.close();

    lose = false;
    runtime = await createPlatformServer(config, { engineHostRuntime });
    await runtime.listen();
    assert.equal(sent.length, 2);
    assert.equal(sent[1], sent[0]);
    assert.deepEqual(
      decodeWorkAuditPage((await request("GET", workAuditPath())).body).events.map(({ actorId, action }) => [actorId, action.outcome]),
      ["claimed", "reserved", "indeterminate", "committed"].map((outcome) => ["demo-user", outcome]),
    );
    assert.deepEqual(await request("PUT", workTaskCompletionPath("complete-1"), completion), {
      status: 200,
      body: { state: "committed", actionId: "complete-1", taskId: open.task.id },
    });
    assert.equal(sent.length, 2);
  } finally {
    await runtime.close();
    await rm(dataDirectory, { recursive: true, force: true });
  }
});

// The population refuses the sending, not the version: a fresh population registers the same one.
test("a server whose population another version made starts, tells its operator so and keeps the deployed version pending", { timeout: 20_000 }, async () => {
  const dataDirectory = await mkdtemp(join(tmpdir(), "bpmn-lean-registration-recovery-"));
  const port = await allocatePort();
  const origin = `http://127.0.0.1:${port}`;
  const memory = createMemoryEngineHostRuntime({ taskQueue: "bpmn-semantic", now: Date.now });
  let otherVersion = true;
  const { population } = memory.host;
  const engineHostRuntime = { ...memory, host: { ...memory.host, population: {
    ...population,
    registerDeployment: async (request: Parameters<typeof population.registerDeployment>[0]) =>
      otherVersion ? { refused: "host.population.configurationConflict" } : await population.registerDeployment(request),
  } } };
  const reports: InternalFailureReport[] = [];
  const overrides = { engineHostRuntime, reportInternalFailure: (report: InternalFailureReport) => { reports.push(report); } };
  const versions = async (): Promise<number> => {
    const response = await fetch(`${origin}/api/v1/definitions`, { headers: { accept: "application/json" }, signal: AbortSignal.timeout(2_000) });
    return (await response.json() as Readonly<{ definitions: readonly unknown[] }>).definitions.length;
  };
  let runtime = await createPlatformServer(platformConfig(origin, port, dataDirectory), overrides);
  try {
    await runtime.listen();
    const deploy = await fetch(`${origin}/api/v1/definitions?sourceId=timer.bpmn&semanticProfile=cibseven-2.2.0`, {
      method: "POST",
      headers: { "content-type": "application/bpmn+xml" },
      body: await readFile(timerStartSourcePath),
      signal: AbortSignal.timeout(2_000),
    });
    const { error } = await deploy.json() as Readonly<{ error: Readonly<{ code: string; message: string }> }>;
    assert.deepEqual([deploy.status, error.code], [409, "versionPending"]);
    assert.match(error.message, /^Version 1 of `\w+` is saved\. The engine has not taken it yet, and waiting alone does not change that: whoever operates this platform has to look at its log\. Do not send the file again\.$/u);
    assert.equal(await versions(), 1);
    await runtime.close();
    runtime = await createPlatformServer(platformConfig(origin, port, dataDirectory), overrides);
    await runtime.listen();
    assert.equal(await versions(), 1);
    // The log names a failure with its causes: a deployment's is that its version stays pending, and why.
    const causes = (error: unknown): unknown[] => error instanceof Error ? [error, ...causes(error.cause)] : [];
    assert.deepEqual(reports.map(({ route, error }) => [route, causes(error).find((cause) => cause instanceof DiagnosedFailure)?.diagnosis]),
      [["DefinitionHttpRoutes", FailureDiagnosis.EnginePopulationOtherVersion], ["definitionRegistrationRecovery", FailureDiagnosis.EnginePopulationOtherVersion]]);
    await runtime.close();
    assert.equal((await population.deployments()).length, 0);
    otherVersion = false;
    runtime = await createPlatformServer(platformConfig(origin, port, dataDirectory), overrides);
    assert.equal((await population.deployments()).length, 1);
    assert.equal(reports.length, 2);
  } finally {
    await runtime.close();
    await rm(dataDirectory, { recursive: true, force: true });
  }
});

test("a server starts after the engine compiles a scheduled version otherwise, and reports a Schedule it cannot recover", async () => {
  const dataDirectory = await mkdtemp(join(tmpdir(), "bpmn-lean-schedule-recovery-"));
  const port = await allocatePort();
  const origin = `http://127.0.0.1:${port}`;
  // The engine deploys an hour ahead of the server's clock, so the occurrence stays in the future.
  const memory = createMemoryEngineHostRuntime({ taskQueue: "bpmn-semantic", now: () => Date.now() + 3_600_000 });
  let isTaken = false;
  const engineHostRuntime = { ...memory, host: { ...memory.host, schedules: {
    ...memory.host.schedules,
    describe: async (scheduleId: string) => {
      const stored = await memory.host.schedules.describe(scheduleId);
      return stored !== null && isTaken ? { ...stored, taskQueue: "another" } : stored;
    },
  } } };
  const request = async (method: string, path: string, body?: unknown) => {
    const response = await fetch(`${origin}${path}`, {
      method,
      headers: { accept: "application/json", ...(body === undefined ? {} : { "content-type": "application/json" }) },
      ...(body === undefined ? {} : { body: JSON.stringify(body) }),
      signal: AbortSignal.timeout(2_000),
    });
    return { status: response.status, body: await response.json() as Record<string, unknown> };
  };
  const reports: InternalFailureReport[] = [];
  const told: unknown[] = [];
  const overrides = {
    engineHostRuntime, reportInternalFailure: (report: InternalFailureReport) => { reports.push(report); },
    reportServiceFailure: (family: string, error: unknown) => { told.push([family, error instanceof DiagnosedFailure ? error.diagnosis : error]); },
  };
  const config = platformConfig(origin, port, dataDirectory);
  const changed = { ...config, engineDeployment: { ...config.engineDeployment, profiles: { "cibseven-2.2.0": ["CIB-OP-0016"] } } };
  let runtime = await createPlatformServer(config, overrides);
  try {
    await runtime.listen();
    const deploy = await fetch(`${origin}/api/v1/definitions?sourceId=timer.bpmn&semanticProfile=cibseven-2.2.0`, {
      method: "POST",
      headers: { "content-type": "application/bpmn+xml" },
      body: await readFile(timerStartSourcePath),
      signal: AbortSignal.timeout(2_000),
    });
    assert.equal(deploy.status, 201, await deploy.clone().text());
    const { definition } = await deploy.json() as Readonly<{ definition: Readonly<{ processId: string }> }>;
    const { processId } = definition;
    const schedule = definitionSchedulePath(processId, 1, "one");
    const { occurrences } = (await request("GET", definitionScheduleOccurrencesPath(processId, 1))).body as { occurrences: { dueAt: string }[] };
    const created = await request("PUT", schedule, { dueAt: occurrences[0]?.dueAt });
    assert.deepEqual([created.status, created.body.status], [201, "scheduled"], JSON.stringify(created.body));
    await runtime.close();

    isTaken = true;
    runtime = await createPlatformServer(changed, overrides);
    await runtime.listen();
    assert.deepEqual(reports.map((report) => [report.route, report.method]), [["definitionScheduleRecovery", "START"]]);
    const listed = async () => {
      const { status, body } = await request("GET", definitionSchedulesPath(processId, 1));
      return [status, (body.schedules as Record<string, unknown>[]).map((entry) => [entry.scheduleId, entry.status, entry.cancelling])];
    };
    assert.deepEqual(await listed(), [200, [["one", "idTaken", false]]]);
    const refused = await request("DELETE", schedule);
    assert.deepEqual([refused.status, (refused.body.error as Record<string, unknown>).code], [409, "scheduleIdTaken"]);
    assert.deepEqual(await listed(), [200, [["one", "idTaken", true]]]);
    assert.deepEqual(told, Array.from({ length: 3 }, () => ["definitionSchedule", FailureDiagnosis.PlannedStartIdTaken]));
    await runtime.close();

    isTaken = false;
    runtime = await createPlatformServer(changed, overrides);
    await runtime.listen();
    const cancelled = await request("GET", schedule);
    assert.deepEqual([cancelled.status, cancelled.body.status], [200, "cancelled"]);
    assert.equal(reports.length, 1, "a request that meets the taken ID is no internal failure");
  } finally {
    await runtime.close();
    await rm(dataDirectory, { recursive: true, force: true });
  }
});

test("stored starts and a pending version that cannot be read are reported once each, and every other row is recovered", async () => {
  const dataDirectory = await mkdtemp(join(tmpdir(), "bpmn-lean-unreadable-start-"));
  const port = await allocatePort();
  const origin = `http://127.0.0.1:${port}`;
  const reports: InternalFailureReport[] = [];
  const overrides = {
    engineHostRuntime: createMemoryEngineHostRuntime({ taskQueue: "bpmn-semantic", now: () => Date.now() + 3_600_000 }),
    reportInternalFailure: (report: InternalFailureReport) => { reports.push(report); },
  };
  const request = async (method: string, path: string, body?: unknown) => {
    const response = await fetch(`${origin}${path}`, {
      method,
      headers: { accept: "application/json", ...(body === undefined ? {} : { "content-type": "application/json" }) },
      ...(body === undefined ? {} : { body: JSON.stringify(body) }),
      signal: AbortSignal.timeout(2_000),
    });
    const answer = await response.json() as Record<string, any>;
    assert.ok(response.ok, `${method} ${path}: ${JSON.stringify(answer)}`);
    return answer;
  };
  const deploy = async (source: URL) => {
    const response = await fetch(`${origin}/api/v1/definitions?sourceId=source.bpmn&semanticProfile=cibseven-2.2.0`, {
      method: "POST",
      headers: { "content-type": "application/bpmn+xml" },
      body: await readFile(source),
      signal: AbortSignal.timeout(2_000),
    });
    assert.equal(response.status, 201, await response.clone().text());
    return (await response.json() as Record<string, any>).definition;
  };
  let runtime = await createPlatformServer(platformConfig(origin, port, dataDirectory), overrides);
  try {
    await runtime.listen();
    const { processId } = await deploy(metadataSourcePath);
    const started: string[] = [];
    for (let start = 0; start < 5; start += 1) {
      started.push((await request("PUT", definitionVersionStartPath(processId, 1, `start-${started.length}`), { initialVariables: [] })).instance.processInstanceId);
    }
    const [unreadable = "", unreadableConfirmed = "", reserved = "", undelivered = "", unknownToOperate = ""] = started.toSorted();
    const timer = await deploy(timerStartSourcePath);
    const { occurrences } = await request("GET", definitionScheduleOccurrencesPath(timer.processId, 1));
    await request("PUT", definitionSchedulePath(timer.processId, 1, "one"), { dueAt: occurrences[0].dueAt });
    await deploy(timerStartSourcePath);
    const message = await deploy(messageStartSourcePath);
    await request("PUT", messageStartPublicationPath("one"), {
      definition: { processId: message.processId, version: 1 },
      messageStart: message.startCapabilities.messageStarts[0],
    });
    await runtime.close();

    const operate = new DatabaseSync(join(dataDirectory, "process-instances.sqlite"));
    const inOperate = () => operate.prepare("SELECT process_instance_id FROM process_instances").all().map((row) => row.process_instance_id);
    const database = new DatabaseSync(join(dataDirectory, "definitions.sqlite"));
    const stored = (processInstanceId: string) =>
      ({ ...database.prepare("SELECT * FROM confirmed_process_instances WHERE process_instance_id = ?").get(processInstanceId) });
    try {
      database.prepare("UPDATE confirmed_process_instances SET state = 'reserved' WHERE process_instance_id IN (?, ?)").run(unreadable, reserved);
      database.prepare("UPDATE confirmed_process_instances SET direct_intent_json = '{}' WHERE process_instance_id IN (?, ?)").run(unreadable, unreadableConfirmed);
      database.prepare("UPDATE confirmed_process_instances SET operate_pending = 1, work_pending = 1 WHERE process_instance_id = ?").run(undelivered);
      database.exec("UPDATE definition_schedules SET state = 'creatingHost'; UPDATE message_start_publications SET state = 'reserved'");
      operate.prepare("DELETE FROM process_instances WHERE process_instance_id = ?").run(unknownToOperate);
      assert.ok(!inOperate().includes(unknownToOperate));
      database.exec("DELETE FROM definition_engine_registrations");
      database.prepare("UPDATE definition_versions SET start_capabilities_json = '{}' WHERE process_id = ? AND version = 2").run(timer.processId);
      const damaged = [unreadable, unreadableConfirmed].map(stored);

      runtime = await createPlatformServer(platformConfig(origin, port, dataDirectory), overrides);
      await runtime.listen();
      assert.deepEqual(reports.map(({ route, error }) => [route, error instanceof DiagnosedFailure ? error.diagnosis : (error as Error).name]),
        [
          ["confirmedInstanceBootstrap", FailureDiagnosis.InstanceStartDamaged],
          ["definitionRegistrationRecovery", "PendingVersionUnreadableError"],
          ["directStartRecovery", "ConfirmedProcessInstanceStoredValueError"],
        ]);
      assert.deepEqual(
        database.prepare("SELECT process_id, version, state FROM definition_engine_registrations ORDER BY process_id").all()
          .map((row) => [row.process_id, row.version, row.state]),
        [processId, timer.processId, message.processId].toSorted().map((id) => [id, 1, "registered"]),
      );
      assert.deepEqual([unreadable, unreadableConfirmed].map(stored), damaged);
      assert.ok(inOperate().includes(unknownToOperate));
      for (const recovered of [reserved, undelivered]) {
        const { state, operate_pending: operate, work_pending: work } = stored(recovered);
        assert.deepEqual([state, operate, work], ["confirmed", 0, 0]);
      }
      assert.equal(database.prepare("SELECT state FROM definition_schedules").get()?.state, "scheduled");
      assert.equal(database.prepare("SELECT state FROM message_start_publications").get()?.state, "accepted");
    } finally {
      database.close();
      operate.close();
    }
  } finally {
    await runtime.close();
    await rm(dataDirectory, { recursive: true, force: true });
  }
});

test("a damaged record of one instance keeps the local server from nothing but that instance", async () => {
  const dataDirectory = await mkdtemp(join(tmpdir(), "bpmn-lean-damaged-record-"));
  const port = await allocatePort();
  const origin = `http://127.0.0.1:${port}`;
  const reports: InternalFailureReport[] = [];
  const overrides = {
    engineHostRuntime: createMemoryEngineHostRuntime({ taskQueue: "bpmn-semantic" }),
    reportInternalFailure: (report: InternalFailureReport) => { reports.push(report); },
  };
  let runtime = await createPlatformServer(platformConfig(origin, port, dataDirectory), overrides);
  try {
    await runtime.listen();
    const deployed = await fetch(`${origin}/api/v1/definitions?sourceId=source.bpmn&semanticProfile=cibseven-2.2.0`, {
      method: "POST", headers: { "content-type": "application/bpmn+xml" }, body: await readFile(metadataSourcePath), signal: AbortSignal.timeout(2_000),
    });
    const { definition: { processId } } = await deployed.json() as Record<string, any>;
    const started: string[] = [];
    for (const start of ["one", "two", "three", "four", "five"]) {
      const response = await fetch(`${origin}${definitionVersionStartPath(processId, 1, start)}`, {
        method: "PUT", headers: { "content-type": "application/json" }, body: JSON.stringify({ initialVariables: [] }), signal: AbortSignal.timeout(2_000),
      });
      started.push((await response.json() as Record<string, any>).instance.processInstanceId);
    }
    const [moved = "", cut = "", outvoted = "", sound = "", unjudged = ""] = started.toSorted();
    await runtime.close();
    const operate = new DatabaseSync(join(dataDirectory, "process-instances.sqlite"));
    for (const id of [moved, unjudged]) operate.prepare("UPDATE process_instances SET process_locator = 'another' WHERE process_instance_id = ?").run(id);
    operate.prepare("UPDATE process_instances SET public_identity_json = substr(public_identity_json, 1, 20) WHERE process_instance_id = ?").run(cut);
    for (const id of [moved, sound]) {
      operate.prepare("INSERT OR REPLACE INTO engine_readings VALUES (?, NULL, 1)").run(id);
      operate.prepare("INSERT INTO noticed_stops VALUES (?, 1)").run(id);
      operate.prepare("INSERT INTO execution_history_gaps VALUES (?, 0, 1, 1, 0)").run(id);
      operate.prepare("INSERT OR IGNORE INTO execution_publications (process_instance_id, identity_json, status, head_revision) VALUES (?, '{}', 'healthy', 0)").run(id);
    }
    operate.close();
    const work = new DatabaseSync(join(dataDirectory, "work.sqlite"));
    work.prepare("UPDATE work_processes SET public_instance_json = substr(public_instance_json, 1, 20) WHERE process_instance_id = ?").run(cut);
    work.close();
    const starts = new DatabaseSync(join(dataDirectory, "definitions.sqlite"));
    assert.equal(starts.prepare("UPDATE confirmed_process_instances SET work_locator = 'another' WHERE process_instance_id = ?").run(outvoted).changes, 1);
    // Its two records differ, and the start that would tell which one is right cannot be read.
    starts.prepare("UPDATE confirmed_process_instances SET direct_intent_json = '{}' WHERE process_instance_id = ?").run(unjudged);
    starts.close();

    runtime = await createPlatformServer(platformConfig(origin, port, dataDirectory), overrides);
    await runtime.listen();
    assert.deepEqual(
      reports.map(({ route, error }) => [route, (error as DiagnosedFailure).diagnosis, (error as DiagnosedFailure).processInstanceId]),
      [...[moved, cut].map((processInstanceId) => ["confirmedInstanceBootstrap", FailureDiagnosis.InstanceRecordDamaged, processInstanceId]), ["confirmedInstanceBootstrap", FailureDiagnosis.InstanceStartDamaged, outvoted],
        ...[FailureDiagnosis.InstanceStartDamaged, FailureDiagnosis.InstanceRecordDamaged].map((diagnosis) => ["confirmedInstanceBootstrap", diagnosis, unjudged])],
    );
    const ask = async (path: string) => await fetch(`${origin}${path}`, { headers: { accept: "application/json" }, signal: AbortSignal.timeout(5_000) });
    const tasks = decodeWorkTaskSnapshot(await (await ask(workTasksPath())).json());
    // Only Operate's record of the first one contradicts its start.
    assert.deepEqual(tasks.tasks.map(({ hostingInstance }) => hostingInstance.processInstanceId).toSorted(), [moved, outvoted, sound].toSorted());
    assert.equal(tasks.unread?.unnamed, 2);
    const incidents = decodePublicIncidentSnapshot(await (await ask(incidentsPath())).json());
    assert.equal(incidents.unread?.unnamed, 3);
    const page = decodeProcessInstanceSearchPage(await (await ask(processInstancesPath({}))).json());
    assert.deepEqual([page.instances.map(({ processInstanceId }) => processInstanceId).toSorted(), page.unnamed], [[outvoted, sound].toSorted(), 3]);
    // The first one can be read in Operate's file, and only the start knows that it is not to be trusted.
    const answer = async (path: string) => await (await ask(path)).json() as Record<string, any>;
    const [stops, unknown, { withGap }] = [await answer(stoppedInstancesPath()), await answer(unknownInstancesPath()), await answer(historyLossesPath())];
    assert.deepEqual([stops.count, stops.named.map((one: any) => one.instance.processInstanceId), stops.unnamed], [2, [sound], 1]);
    assert.deepEqual([unknown.unknown, unknown.instances.map((one: any) => one.instance.processInstanceId), unknown.unreadable], [2, [sound], 1]);
    assert.deepEqual([withGap.count, withGap.first.map((one: any) => one.processInstanceId), withGap.unnamed], [2, [sound], 1]);
    for (const damaged of [moved, cut, unjudged]) assert.equal((await ask(processInstancesPath({ processInstanceId: damaged }))).status, 500);
  } finally {
    await runtime.close();
    await rm(dataDirectory, { recursive: true, force: true });
  }
});

test("validates all configuration before creating its data directory", async () => {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-server-config-"));
  const dataDirectory = join(root, "must-not-exist");
  try {
    await assert.rejects(createPlatformServer({
      host: "127.0.0.1",
      port: 3000,
      publicOrigin: "http://user:secret@public.example",
      dataDirectory,
      maxSourceBytes: 1024,
      temporalAddress: "127.0.0.1:7233",
      temporalTls: null,
      temporalNamespace: "default",
      temporalTaskQueue: "bpmn-semantic",
      temporalConnectTimeoutMs: 5000,
      engineDeployment: { profiles: {}, servedRequirements: { timers: true, messages: true, effects: true, userTasks: true, calls: true } },
      fakeActorId: "demo-user",
      fakeActorGroups: ["reviewers"],
      operationsGroupId: "operators",
      maxWorkProcesses: 100,
      maxWorkTasks: 1000,
    }), /^PlatformConfigurationError: PLATFORM_PUBLIC_ORIGIN must /u);
    await assert.rejects(stat(dataDirectory), { code: "ENOENT" });
  } finally {
    await rm(root, { recursive: true, force: true });
  }
});

test("reconciles exactly one audit row after insertion succeeds and Work acknowledgement crashes", async () => {
  const dataDirectory = await mkdtemp(join(tmpdir(), "bpmn-lean-server-audit-crash-"));
  const workFile = join(dataDirectory, "work.sqlite");
  const auditFile = join(dataDirectory, "audit.sqlite");
  let work: SqliteWorkRepository | undefined;
  let audit: SqliteAuditRepository | undefined;
  try {
    work = new SqliteWorkRepository(workFile);
    audit = new SqliteAuditRepository(auditFile);
    await work.recordConfirmedProcessInstance(workPublication);
    assert.equal((await work.claimTask(workClaimInput)).kind, "claimed");
    const crashAfterAuditInsert = new WorkAuditOutboxService({
      listUndeliveredAuditEvents: () => work!.listUndeliveredAuditEvents(),
      acknowledgeAuditEvent: () => {
        throw new Error("crash before Work acknowledgement");
      },
    }, audit);

    await assert.rejects(crashAfterAuditInsert.reconcileAll(), /Work acknowledgement/u);
    assert.deepEqual((await new AuditSearchService(audit).search({
      actorId: "demo-user",
      limit: 50,
    })).events, [workClaimInput.audit.claimed]);
    assert.equal((await work.listUndeliveredAuditEvents()).length, 1);
    await work.close();
    audit.close();

    work = new SqliteWorkRepository(workFile);
    audit = new SqliteAuditRepository(auditFile);
    await new WorkAuditOutboxService(work, audit).reconcileAll();
    assert.deepEqual((await new AuditSearchService(audit).search({
      actorId: "demo-user",
      limit: 50,
    })).events, [workClaimInput.audit.claimed]);
    assert.deepEqual(await work.listUndeliveredAuditEvents(), []);
  } finally {
    await work?.close();
    audit?.close();
    await rm(dataDirectory, { recursive: true, force: true });
  }
});

const workTask = {
  hostingProcessInstanceId: "host-1",
  taskId: {
    processInstanceId: "task-process-1",
    elementId: "ReviewTask",
    activation: 1,
  },
} as const;

const workPublication = {
  instance: {
    processInstanceId: "host-1",
    definition: {
      processId: "Review_Process",
      version: 1,
      source: {
        kind: "bpmnSource" as const,
        id: "review.bpmn",
        sha256: "a".repeat(64),
        byteLength: 42,
        declaredEncoding: null,
        decodedAs: "UTF-8" as const,
      },
      semanticProfile: "profile-1",
      sourceOverlay: null,
      startCapabilities: { messageStarts: [], timerStarts: [] },
    },
  },
  locator: "private:host-1",
};

const workClaimInput = {
  actionId: "claim-1",
  actorId: "demo-user",
  task: workTask,
  expectedGeneration: 0,
  audit: {
    claimed: workAuditEvent("claimed"),
    idempotent: workAuditEvent("idempotent"),
    conflict: workAuditEvent("conflict"),
  },
} as const;

function workAuditEvent(outcome: "claimed" | "idempotent" | "conflict") {
  return {
    eventId: `claim-1-${outcome}`,
    actorId: "demo-user",
    recordedAt: "2026-08-12T10:00:00.000Z",
    hostingProcessInstanceId: workTask.hostingProcessInstanceId,
    taskId: workTask.taskId,
    action: { kind: "claim" as const, actionId: "claim-1", outcome },
  };
}

async function allocatePort(): Promise<number> {
  const server = createServer();
  await new Promise<void>((resolve, reject) => {
    server.once("error", reject);
    server.listen(0, "127.0.0.1", () => {
      server.off("error", reject);
      resolve();
    });
  });
  const address = server.address();
  if (address === null || typeof address === "string") {
    throw new Error("ephemeral listener did not expose a TCP address");
  }
  await new Promise<void>((resolve, reject) => {
    server.close((error) => error === undefined ? resolve() : reject(error));
  });
  return address.port;
}

function platformConfig(
  origin: string,
  port: number,
  dataDirectory: string,
) {
  return {
    host: "127.0.0.1",
    port,
    publicOrigin: origin,
    dataDirectory,
    maxSourceBytes: 1024 * 1024,
    temporalAddress: "127.0.0.1:7233",
    temporalTls: null,
    temporalNamespace: "default",
    temporalTaskQueue: "bpmn-semantic",
    temporalConnectTimeoutMs: 5_000,
    engineDeployment: { profiles: { "cibseven-2.2.0": [] }, servedRequirements: { timers: true, messages: true, effects: true, userTasks: true, calls: true } },
    fakeActorId: "demo-user",
    fakeActorGroups: ["reviewers", "operators"],
    operationsGroupId: "operators",
    maxWorkProcesses: 100,
    maxWorkTasks: 1_000,
  } as const;
}
