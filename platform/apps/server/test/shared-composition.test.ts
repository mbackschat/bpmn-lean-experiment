import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import { createServer } from "node:http";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";

import { platformSchemaEpoch } from "@bpmn-lean/platform-postgresql-runtime";
import {
  createPlatformServer,
  createSharedPlatformServer,
  PlatformStorageMode,
} from "@bpmn-lean/platform-server";
import { decodePublicEnginePopulation, decodePublicFailingInstances, decodePublicHistoryLosses, decodePublicStoppedInstances, enginePopulationPath, failingInstancesPath, historyLossesPath, stoppedInstancesPath } from "@bpmn-lean/platform-contracts";
import type { InternalFailureReport } from "@bpmn-lean/platform-contracts";
import type { BpmnEngineGatewayRuntime } from "@bpmn-lean/platform-engine-gateway";
import type {
  PostgresqlQuery,
  PostgresqlQueryResult,
  PostgresqlRow,
  PostgresqlRuntime,
  PostgresqlSession,
} from "@bpmn-lean/platform-postgresql-runtime";

test("shared startup performs one bounded readiness query and closes engine before PostgreSQL", async () => {
  const events: string[] = [];
  const statements: string[] = [];
  const database = fakeDatabase(statements, events);
  const engine = fakeEngine(events);
  const runtime = await createPlatformServer(sharedConfig(), {
    createSharedServer: (config) => createSharedPlatformServer(config, {
      createPostgresqlRuntime: () => database,
      createEngineRuntime: () => engine,
    }),
  });

  assert.equal(statements.length, 1);
  assert.match(statements[0]!, /server_version_num/u);
  assert.match(statements[0]!, /schema_epoch/u);
  assert.doesNotMatch(
    statements[0]!,
    /work_processes|operate_process_instances|recovery_leases|outbox|generation/iu,
  );
  assert.deepEqual(events, ["engine-ready"]);

  await Promise.all([runtime.close(), runtime.close()]);
  assert.deepEqual(events, ["engine-ready", "engine-close", "database-close"]);
});

test("a failed shared start keeps its first error when closing fails too, and closes everything", async () => {
  const events: string[] = [];
  const first = new Error("not ready");
  const closing = new Error("engine close");
  const started = createPlatformServer(sharedConfig(), {
    createSharedServer: (config) => createSharedPlatformServer(config, {
      createPostgresqlRuntime: () => fakeDatabase([], events),
      createEngineRuntime: () => Object.assign(fakeEngine(events), { close: async () => { throw closing; } }),
      checkReadiness: async () => { throw first; },
    }),
  });
  await assert.rejects(started, (error: unknown) => {
    assert.ok(error instanceof AggregateError);
    assert.deepEqual(error.errors, [first, closing]);
    return true;
  });
  assert.deepEqual(events, ["database-close"]);
});

test("a wrong web root ends the shared start before anything is opened", async () => {
  const opened: string[] = [];
  await assert.rejects(createPlatformServer({ ...sharedConfig(), webAssetDirectory: "/nowhere/PRIVATE204" }, {
    createSharedServer: (config) => createSharedPlatformServer(config, {
      createPostgresqlRuntime: () => { opened.push("database"); return fakeDatabase([], []); },
      createEngineRuntime: () => { opened.push("engine"); return fakeEngine([]); },
    }),
  }), { name: "PlatformConfigurationError", message: "PLATFORM_WEB_ASSET_DIRECTORY must name a directory that the server can read" });
  assert.deepEqual(opened, []);
});

test("shared composition reports an unexpected request failure through its reporter while answering the generic 500", async () => {
  const reports: InternalFailureReport[] = [];
  const port = await allocatePort();
  const origin = `http://127.0.0.1:${port}`;
  const database = fakeDatabase([], []);
  const webAssetDirectory = await mkdtemp(join(tmpdir(), "bpmn-platform-shared-web-"));
  await writeFile(join(webAssetDirectory, "index.html"), "<head></head>");
  const runtime = await createPlatformServer(
    { ...sharedConfig(), port, publicOrigin: origin, webAssetDirectory },
    {
      createSharedServer: (config) => createSharedPlatformServer(config, {
        createPostgresqlRuntime: () => ({
          ...database,
          query: async (asked) => {
            if (asked.text.includes("process_version_rank")) throw new Error("the database refused the question");
            return await database.query(asked);
          },
        }),
        createEngineRuntime: () => fakeEngine([]),
        reportInternalFailure: (report) => reports.push(report),
      }),
    },
  );
  try {
    assert.equal(await runtime.listen(), origin);
    const response = await fetch(`${origin}/api/v1/definitions`, {
      signal: AbortSignal.timeout(2_000),
    });

    assert.equal(response.status, 500);
    assert.deepEqual(await response.json(), {
      error: {
        code: "internalFailure",
        message: "The definition request could not be completed.",
      },
    });
    assert.equal(reports.length, 1);
    assert.equal(reports[0]!.route, "DefinitionHttpRoutes");
    assert.equal(reports[0]!.method, "GET");
    assert.equal(reports[0]!.path, "/api/v1/definitions");
    assert.equal(response.headers.get("bpmn-web-build"), createHash("sha256").update("<head></head>").digest("hex"));
  } finally {
    await runtime.close();
    await rm(webAssetDirectory, { recursive: true, force: true });
  }
});

test("the health address says with its status alone whether the database answers, and the log says why it does not", async () => {
  const reports: InternalFailureReport[] = [];
  const port = await allocatePort();
  const origin = `http://127.0.0.1:${port}`;
  const statements: string[] = [];
  const database = fakeDatabase(statements, []);
  const refusal = new Error("the database refused the question");
  let isAnswering = true;
  const webAssetDirectory = await mkdtemp(join(tmpdir(), "bpmn-platform-shared-web-"));
  await writeFile(join(webAssetDirectory, "index.html"), "<head></head>");
  const runtime = await createPlatformServer({ ...sharedConfig(), port, publicOrigin: origin, webAssetDirectory }, {
    createSharedServer: (config) => createSharedPlatformServer(config, {
      createPostgresqlRuntime: () => ({
        ...database,
        query: async (asked) => {
          if (!isAnswering) throw refusal;
          return await database.query(asked);
        },
      }),
      createEngineRuntime: () => fakeEngine([]),
      reportInternalFailure: (report) => reports.push(report),
    }),
  });
  const ask = async (method: string, path: string) => {
    const response = await fetch(`${origin}${path}`, { method, signal: AbortSignal.timeout(2_000) });
    return [response.status, await response.text(), response.headers.get("cache-control")];
  };
  try {
    await runtime.listen();
    statements.length = 0;
    assert.deepEqual(await ask("GET", "/readyz"), [200, "", "no-store"]);
    assert.deepEqual(await ask("HEAD", "/readyz"), [200, "", "no-store"]);
    assert.equal(statements.length, 2);
    assert.deepEqual(reports, []);
    isAnswering = false;
    assert.deepEqual(await ask("GET", "/readyz"), [503, "", "no-store"]);
    assert.deepEqual(reports, [{ route: "readiness", method: "GET", path: "/readyz", error: refusal }]);
    assert.equal((await ask("POST", "/readyz"))[0], 404);
    assert.equal((await ask("GET", "/"))[0], 200, "the guide names the page for the liveness probe, which an outage of the database must not fail");
    assert.equal(reports.length, 1);
  } finally {
    await runtime.close();
    await rm(webAssetDirectory, { recursive: true, force: true });
  }
});

test("shared composition tells the instances the engine keeps failing at, and asks the shared store whose they are", async () => {
  const port = await allocatePort();
  const origin = `http://127.0.0.1:${port}`;
  const statements: string[] = [];
  const readiness = fakeDatabase(statements, []);
  const engine = { ...fakeEngine([]), processOperations: {
    failingInstances: async () => ({ instances: [{ processInstanceId: "unknown", reason: "failed", sinceEpochMs: null }], more: false, engine: { parts: [], more: false, ingress: { known: true, stands: [], waiting: null, cutSignals: [], failedSignals: [], unansweredMessages: [], unansweredSinceEpochMs: null } } }),
    historyRetentionMs: async () => 604_800_000,
    sighting: async () => ({ kind: "ended" }),
  } } as unknown as BpmnEngineGatewayRuntime;
  const runtime = await createPlatformServer({ ...sharedConfig(), port, publicOrigin: origin }, {
    createSharedServer: (config) => createSharedPlatformServer(config, {
      createPostgresqlRuntime: () => ({
        ...readiness,
        query: async (asked) => {
          const answer = await readiness.query(asked);
          if (asked.text.includes("AS with_gap")) return { rows: [{ with_gap: "0", first_with_gap: [], refused: "0", first_refused: [], at_risk: "2", oldest_read_at: String(302_400_000 - Number(asked.values?.[0])) }], rowCount: 1 } as never;
          if (asked.text.includes("action_history_checks")) return { rows: [{ histories: "2", checked_at: "1000", is_late: false, is_compared: true, entries: "9", damaged: "1", missing: "0" }], rowCount: 1 } as never;
          if (asked.text.includes("AS stopped_count")) return { rows: [{ stopped_count: "3", process_instance_id: null, public_identity_json: null, stopped: null, stop_reason: null }], rowCount: 1 } as never;
          if (asked.text.includes("operate_engine_population")) return { rows: [], rowCount: 1 };
          return asked.text.includes("confirmed_process_instances") ? { rows: [], rowCount: 0 } : answer as never;
        },
      }),
      createEngineRuntime: () => engine,
      reportInternalFailure: () => assert.fail("nothing failed"),
    }),
  });
  try {
    await runtime.listen();
    statements.length = 0;
    const response = await fetch(`${origin}${failingInstancesPath()}`, { signal: AbortSignal.timeout(2_000) });
    assert.equal(response.status, 200);
    assert.deepEqual(decodePublicFailingInstances(await response.json()), { instances: [], unnamed: 1, more: false, engine: { parts: [], more: false, ingress: { known: true, stands: [], waiting: null, cutSignals: [], failedSignals: [], unansweredMessages: [], unansweredSince: null } } });
    assert.equal(statements.length, 1);
    assert.match(statements[0]!, /confirmed_process_instances/u);
    const losses = await fetch(`${origin}${historyLossesPath()}`, { signal: AbortSignal.timeout(2_000) });
    // 0 is a time that nobody knows; it comes out where the store was asked for half the retention period.
    assert.deepEqual(decodePublicHistoryLosses(await losses.json()), {
      withGap: { count: 0, first: [] }, retentionMs: 604_800_000,
      recovery: { atRisk: { instances: 2, oldestReadAt: null }, givenUp: { count: 0, first: [] },
        actionHistory: { checkedAt: "1970-01-01T00:00:01.000Z", isLate: false, isCompared: true, entries: 9, damaged: 1, missing: 0 } },
    });
    assert.equal(statements.length, 3);
    const stopped = await fetch(`${origin}${stoppedInstancesPath()}`, { signal: AbortSignal.timeout(2_000) });
    assert.deepEqual(decodePublicStoppedInstances(await stopped.json()), { count: 3, named: [], nextCursor: null, everyInstance: true });
    const engineOf = await fetch(`${origin}${enginePopulationPath()}`, { signal: AbortSignal.timeout(2_000) });
    assert.deepEqual([engineOf.status, decodePublicEnginePopulation(await engineOf.json()).look], [200, "ended"]);
  } finally {
    await runtime.close();
  }
});

test("shared composition contains no local owner, startup scan, or request-time delivery", async () => {
  const source = await readFile(
    new URL("../src/shared-composition.ts", import.meta.url),
    "utf8",
  );
  for (const forbidden of [
    "FileArtifactStore",
    "Sqlite",
    "IncidentAggregationService",
    "new WorkService",
    ".reconcileAll(",
    "mkdir(",
    "dataDirectory",
  ]) {
    assert.equal(source.includes(forbidden), false, forbidden);
  }
  for (const required of [
    "PostgresqlWorkSnapshotReader",
    "ExactCurrentWorkTaskReader",
    "PostgresqlIncidentSnapshotReader",
    "PostgresqlExecutionProjectionReader",
    "PostgresqlFlowNodeMetricsReader",
    "IncidentMutationDeliveryMode.BackgroundRecovery",
    "DefinitionCorrelatedMessageService",
    "DefinitionCorrelatedMessageHttpRoutes",
    "engine.correlatedMessageHost",
  ]) {
    assert.equal(source.includes(required), true, required);
  }
  assert.equal(source.split("sharedForMs: listReadingSharedForMs").length - 1, 2, "both lists share their reading");
  assert.equal(source.split("sharedForMs: listedInstancesSharedForMs").length - 1, 1, "the questions about an instance without a record share their answers");
});

function fakeDatabase(statements: string[], events: string[]): PostgresqlRuntime {
  return {
    query: async <Row extends PostgresqlRow = PostgresqlRow>(
      { text }: PostgresqlQuery,
    ): Promise<PostgresqlQueryResult<Row>> => {
      statements.push(text);
      return {
        rows: [{
          server_major: 18,
          epoch_rows: 1,
          schema_epoch: platformSchemaEpoch,
        } as unknown as Row],
        rowCount: 1,
      };
    },
    transaction: async (run) => run(databaseSession()),
    withDedicatedSession: async (run) => run(databaseSession()),
    databaseClockEpochMs: async () => 8_388_001,
    close: async () => {
      events.push("database-close");
    },
  };
}

function databaseSession(): PostgresqlSession {
  return {
    query: async <Row extends PostgresqlRow = PostgresqlRow>(): Promise<
      PostgresqlQueryResult<Row>
    > => ({ rows: [], rowCount: 0 }),
  };
}

function fakeEngine(events: string[]): BpmnEngineGatewayRuntime {
  const noCalls = new Proxy({}, {
    get: (_target, property) => async () => {
      throw new Error(`unexpected Product 1 call ${String(property)}`);
    },
  });
  return {
    gateway: noCalls,
    scheduleHost: noCalls,
    timerStarts: noCalls,
    messageStartHost: noCalls,
    processOperations: noCalls,
    processExecution: noCalls,
    processFlowNodeOccurrences: noCalls,
    processWork: noCalls,
    ensureConnected: async () => {
      events.push("engine-ready");
    },
    close: async () => {
      events.push("engine-close");
    },
  } as unknown as BpmnEngineGatewayRuntime;
}

function sharedConfig() {
  return {
    storageMode: PlatformStorageMode.Shared,
    postgresqlRuntimeUrl: "postgresql://runtime.example/platform",
    projectionMaxAgeMs: 5_000,
    host: "127.0.0.1",
    port: 3_000,
    publicOrigin: "http://127.0.0.1:3000",
    dataDirectory: ".data/ignored-in-shared-mode",
    maxSourceBytes: 1_024,
    temporalAddress: "127.0.0.1:7233",
    temporalTls: null,
    temporalNamespace: "default",
    temporalTaskQueue: "bpmn-semantic",
    temporalConnectTimeoutMs: 5_000,
    engineDeployment: { profiles: {}, servedRequirements: { timers: true, messages: true, effects: true, userTasks: true, calls: true } },
    fakeActorId: "demo-user",
    fakeActorGroups: ["reviewers", "operators"],
    operationsGroupId: "operators",
    maxWorkProcesses: 100,
    maxWorkTasks: 1_000,
  } as const;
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
