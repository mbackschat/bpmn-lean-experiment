import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { fileURLToPath } from "node:url";
import { after, afterEach, before, test } from "node:test";
import { setTimeout as wait } from "node:timers/promises";

import {
  type PublicWorkTask,
  processInstancesPath,
  workTaskPath,
} from "@bpmn-lean/platform-contracts";
import {
  PostgresqlDefinitionRepository,
} from "@bpmn-lean/platform-definitions";
import type {
  BpmnEngineGatewayRuntime,
} from "@bpmn-lean/platform-engine-gateway";
import {
  createPostgresqlRuntime,
  platformSchemaEpoch,
} from "@bpmn-lean/platform-postgresql-runtime";
import type {
  PostgresqlRow,
  PostgresqlRuntime,
} from "@bpmn-lean/platform-postgresql-runtime";
import {
  runPostgresqlMigrations,
} from "@bpmn-lean/platform-postgresql-runtime/migrations";
import {
  checkSharedPlatformServerReadiness,
} from "@bpmn-lean/platform-server";

import { lookAtList } from "../../../../foundation/recovery-runtime/test/support/stored-reading.ts";
import { storeOpenTasks } from "../../../../modules/work/test/support/stored-open-tasks.ts";
import {
  createCrossReplicaEngineEvidence,
  createCrossReplicaEngineRuntime,
  createSharedReplica,
  engineAnswering,
  requestJson,
  sharedMessageStartCapability,
  sharedTimerOccurrence,
  sharedTimerStartCapability,
} from "./shared-server-test-support.ts";

const connectionString = process.env.BPMN_TEST_POSTGRES_URL;
/** What a server answered for or behind although something failed, which no answer tells. */
const failures: unknown[] = [];

if (connectionString === undefined) {
  test("shared server PostgreSQL requires the explicit real-database witness", {
    skip: "BPMN_TEST_POSTGRES_URL is not set",
  });
} else {
  const preparation = createPostgresqlRuntime({
    connectionString,
    applicationName: "bpmn-platform-api-test-preparation",
    maxConnections: 2,
    connectionTimeoutMs: 2_000,
    idleTimeoutMs: 2_000,
    queryTimeoutMs: 5_000,
    statementTimeoutMs: 5_000,
    lockTimeoutMs: 2_000,
    idleInTransactionSessionTimeoutMs: 5_000,
  });

  before(async () => {
    await runPostgresqlMigrations({
      connectionString,
      migrationDirectories: migrationDirectories(),
    });
    await lookAtList(preparation);
  });

  after(async () => {
    await preparation.close();
  });
  afterEach(() => { assert.deepEqual(failures.splice(0), [], "no server reported a failure"); });

  test("two shared API replicas read the same empty complete projections without Product 1 fan-out", async () => {
    const firstEngine = fakeEngine();
    const secondEngine = fakeEngine();
    const first = await createReplica(firstEngine);
    const second = await createReplica(secondEngine);
    try {
      const firstOrigin = await first.listen();
      const secondOrigin = await second.listen();
      for (const origin of [firstOrigin, secondOrigin]) {
        await expectJson(origin, "/api/v1/definitions", 200, { definitions: [] });
        await expectJson(origin, "/api/v1/process-instances", 200, {
          instances: [],
          takenUp: [], released: [], businessKeys: [], startedBy: [], nextCursor: null,
        });
        assertFresh(await expectCountedTasks(origin, { tasks: [] }));
        const incidents = await expectJson(origin, "/api/v1/incidents", 200, {
          incidents: [],
        });
        assertFresh(incidents);
      }
      assert.deepEqual(firstEngine.events, ["ready"]);
      assert.deepEqual(secondEngine.events, ["ready"]);
    } finally {
      await Promise.all([first.close(), second.close()]);
    }
    assert.deepEqual(firstEngine.events, ["ready", "close"]);
    assert.deepEqual(secondEngine.events, ["ready", "close"]);
  });

  test("two API replicas share exact definition bytes across every Horizon 1 definition path", async (context) => {
    const startedAt = performance.now();
    const sourceBytes = new Uint8Array(await readFile(new URL(
      "../../../../../scenarios/expense-exception-review/process.bpmn",
      import.meta.url,
    )));
    const evidence = createCrossReplicaEngineEvidence(sourceBytes);
    const first = await createReplica(
      createCrossReplicaEngineRuntime(evidence, "first"),
    );
    const second = await createReplica(
      createCrossReplicaEngineRuntime(evidence, "second"),
    );
    try {
      const firstOrigin = await first.listen();
      const secondOrigin = await second.listen();
      const deployed = await deploySharedDefinition(firstOrigin, sourceBytes);

      const listed = await requestJson(secondOrigin, "/api/v1/definitions", 200);
      assert.deepEqual(listed, { definitions: [deployed] });
      assert.deepEqual(
        await requestBytes(
          secondOrigin,
          `/api/v1/definitions/${deployed.processId}/versions/1/source`,
        ),
        sourceBytes,
      );

      const presentationPath =
        `/api/v1/definitions/${deployed.processId}/versions/1/presentation`;
      const generated = await requestJson(secondOrigin, presentationPath, 200);
      assert.deepEqual(await requestJson(firstOrigin, presentationPath, 200), generated);
      assert.equal(
        (generated as { sourceSha256?: unknown }).sourceSha256,
        evidence.sourceSha256,
      );

      const startPath = `/api/v1/definitions/${deployed.processId}/versions/1/starts/once`;
      const startRequest = { method: "PUT", headers: { "content-type": "application/json" }, body: '{"initialVariables":[]}' };
      const started = await requestJson(secondOrigin, startPath, 201, startRequest) as Readonly<{
        status: string;
        instance: Readonly<{ processInstanceId: string }>;
      }>;
      assert.equal(started.status, "started");
      assert.deepEqual(await requestJson(firstOrigin, startPath, 200, startRequest), started);
      await requestJson(firstOrigin, startPath, 409, {
        ...startRequest, body: '{"initialVariables":[{"name":"note","value":{"kind":"string","value":"other"}}]}',
      });
      // No recovery Worker has read the instance yet, and its open page asks them to.
      const wished = async () => (await preparation.query({
        text: "SELECT convert_from(process_instance_id, 'UTF8') AS id FROM bpmn_platform.operate_reading_wishes",
      })).rows;
      await requestJson(secondOrigin, `/api/v1/process-instances/${encodeURIComponent(started.instance.processInstanceId)}/execution?afterRevision=0`, 503);
      for (const from = performance.now(); (await wished()).length === 0 && performance.now() - from < 5_000;) await wait(20);
      assert.deepEqual(await wished(), [{ id: started.instance.processInstanceId }]);

      const task = evidence.taskFor(started.instance.processInstanceId);
      const definitions = new PostgresqlDefinitionRepository(preparation);
      await storeOpenTasks(preparation, started.instance.processInstanceId, [task], {
        catalogs: { readHumanTaskCatalog: async (identity) => await definitions.getHumanTaskCatalog(identity), readCalledDefinition: async () => null },
      });
      const inbox = await requestJson(secondOrigin, "/api/v1/work-tasks", 200) as {
        tasks: readonly unknown[];
      };
      assert.equal(inbox.tasks.length, 1);
      const detail = await requestJson(firstOrigin, workTaskPath(task.id), 200) as {
        form: Readonly<{
          catalogIdentity: Readonly<{ sourceSha256: string }>;
          taskDefinition: Readonly<{ elementId: string }>;
        }>;
      };
      assert.equal(detail.form.catalogIdentity.sourceSha256, evidence.sourceSha256);
      assert.equal(detail.form.taskDefinition.elementId, task.id.elementId);

      const schedulePath =
        `/api/v1/definitions/${deployed.processId}/versions/1/schedules/shared-schedule`;
      const listedOccurrences = await requestJson(secondOrigin,
        `/api/v1/definitions/${deployed.processId}/versions/1/schedule-occurrences`, 200) as Readonly<{
          occurrences: ReadonlyArray<Readonly<{ dueAt: string }>>;
        }>;
      assert.deepEqual(listedOccurrences.occurrences, [{ dueAt: sharedTimerOccurrence }]);
      const scheduled = await requestJson(firstOrigin, schedulePath, 201, {
        method: "PUT",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({ dueAt: sharedTimerOccurrence }),
      });
      assert.deepEqual(await requestJson(secondOrigin, schedulePath, 200), scheduled);

      const messagePath = "/api/v1/message-start-publications/shared-message";
      const published = await requestJson(secondOrigin, messagePath, 201, {
        method: "PUT",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          definition: { processId: deployed.processId, version: 1 },
          messageStart: sharedMessageStartCapability,
        }),
      });
      // An accepted publication is answered from its row, so the first server prepares nothing for it.
      assert.deepEqual(await requestJson(firstOrigin, messagePath, 200), published);

      // Behind a gateway each start is that of the person whom its request names, a Message start as one by hand.
      const secret = "first-secret-0123456789-abcdefghijk";
      const third = await createSharedReplica({
        connectionString: connectionString!, engine: createCrossReplicaEngineRuntime(evidence, "second"), reports: failures,
        gateway: { secrets: [secret], groupsFormat: ",", personHeader: "X-Forwarded-User", groupsHeader: "X-Forwarded-Groups", signOutUrl: null },
      });
      try {
        const thirdOrigin = await third.listen();
        const from = (person: string, groups: string) => ({ "Bpmn-Gateway-Secret": secret, "X-Forwarded-User": person, "X-Forwarded-Groups": groups });
        const as = (person: string, body: string) => ({ method: "PUT", body, headers: { "content-type": "application/json", ...from(person, "reviewers") } });
        const sent = JSON.stringify({ definition: { processId: deployed.processId, version: 1 }, messageStart: sharedMessageStartCapability });
        await requestJson(thirdOrigin, "/api/v1/message-start-publications/by-anna", 201, as("Anna", sent));
        await requestJson(thirdOrigin, "/api/v1/message-start-publications/by-anna", 409, as("Bob", sent));
        await requestJson(thirdOrigin, "/api/v1/message-start-publications/by-anna", 200, as("Anna", sent));
        await requestJson(thirdOrigin, startPath, 409, as("Anna", startRequest.body));
        const byHand = await requestJson(thirdOrigin, `/api/v1/definitions/${deployed.processId}/versions/1/starts/by-anna`, 201, as("Anna", startRequest.body)) as typeof started;
        const { processInstanceId } = byHand.instance;
        assert.deepEqual((await preparation.query({
          text: "SELECT starter_kind, convert_from(started_by, 'UTF8') AS person FROM bpmn_platform.confirmed_process_instances WHERE process_instance_id = convert_to($1, 'UTF8')",
          values: [processInstanceId],
        })).rows, [{ starter_kind: "person", person: "Anna" }]);
        const listed = async (groups: string) => (await requestJson(thirdOrigin, processInstancesPath({ processInstanceId }), 200, { headers: from("Bob", groups) }) as Readonly<{ startedBy?: unknown }>).startedBy;
        assert.deepEqual([await listed("operators"), await listed("reviewers")], [[{ processInstanceId, person: "Anna" }], undefined], "only operators see who started it");
      } finally {
        await third.close();
      }
      assert.deepEqual((await preparation.query({
        text: "SELECT convert_from(publication_id, 'UTF8') AS id, convert_from(started_by, 'UTF8') AS person FROM bpmn_platform.message_start_publications WHERE convert_from(publication_id, 'UTF8') IN ('by-anna', 'shared-message') ORDER BY id",
      })).rows, [{ id: "by-anna", person: "Anna" }, { id: "shared-message", person: "demo-user" }]);

      assert.deepEqual(new Set(evidence.sourceDigests), new Set([evidence.sourceSha256]));
      assert.deepEqual(new Set(evidence.operations), new Set([
        "first:compile",
        "first:register",
        "first:schedule-create",
        "first:schedule-occurrences",
        "first:schedule-validate",
        "first:timer-order",
        "first:work-detail",
        "second:direct-prepare",
        "second:direct-start",
        "second:message-prepare",
        "second:message-start",
        "second:schedule-inspect",
        "second:schedule-occurrences",
        "second:schedule-validate",
      ]));
      assert.deepEqual(deployed.startCapabilities, {
        messageStarts: [sharedMessageStartCapability],
        timerStarts: [sharedTimerStartCapability],
      });
      context.diagnostic(JSON.stringify({
        evidence: "horizon-1-api-replicas",
        ...await databaseFacts(preparation),
        apiReplicas: 2,
        projectionMaxAgeMs: 30_000,
        wallTimeMs: Math.ceil(performance.now() - startedAt),
      }));
    } finally {
      await Promise.all([first.close(), second.close()]);
    }
  });

  test("shared API readiness stays independent of a large retained Process population", async (context) => {
    const retainedPopulation = 5_000;
    await insertRetainedProcessPopulation(preparation, retainedPopulation, "api-readiness");
    let engineConnections = 0;
    const startedAt = performance.now();
    await checkSharedPlatformServerReadiness({
      runtime: preparation,
      engineRuntime: {
        ensureConnected: async () => { engineConnections += 1; },
      },
    });
    assert.equal(engineConnections, 1);
    context.diagnostic(JSON.stringify({
      evidence: "horizon-1-api-bounded-readiness",
      retainedPopulation,
      readinessQueries: 1,
      wallTimeMs: Math.ceil(performance.now() - startedAt),
    }));
  });
}

async function databaseFacts(runtime: PostgresqlRuntime): Promise<Readonly<{
  postgresqlMajor: number;
  schemaEpoch: number;
}>> {
  const result = await runtime.query<PostgresqlRow & Readonly<{
    postgresql_major: number;
    schema_epoch: number;
  }>>({
    text: `
      SELECT
        current_setting('server_version_num')::integer / 10000 AS postgresql_major,
        epoch::integer AS schema_epoch
      FROM bpmn_platform_meta.schema_epoch
      WHERE singleton = true
    `,
  });
  assert.deepEqual(result.rows, [{ postgresql_major: 18, schema_epoch: platformSchemaEpoch }]);
  return {
    postgresqlMajor: result.rows[0]!.postgresql_major,
    schemaEpoch: result.rows[0]!.schema_epoch,
  };
}

async function insertRetainedProcessPopulation(
  runtime: PostgresqlRuntime,
  count: number,
  identityPrefix: string,
): Promise<void> {
  await runtime.query({
    text: `
      WITH retained_head AS (
        SELECT population_head
        FROM bpmn_platform.operate_incident_snapshot_control
        WHERE singleton = true
        FOR UPDATE
      ), inserted AS (
        INSERT INTO bpmn_platform.operate_process_instances (
          process_instance_id, process_id, definition_version, source_sha256,
          public_identity_json, process_locator, observation, population_ordinal
        )
        SELECT
          convert_to($2 || '-' || item::text, 'UTF8'),
          convert_to('large-retained-definition', 'UTF8'),
          1,
          repeat('0', 64),
          '{}',
          convert_to('retained-locator-' || item::text, 'UTF8'),
          'closed',
          retained_head.population_head + item
        FROM generate_series(1, $1::integer) AS item
        CROSS JOIN retained_head
        RETURNING population_ordinal
      )
      UPDATE bpmn_platform.operate_incident_snapshot_control
      SET population_head = population_head + (SELECT count(*) FROM inserted)
      WHERE singleton = true
    `,
    values: [count, identityPrefix],
  });
}

async function createReplica(engine: BpmnEngineGatewayRuntime) {
  return await createSharedReplica({ connectionString: connectionString!, engine, reports: failures });
}

async function expectJson(
  origin: string,
  path: string,
  status: number,
  expected: unknown,
): Promise<Response> {
  const response = await fetch(`${origin}${path}`, {
    signal: AbortSignal.timeout(2_000),
  });
  assert.equal(response.status, status);
  assert.deepEqual(await response.json(), expected);
  return response;
}

/** No look waits for the count of the lost records, which the first one begins. Until it is there a list says so, and nothing else of it differs. */
async function expectCountedTasks(origin: string, expected: object): Promise<Response> {
  const endsAtMs = performance.now() + 20_000;
  for (;;) {
    const response = await fetch(`${origin}/api/v1/work-tasks`, { signal: AbortSignal.timeout(2_000) });
    assert.equal(response.status, 200);
    const list = await response.json() as { lostRecordsNotCounted?: true };
    if (list.lostRecordsNotCounted === undefined || performance.now() > endsAtMs) {
      assert.deepEqual(list, expected);
      return response;
    }
    assert.deepEqual(list, { ...expected, lostRecordsNotCounted: true });
    await wait(200);
  }
}

function assertFresh(response: Response): void {
  assert.match(
    response.headers.get("Bpmn-Projection-Observed-After-Epoch-Ms") ?? "",
    /^(?:0|[1-9][0-9]*)$/u,
  );
  assert.equal(response.headers.get("Bpmn-Projection-Max-Age-Ms"), "30000");
}

function fakeEngine() {
  const events: string[] = [];
  const noCalls = engineAnswering();
  return {
    events,
    gateway: noCalls,
    scheduleHost: noCalls,
    timerStarts: noCalls,
    messageStartHost: noCalls,
    processOperations: noCalls,
    processExecution: noCalls,
    processFlowNodeOccurrences: noCalls,
    processWork: noCalls,
    ensureConnected: async () => {
      events.push("ready");
    },
    close: async () => {
      events.push("close");
    },
  } as unknown as BpmnEngineGatewayRuntime & Readonly<{ events: string[] }>;
}

async function deploySharedDefinition(
  origin: string,
  sourceBytes: Uint8Array,
): Promise<Readonly<{
  processId: string;
  version: number;
  source: Readonly<{ sha256: string }>;
  startCapabilities: unknown;
}>> {
  const response = await requestJson(
    origin,
    "/api/v1/definitions?sourceId=shared-definition.bpmn&semanticProfile=bpmn-2.0.2",
    201,
    {
      method: "POST",
      headers: { "content-type": "application/bpmn+xml" },
      body: sourceBytes.slice(),
    },
  ) as Readonly<{
    status: string;
    definition: Readonly<{
      processId: string;
      version: number;
      source: Readonly<{ sha256: string }>;
      startCapabilities: unknown;
    }>;
  }>;
  assert.equal(response.status, "deployed");
  return response.definition;
}

async function requestBytes(origin: string, path: string): Promise<Uint8Array> {
  const response = await fetch(`${origin}${path}`, {
    signal: AbortSignal.timeout(2_000),
  });
  assert.equal(response.status, 200);
  return new Uint8Array(await response.arrayBuffer());
}

function migrationDirectories(): readonly string[] {
  return [
    "../../../../foundation/artifact-store/migrations",
    "../../../../modules/definitions/migrations",
    "../../../../modules/operate/migrations",
    "../../../../modules/work/migrations",
    "../../../../foundation/audit/migrations",
    "../../../../foundation/recovery-runtime/migrations",
  ].map((path) => fileURLToPath(new URL(path, import.meta.url)));
}
