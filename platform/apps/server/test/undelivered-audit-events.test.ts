/** An event of the action history that cannot be read holds back the delivery and every look at the history, but neither the start nor any action. */
import assert from "node:assert/strict";
import { mkdtemp, rm } from "node:fs/promises";
import { createServer } from "node:http";
import type { AddressInfo } from "node:net";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";
import { test } from "node:test";

import { SqliteAuditRepository } from "@bpmn-lean/platform-audit";
import {
  ActionHistoryUnusableMessage, AuditDeliveryStandsStillMessage, DamagedEntryKind, DiagnosedFailure, FailureDiagnosis, incidentActionPath, incidentAuditPath, incidentsPath, isUnreadableAuditEvent, processInstancesPath,
  workAuditPath, workTaskClaimPath, workTaskCompletionPath, workTasksPath,
  withoutPerson,
} from "@bpmn-lean/platform-contracts";
import { FakeActorResolver } from "@bpmn-lean/platform-identity-policy";
import { createMemoryEngineHostRuntime } from "@bpmn-lean/platform-engine-gateway/testing";
import { IncidentActionAuditOutboxService, SqliteIncidentActionRepository } from "@bpmn-lean/platform-operate";
import { createPlatformServer } from "@bpmn-lean/platform-server";
import { SqliteWorkRepository, WorkAuditOutboxService, WorkCompletionReconciliationService, WorkMutationService } from "@bpmn-lean/platform-work";

import { mistake } from "../../../contracts/test/support/mistaken-decoder.ts";

const recordedAt = "2026-12-31T10:00:00.000Z";
const taskId = { processInstanceId: "task-1", elementId: "Review", activation: 1 };
const incidentId = { effectId: { processInstanceId: "host-1", elementId: "Ship", activation: 1 }, generation: 1 };

const stores = [
  {
    kind: DamagedEntryKind.WorkAuditEvent, table: "work_audit_outbox", outcome: "claimed",
    event: (number: number) => ({
      eventId: `event-${String(number)}`, actorId: "demo-user", recordedAt, hostingProcessInstanceId: "host-1", taskId, action: { kind: "claim", actionId: `action-${String(number)}`, outcome: "claimed" },
    }),
    open: (file: string, record: (ordinal: number) => void) => {
      const repository = new SqliteWorkRepository(file);
      return { repository, outbox: new WorkAuditOutboxService(repository, { record: async ({ ordinal }) => { record(ordinal); return ordinal; } }) };
    },
  },
  {
    kind: DamagedEntryKind.IncidentAuditEvent, table: "incident_action_audit_outbox", outcome: "reserved",
    event: (number: number) => ({
      eventId: `event-${String(number)}`, actorId: "demo-user", recordedAt, hostingProcessInstanceId: "host-1", incidentId, actionId: `action-${String(number)}`, actionKind: "retryIncident", outcome: "reserved",
    }),
    open: (file: string, record: (ordinal: number) => void) => {
      const repository = new SqliteIncidentActionRepository(file);
      return { repository, outbox: new IncidentActionAuditOutboxService(repository, { record: async ({ ordinal }) => { record(ordinal); return ordinal; } }) };
    },
  },
] as const;
type Store = typeof stores[number];

function store(file: string, { table, event, outcome }: Store, ...encoded: readonly (string | null)[]): void {
  const database = new DatabaseSync(file);
  for (const [index, json] of encoded.entries()) {
    database.prepare(`INSERT INTO ${table} (event_id, action_id, action_outcome, event_json, delivered) VALUES (?, ?, ?, ?, 0)`)
      .run(`event-${String(index + 1)}`, `action-${String(index + 1)}`, outcome, json ?? JSON.stringify(event(index + 1)));
  }
  database.close();
}

function repair(file: string, { table, event }: Store, number: number): void {
  const database = new DatabaseSync(file);
  database.prepare(`UPDATE ${table} SET event_json = ? WHERE event_id = ?`).run(JSON.stringify(event(number)), `event-${String(number)}`);
  database.close();
}

function undelivered(file: string, { table }: Store): readonly unknown[] {
  const database = new DatabaseSync(file);
  const rows = database.prepare(`SELECT ordinal FROM ${table} WHERE delivered = 0 ORDER BY ordinal`).all().map(({ ordinal }) => ordinal);
  database.close();
  return rows;
}

for (const one of stores) test(`${one.table} is delivered up to an event that cannot be read and goes on behind it only once it can`, async () => {
  const directory = await mkdtemp(join(tmpdir(), "bpmn-undelivered-"));
  const file = join(directory, "store.sqlite");
  const delivered: number[] = [];
  const { repository, outbox } = one.open(file, (ordinal) => { delivered.push(ordinal); });
  const standsStill = async (diagnosis: FailureDiagnosis, cause?: unknown) => {
    await assert.rejects(outbox.reconcileAll(), (error: unknown) => {
      assert.ok(isUnreadableAuditEvent(error));
      assert.deepEqual([error.diagnosis, error.entry], [diagnosis, { kind: one.kind, ordinal: 2 }]);
      return cause === undefined || error.cause === cause;
    });
    assert.deepEqual([delivered, undelivered(file, one)], [[1], [2, 3]]);
  };
  try {
    store(file, one, null, "{", null);
    await standsStill(FailureDiagnosis.AuditEventDamaged);
    for (const damaged of [{}, { ...one.event(2), actorId: 5 }, { ...one.event(2), more: true }, one.event(3)]) {
      const database = new DatabaseSync(file);
      database.prepare(`UPDATE ${one.table} SET event_json = ? WHERE event_id = 'event-2'`).run(JSON.stringify(damaged));
      database.close();
      await standsStill(FailureDiagnosis.AuditEventDamaged);
    }

    repair(file, one, 2);
    const { stringify } = JSON;
    JSON.stringify = ((value: unknown, ...rest: []) => { if (Reflect.get(Object(value), "eventId") === "event-2") throw mistake; return stringify(value, ...rest); }) as typeof JSON.stringify;
    try {
      await standsStill(FailureDiagnosis.RecordNotUnderstood, mistake);
    } finally {
      JSON.stringify = stringify;
    }
    await outbox.reconcileAll();
    assert.deepEqual([delivered, undelivered(file, one)], [[1, 2, 3], []]);
  } finally {
    await repository.close();
    await rm(directory, { recursive: true, force: true });
  }
});

test("while another program holds the history's file, a task action waits for one delivery and a start for one, however many completions are open", async () => {
  const directory = await mkdtemp(join(tmpdir(), "bpmn-held-history-"));
  const repository = new SqliteWorkRepository(join(directory, "work.sqlite"));
  const history = new SqliteAuditRepository(join(directory, "audit.sqlite"), 1);
  const held = new DatabaseSync(join(directory, "audit.sqlite"));
  let [deliveries, answers, events] = [0, false, 0];
  const registration = {
    instance: {
      processInstanceId: "host-1",
      definition: {
        processId: "Order", version: 1, semanticProfile: "cibseven-2.2.0", startCapabilities: { messageStarts: [], timerStarts: [] }, sourceOverlay: null,
        source: { kind: "bpmnSource" as const, id: "order", sha256: "a".repeat(64), byteLength: 1, declaredEncoding: null, decodedAs: "UTF-8" as const },
      },
    },
    locator: "private:host-1",
  };
  const visible = async (id: { activation: number }) => ({
    registration, task: { id }, detail: { form: null }, storedClaim: await repository.getClaim({ hostingProcessInstanceId: "host-1", taskId: { ...taskId, ...id } }),
  });
  const mutations = new WorkMutationService({
    inPersonsTime: withoutPerson,
    work: { findVisibleTask: visible }, details: { findVisibleTaskDetail: visible }, repository, reportFailure: () => undefined,
    actors: new FakeActorResolver({ id: "demo-user", groups: [] }),
    gateway: {
      completeWork: async ({ stimulus: { commandId } }: { stimulus: { commandId: string } }) => {
        if (!answers) throw new Error("the answer was lost");
        return { kind: "semantic", commandId, outcome: "committed" };
      },
    },
    outbox: new WorkAuditOutboxService(repository, { record: async (item) => { deliveries += 1; return await history.record(item); } }),
    auditEvents: { create: (seed: object) => ({ ...structuredClone(seed), eventId: `held-${String(events += 1)}`, recordedAt }) },
  } as unknown as ConstructorParameters<typeof WorkMutationService>[0]);
  const start = async () => { await new WorkCompletionReconciliationService({ repository, mutations, reportFailure: (error) => assert.fail(error as Error) }).reconcileAll(); };
  const tried = async (step: Promise<unknown>) => {
    deliveries = 0;
    await step;
    return deliveries;
  };
  try {
    await repository.recordConfirmedProcessInstance(registration);
    held.exec("BEGIN IMMEDIATE");
    const ids = [1, 2, 3].map((activation) => ({ ...taskId, activation }));
    for (const id of ids) {
      const name = String(id.activation);
      assert.equal(await tried(mutations.claimTask(id, { actionId: `claim-${name}`, expectedGeneration: 0 })), 1);
      assert.equal(await tried(mutations.completeTask(`complete-${name}`, { taskId: id, expectedClaimGeneration: 1, submittedValues: [] })), 1);
    }
    assert.equal(await tried(start()), 1);

    held.exec("ROLLBACK");
    answers = true;
    await start();
    for (const { activation } of ids) assert.equal((await repository.getCompletionAction(`complete-${String(activation)}`))?.state, "committed");
    assert.deepEqual(await repository.listUndeliveredAuditEvents(), []);
  } finally {
    held.close();
    history.close();
    await repository.close();
    await rm(directory, { recursive: true, force: true });
  }
});

test("the local server starts and shows its lists beside an audit event that cannot be read, takes every action, and refuses a look at the history in words until it can", async () => {
  const dataDirectory = await mkdtemp(join(tmpdir(), "bpmn-undelivered-server-"));
  const port = await freePort();
  const origin = `http://127.0.0.1:${String(port)}`;
  const told: unknown[] = [];
  const start = async () => {
    const runtime = await createPlatformServer({
      host: "127.0.0.1", port, publicOrigin: origin, dataDirectory, maxSourceBytes: 1024 * 1024,
      temporalAddress: "127.0.0.1:7233", temporalTls: null, temporalNamespace: "default", temporalTaskQueue: "bpmn-semantic", temporalConnectTimeoutMs: 5_000,
      engineDeployment: { profiles: { "cibseven-2.2.0": [] }, servedRequirements: { timers: true, messages: true, effects: true, userTasks: true, calls: true } },
      fakeActorId: "demo-user", fakeActorGroups: ["reviewers", "operators"], operationsGroupId: "operators", maxWorkProcesses: 100, maxWorkTasks: 1_000,
    }, {
      engineHostRuntime: createMemoryEngineHostRuntime({ taskQueue: "bpmn-semantic" }),
      reportInternalFailure: ({ error }) => { told.push(error); },
      reportServiceFailure: (_family, error) => { told.push(error); },
    });
    await runtime.listen();
    return runtime;
  };
  const ask = async (path: string, body?: unknown) => {
    const response = await fetch(`${origin}${path}`, {
      ...(body === undefined ? {} : { method: "PUT", headers: { "content-type": "application/json" }, body: JSON.stringify(body) }), signal: AbortSignal.timeout(5_000),
    });
    const { error } = await response.json() as { error?: { code: string; message: string } };
    return [response.status, error?.code, error?.message];
  };
  const files = [join(dataDirectory, "work.sqlite"), join(dataDirectory, "process-instances.sqlite")];
  /** Each with the status it gets once it is looked at, since nobody has such a task or incident. */
  const actions: readonly (readonly [string, unknown, number])[] = [
    [workTaskClaimPath(taskId), { actionId: "claim-1", expectedGeneration: 0 }, 404],
    [workTaskCompletionPath("complete-1"), { taskId, expectedClaimGeneration: 1, submittedValues: [] }, 404],
    [incidentActionPath("retry-1"), { kind: "retryIncident", incidentId }, 409],
  ];
  let runtime = await start();
  try {
    await runtime.close();
    for (const [index, one] of stores.entries()) store(files[index]!, one, "{");
    runtime = await start();
    const failures = told.splice(0).filter((error) => error instanceof DiagnosedFailure && error.entry !== undefined) as DiagnosedFailure[];
    // The log names each once, however often the start meets it.
    assert.deepEqual([...new Set(failures.map(({ diagnosis, entry }) => JSON.stringify([diagnosis, entry])))].toSorted().map((told) => JSON.parse(told) as unknown),
      [DamagedEntryKind.IncidentAuditEvent, DamagedEntryKind.WorkAuditEvent].map((kind) => [FailureDiagnosis.AuditEventDamaged, { kind, ordinal: 1 }]));

    for (const path of [workTasksPath(), incidentsPath(), processInstancesPath({})]) assert.deepEqual(await ask(path), [200, undefined, undefined], path);
    const refused = [503, "operatorNeeded", AuditDeliveryStandsStillMessage];
    for (const [path, body, status] of actions) assert.equal((await ask(path, body))[0], status, path);
    for (const path of [workAuditPath(), incidentAuditPath()]) assert.deepEqual(await ask(path), refused, path);
    assert.ok(told.length > 0 && told.every(isUnreadableAuditEvent), "no refusal is an internal failure of its own");
    assert.deepEqual(stores.map((one, index) => undelivered(files[index]!, one)), [[1], [1]]);

    for (const [index, one] of stores.entries()) repair(files[index]!, one, 1);
    for (const [path, body, status] of actions) assert.equal((await ask(path, body))[0], status, path);
    for (const path of [workAuditPath(), incidentAuditPath()]) assert.equal((await ask(path))[0], 200, path);
    assert.deepEqual(stores.map((one, index) => undelivered(files[index]!, one)), [[], []]);

    // The history keeps another text of an event than the platform stored, so it never takes it over again.
    for (const [file, table] of [["audit.sqlite", "work_audit_events"], ["incident-audit.sqlite", "incident_audit_events"]] as const) {
      const database = new DatabaseSync(join(dataDirectory, file));
      database.exec(`UPDATE ${table} SET event_json = replace(event_json, '10:00', '11:00')`);
      database.close();
    }
    for (const [index, { table }] of stores.entries()) {
      const database = new DatabaseSync(files[index]!);
      database.exec(`UPDATE ${table} SET delivered = 0`);
      database.close();
    }
    told.length = 0;
    for (const [path, body, status] of actions) assert.equal((await ask(path, body))[0], status, path);
    for (const path of [workAuditPath(), incidentAuditPath()]) assert.deepEqual(await ask(path), [503, "operatorNeeded", ActionHistoryUnusableMessage], path);
    assert.deepEqual(told.map((error) => ((error as Error).cause as DiagnosedFailure).diagnosis), Array(2).fill(FailureDiagnosis.ActionHistoryDisagrees));
  } finally {
    await runtime.close();
    await rm(dataDirectory, { recursive: true, force: true });
  }
});

async function freePort(): Promise<number> {
  const server = createServer();
  await new Promise<void>((resolve) => { server.listen(0, "127.0.0.1", resolve); });
  const { port } = server.address() as AddressInfo;
  await new Promise<void>((resolve) => { server.close(() => { resolve(); }); });
  return port;
}
