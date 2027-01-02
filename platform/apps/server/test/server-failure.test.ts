import assert from "node:assert/strict";
import { spawn } from "node:child_process";
import { EventEmitter, once } from "node:events";
import { existsSync, mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { text } from "node:stream/consumers";
import { DatabaseSync } from "node:sqlite";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

import { sendingOnce } from "@bpmn-lean/platform-engine-gateway/testing";
import { FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import { createFailureReporter } from "@bpmn-lean/platform-failure-log";
import {
  createPlatformServer,
  createStderrInternalFailureReporter,
  readPlatformServerConfig,
  reportPlatformServerFailure,
  runPlatformServer,
} from "@bpmn-lean/platform-server";
import type { PlatformServerLifecycle } from "@bpmn-lean/platform-server";

import { makeLocalStores } from "./support/local-stores.ts";

const marker = "PRIVATE204";
const engineDeployment = {
  profiles: {},
  servedRequirements: { timers: true, messages: true, effects: true, userTasks: true, calls: true },
};
const environment = { PLATFORM_ENGINE_DEPLOYMENT_JSON: JSON.stringify(engineDeployment) };

test("a wrong setting is told in its own sentence, and the process exits with 1", async () => {
  assert.deepEqual(await serverProcess({ ...environment, PLATFORM_PORT: "http" }), {
    status: 1,
    stdout: "",
    stderr: "PLATFORM_PORT must be a positive safe integer\n",
  });
});

for (const [name, wrong, sentence] of [
  ["read from the environment", { PLATFORM_STORAGE_MODE: marker }, "PLATFORM_STORAGE_MODE must be local or shared"],
  ["checked as a whole", { PLATFORM_PUBLIC_ORIGIN: `http://runtime:${marker}@host` }, "PLATFORM_PUBLIC_ORIGIN must be an absolute HTTP or HTTPS origin without credentials, path, query, or fragment"],
  ["holding a list", { PLATFORM_FAKE_ACTOR_GROUPS_JSON: `["${marker}"` }, "PLATFORM_FAKE_ACTOR_GROUPS_JSON must be a strict JSON array"],
  ["holding the missing engine deployment", { PLATFORM_ENGINE_DEPLOYMENT_JSON: undefined }, "PLATFORM_ENGINE_DEPLOYMENT_JSON is required"],
  ["holding a wrong engine deployment", { PLATFORM_ENGINE_DEPLOYMENT_JSON: JSON.stringify({ ...engineDeployment, profiles: marker }) }, "PLATFORM_ENGINE_DEPLOYMENT_JSON.profiles must be a JSON object"],
] as const) {
  test(`a setting ${name} is told in its own sentence`, async () => {
    assert.equal(await toldBy(runPlatformServer({ ...environment, ...wrong })), `${sentence}\n`);
  });
}

test("no setting's sentence quotes its value or takes a second line, whatever the value holds", async () => {
  const value = `${marker}\nsecond`;
  const wrong: Readonly<Record<string, string>>[] = [
    ...[
      "PLATFORM_STORAGE_MODE", "PLATFORM_POSTGRESQL_RUNTIME_URL", "PLATFORM_PROJECTION_MAX_AGE_MS", "PLATFORM_PORT", "PLATFORM_PUBLIC_ORIGIN",
      "PLATFORM_MAX_SOURCE_BYTES", "PLATFORM_TEMPORAL_CONNECT_TIMEOUT_MS", "PLATFORM_FAKE_ACTOR_GROUPS_JSON", "PLATFORM_IDENTITY",
      "PLATFORM_GATEWAY_SECRET_FILE", "PLATFORM_GATEWAY_GROUPS_FORMAT", "PLATFORM_GATEWAY_PERSON_HEADER", "PLATFORM_GATEWAY_GROUPS_HEADER", "PLATFORM_GATEWAY_SIGN_OUT_URL",
      "PLATFORM_MAX_WORK_PROCESSES", "PLATFORM_MAX_WORK_TASKS", "PLATFORM_ENGINE_DEPLOYMENT_JSON", "PLATFORM_WEB_ASSET_DIRECTORY",
    ].map((name) => ({ [name]: value })),
    { PLATFORM_FAKE_ACTOR_GROUPS_JSON: JSON.stringify([value, value]) },
    { PLATFORM_OPERATIONS_GROUP_ID: `${value}\ud800` },
    { PLATFORM_TEMPORAL_ADDRESS: value },
    { PLATFORM_TEMPORAL_ADDRESS: `localhost:${marker}`, PLATFORM_TEMPORAL_TLS: "off" },
    { PLATFORM_TEMPORAL_TASK_QUEUE: `__temporal_${marker}` },
    { PLATFORM_TEMPORAL_API_KEY: value },
    ...["PLATFORM_TEMPORAL_TLS_CA_FILE", "PLATFORM_TEMPORAL_TLS_CERT_FILE", "PLATFORM_TEMPORAL_TLS_KEY_FILE", "PLATFORM_TEMPORAL_API_KEY_FILE"]
      .flatMap((name) => ["off", "on"].map((mode) => ({ PLATFORM_TEMPORAL_TLS: mode, [name]: value }))),
    { PLATFORM_ENGINE_DEPLOYMENT_JSON: JSON.stringify({ ...engineDeployment, profiles: { [value]: false } }) },
    { PLATFORM_ENGINE_DEPLOYMENT_JSON: JSON.stringify({ ...engineDeployment, [value]: value }) },
  ];
  for (const settings of wrong) {
    const line = await toldBy(runPlatformServer({ ...environment, ...settings }));
    assert.match(line, /^(?:profile 1 of )?PLATFORM_[A-Z_]+(?:\.profiles)?:? [^\n]+\n$/u, JSON.stringify(settings));
    assert.equal(line.includes(marker), false, line);
  }
});

test("a foreign error behind the deployment reader is not told as a setting", async () => {
  const deployment = { ...engineDeployment, get profiles(): never { throw new TypeError(marker); } };
  const { error } = toldFailure(await toldBy(runPlatformServer(environment, {
    createServer: (config) => createPlatformServer({ ...config, engineDeployment: deployment }),
  })));
  assert.equal(error.name, "TypeError");
});

for (const [name, settings, sentence] of [
  ["blank PostgreSQL address", { PLATFORM_STORAGE_MODE: "shared", PLATFORM_POSTGRESQL_RUNTIME_URL: " \t", PLATFORM_PROJECTION_MAX_AGE_MS: "5000" }, "PLATFORM_POSTGRESQL_RUNTIME_URL must not be blank"],
  ["blank engine address", { PLATFORM_TEMPORAL_ADDRESS: " " }, "PLATFORM_TEMPORAL_ADDRESS must not be blank"],
  ["engine address as a URL", { PLATFORM_TEMPORAL_ADDRESS: "https://temporal.internal:7233", PLATFORM_TEMPORAL_TLS: "on" }, "PLATFORM_TEMPORAL_ADDRESS must be host:port with a port from 1 to 65535, without https://, a path or a name before an @"],
  ["engine address without a word on TLS", { PLATFORM_TEMPORAL_ADDRESS: "temporal.internal:7233" }, "PLATFORM_TEMPORAL_TLS must be on or off, since PLATFORM_TEMPORAL_ADDRESS names a server"],
  ["sign-in by a gateway in local mode", { PLATFORM_IDENTITY: "gateway", PLATFORM_GATEWAY_SECRET_FILE: `/nowhere/${marker}` }, "PLATFORM_IDENTITY gateway is available only in shared storage mode"],
  ["shared server that does not say who people are", { PLATFORM_STORAGE_MODE: "shared", PLATFORM_POSTGRESQL_RUNTIME_URL: "postgresql://127.0.0.1:1/none", PLATFORM_PROJECTION_MAX_AGE_MS: "5000" }, "PLATFORM_IDENTITY is required in shared storage mode: with gateway people work under their own names, with singleUser everybody who reaches the server acts as the same person"],
  ["empty web root", { PLATFORM_WEB_ASSET_DIRECTORY: "" }, "PLATFORM_WEB_ASSET_DIRECTORY must not be blank"],
] as const) {
  test(`a ${name} is a wrong setting`, async () => {
    assert.equal(await toldBy(runPlatformServer({ ...environment, ...settings })), `${sentence}\n`);
  });
}

test("a web root that is missing or no directory ends the start once, before anything is opened", async () => {
  const parent = mkdtempSync(join(tmpdir(), "bpmn-server-failure-"));
  try {
    const file = join(parent, "file");
    writeFileSync(file, "");
    const cases = [join(parent, marker), file, join(file, "below")].flatMap((webRoot) => [
      {},
      { PLATFORM_STORAGE_MODE: "shared", PLATFORM_POSTGRESQL_RUNTIME_URL: "postgresql://127.0.0.1:1/none", PLATFORM_PROJECTION_MAX_AGE_MS: "5000", PLATFORM_IDENTITY: "singleUser" },
    ].map((storage) => ({ ...storage, PLATFORM_WEB_ASSET_DIRECTORY: webRoot })));
    // At once, since each start loads the whole server, which is most of its time.
    await Promise.all(cases.map(async (settings, index) => {
      const dataDirectory = join(parent, `data-${String(index)}`);
      assert.deepEqual(
        { settings, ...await serverProcess({ ...environment, ...settings, PLATFORM_DATA_DIRECTORY: dataDirectory }) },
        { settings, status: 1, stdout: "", stderr: '{"event":"starting","program":"server","revision":null}\nPLATFORM_WEB_ASSET_DIRECTORY must name a directory that the server can read\n' },
      );
      assert.equal(existsSync(dataDirectory), false);
    }));
  } finally {
    rmSync(parent, { recursive: true, force: true });
  }
});

/** Stands in the names of a process, of a planned start and of an instance, by which the operator finds the row. */
const name = "row-1";
const [namedProcess, namedStart, namedInstance] = [`process-${name}`, `start-${name}`, `instance-${name}`];

/** A stored JSON text that nobody can read, and that a parser's message quotes. */
const unreadable = `{"${marker}":?}`;

/** A data directory with the local databases of this release, all empty, before `damage` writes to them. */
async function withLocalData(
  damage: (insert: (file: string, table: string, row: Readonly<Record<string, string | number | Uint8Array>>) => void) => void,
  use: (dataDirectory: string) => void | Promise<void>,
): Promise<void> {
  const dataDirectory = mkdtempSync(join(tmpdir(), "bpmn-server-failure-"));
  try {
    await makeLocalStores(dataDirectory);
    damage((file, table, row) => {
      const database = new DatabaseSync(join(dataDirectory, file));
      const columns = Object.keys(row);
      database.prepare(`INSERT INTO ${table} (${columns.join()}) VALUES (${columns.map(() => "?").join()})`).run(...Object.values(row));
      database.close();
    });
    await use(dataDirectory);
  } finally {
    rmSync(dataDirectory, { recursive: true, force: true });
  }
}

test("an audit event that cannot be read stays out of the log, which names its place once, and the server starts", () => sendingOnce(async () => {
  const events = [
    ["process-instances.sqlite", "incident_action_audit_outbox", "incidentAuditEvent", "OperateIncidentStoredValueError", "sqlite-incident-action-repository.js"],
    ["work.sqlite", "work_audit_outbox", "workAuditEvent", "WorkRepositoryStoredValueError", "sqlite-work-repository.js"],
  ] as const;
  const lines: string[] = [];
  await withLocalData((insert) => {
    for (const [file, table] of events) insert(file, table, { event_id: marker, action_id: marker, action_outcome: "committed", event_json: unreadable, delivered: 0 });
  }, async (dataDirectory) => {
    const runtime = await createPlatformServer(readPlatformServerConfig({ ...environment, PLATFORM_DATA_DIRECTORY: dataDirectory, PLATFORM_TEMPORAL_CONNECT_TIMEOUT_MS: "100" }), {
      reportInternalFailure: createStderrInternalFailureReporter((line) => lines.push(line)),
      reportServiceFailure: createFailureReporter<string>("serviceFailure", { writeLine: (line) => { lines.push(line); } }),
    });
    await runtime.close();
  });
  for (const line of lines) assert.equal(line.includes(marker), false, line);
  const told = lines.map((line) => (JSON.parse(line) as Readonly<{ error: Told & Readonly<{ entry?: unknown }> }>).error).filter(({ entry }) => entry !== undefined);
  assert.deepEqual(told.map(({ name, message, entry, cause }) => [name, message, entry, cause?.name]),
    events.map(([, , kind, wrapper]) => ["DiagnosedFailure", FailureDiagnosis.AuditEventDamaged, { kind, ordinal: 1 }, wrapper]));
  for (const [index, { stack, cause }] of told.entries()) {
    assert.ok(cause!.cause !== undefined && !JSON.stringify(cause).includes('"message"'), "a cause tells its class and place alone");
    assert.ok(stack!.some((site) => site.includes(events[index]![4])), JSON.stringify(stack));
  }
}));

// An event in the action history whose delivery nobody noted, as after a crash between the two, is compared with what was delivered. Where the two differ, the history does not go on and the start does.
test("a history that disagrees with what was done keeps no start, and the log names where and no stored value", async () => {
  const recordedAt = "2026-12-31T00:00:00.000Z";
  const cancelled = { eventId: "event-1", actorId: "ada", recordedAt, hostingProcessInstanceId: "order-1", actionId: "action-1", actionKind: "cancelInstance", outcome: "reserved" };
  const claimed = {
    eventId: "event-1", actorId: "ada", recordedAt, hostingProcessInstanceId: "order-1", taskId: { processInstanceId: "order-1", elementId: "Check", activation: 1 },
    action: { kind: "claim", actionId: "action-1", outcome: "claimed" },
  };
  const common = { ordinal: 1, event_id: marker, actor_id: marker, hosting_process_instance_id: marker, action_id: marker, event_json: unreadable };
  const cases = [
    ["process-instances.sqlite", "incident_action_audit_outbox", cancelled, cancelled.outcome, "incident-audit.sqlite", "incident_audit", { ...common, action_kind: "cancelInstance", outcome: "reserved" }, "sqlite-incident-audit-repository.js"],
    ["work.sqlite", "work_audit_outbox", claimed, claimed.action.outcome, "audit.sqlite", "work_audit", { ...common, task_process_instance_id: marker, action_kind: "claim", action_outcome: "claimed" }, "sqlite-audit-repository.js"],
  ] as const;
  for (const [file, outbox, event, outcome, historyFile, history, damaged, thrownIn] of cases) await sendingOnce(async () => {
    await withLocalData((insert) => {
      insert(file, outbox, { event_id: "event-1", action_id: "action-1", action_outcome: outcome, event_json: JSON.stringify(event), delivered: 0 });
    }, async (dataDirectory) => {
      const database = new DatabaseSync(join(dataDirectory, historyFile));
      const columns = Object.keys(damaged);
      database.prepare(`INSERT INTO ${history}_events (${columns.join()}) VALUES (${columns.map(() => "?").join()})`).run(...Object.values(damaged));
      database.exec(`UPDATE ${history}_sink_head SET head = 1`);
      database.close();
      const lines: string[] = [];
      const runtime = await createPlatformServer(readPlatformServerConfig({ ...environment, PLATFORM_DATA_DIRECTORY: dataDirectory, PLATFORM_TEMPORAL_CONNECT_TIMEOUT_MS: "100" }), {
        reportInternalFailure: createStderrInternalFailureReporter((line) => lines.push(line)),
        reportServiceFailure: createFailureReporter<string>("serviceFailure", { writeLine: (line) => { lines.push(line); } }),
      });
      await runtime.close();
      for (const line of lines) assert.equal(line.includes(marker), false, line);
      const told = lines.map((line) => (JSON.parse(line) as Readonly<{ error: Told }>).error);
      assert.equal(told.filter((error) => (error.cause ?? error).stack?.some((site) => site.includes(thrownIn)) === true).length, 1, lines.join("\n"));
      assert.ok(told.some((error) => error.cause?.message === FailureDiagnosis.ActionHistoryDisagrees), lines.join("\n"));
      const outboxStore = new DatabaseSync(join(dataDirectory, file));
      assert.deepEqual(outboxStore.prepare(`SELECT delivered FROM ${outbox}`).all().map(({ delivered }) => delivered), [0]);
      outboxStore.close();
    });
  });
});

test("of a row the start passes over, the log tells the names and no other stored value", () => sendingOnce(async () => {
  const sha256 = "a".repeat(64);
  const definition = {
    process_id: namedProcess, version: 1, source_kind: "bpmnSource", source_id: marker, source_sha256: sha256, source_byte_length: 1,
    semantic_profile: marker, start_capabilities_json: unreadable,
  };
  const instance = { public_instance_json: unreadable, work_locator: marker, operate_pending: 0, work_pending: 0 };
  const lines: string[] = [];
  await withLocalData((insert) => {
    insert("definitions.sqlite", "definition_versions", definition);
    insert("definitions.sqlite", "definition_schedules", {
      ...definition, schedule_id: namedStart, timer_start_event_id: marker, timer_duration_ms: 1, due_at: marker,
      process_instance_id: namedInstance, host_schedule_id: marker, state: "creating", cleanup_complete: 0,
    });
    insert("definitions.sqlite", "message_start_publications", {
      ...definition, publication_id: marker, message_start_event_id: marker, message_interface_id: marker, message_interface_operation_id: marker,
      message_id: marker, process_instance_id: marker, command_id: marker, workflow_id: marker, intent_protocol: marker, intent_sha256: sha256, state: "reserved",
    });
    insert("definitions.sqlite", "confirmed_process_instances", { ...instance, process_instance_id: namedInstance, state: "confirmed" });
    insert("definitions.sqlite", "confirmed_process_instances", { ...instance, process_instance_id: `${namedInstance}-reserved`, state: "reserved", direct_intent_json: unreadable, direct_start_command: Buffer.from(marker) });
    insert("process-instances.sqlite", "incident_actions", {
      action_id: marker, actor_id: marker, hosting_process_instance_id: marker, incident_process_instance_id: marker, incident_element_id: marker,
      incident_activation: 1, incident_generation: 1, action_kind: "retryIncident", binding_json: unreadable, state: "submitting",
    });
    insert("work.sqlite", "work_completions", {
      action_id: marker, actor_id: marker, hosting_process_instance_id: marker, task_process_instance_id: marker, element_id: marker,
      activation: 1, claim_generation: 1, binding_json: unreadable, state: "submitting",
    });
  }, async (dataDirectory) => {
    const runtime = await createPlatformServer(
      readPlatformServerConfig({ ...environment, PLATFORM_DATA_DIRECTORY: dataDirectory }),
      { reportInternalFailure: createStderrInternalFailureReporter((line) => lines.push(line)) },
    );
    await runtime.close();
  });
  assert.deepEqual(lines.map((line) => (JSON.parse(line) as { route: string }).route), [
    "confirmedInstanceBootstrap", "confirmedInstanceBootstrap", "incidentActionRecovery", "definitionRegistrationRecovery", "directStartRecovery",
    "definitionScheduleRecovery", "messageStartPublicationRecovery", "workCompletionRecovery",
  ]);
  const ofInstance = lines.slice(0, 2).map((line) => (JSON.parse(line) as Readonly<{ error: Told & Readonly<{ processInstanceId?: string }> }>).error);
  assert.deepEqual(ofInstance.map(({ message, processInstanceId }) => [message, processInstanceId]), [
    [FailureDiagnosis.InstanceStartDamaged, namedInstance], [FailureDiagnosis.InstanceRecordDamaged, namedInstance],
  ], "one line for its start, and one because no record of it can stand in for that");
  for (const line of lines) assert.equal(line.includes(marker), false, line);
  const entries = lines.filter((line) => line.includes('"entry"'));
  assert.equal(entries.length, 1);
  assert.ok(entries[0]!.includes(`"entry":${JSON.stringify({ kind: "definitionVersion", processId: namedProcess, version: 1 })}`), "the operator finds the row by it");
}));

for (const [file, epoch] of [
  ["definitions.sqlite", 5],
  ["process-instances.sqlite", 5],
  ["work.sqlite", 2],
  ["audit.sqlite", 999],
  ["incident-audit.sqlite", 3],
] as const) {
  test(`a start refused for the epoch of ${file} leaves an earlier release's whole directory as it was`, async () => {
    await withLocalData(() => undefined, async (dataDirectory) => {
      const execute = (name: string, sql: string): void => {
        const database = new DatabaseSync(join(dataDirectory, name));
        database.exec(sql);
        database.close();
      };
      // Two of the stores a start brings to the present epoch in place.
      execute("definitions.sqlite", [
        ...["definition_versions", "definition_schedules", "message_start_publications"]
          .flatMap((table) => ["source_overlay_id", "source_overlay_sha256"].map((column) => `ALTER TABLE ${table} DROP COLUMN ${column}`)),
        "PRAGMA user_version = 4",
      ].join(";"));
      execute("work.sqlite", "PRAGMA user_version = 3");
      execute(file, `PRAGMA user_version = ${epoch}`);
      const stored = () => readdirSync(dataDirectory).toSorted().map((name) => [name, readFileSync(join(dataDirectory, name)).toString("base64")]);
      const before = stored();
      await assert.rejects(
        createPlatformServer(readPlatformServerConfig({ ...environment, PLATFORM_DATA_DIRECTORY: dataDirectory })),
        { name: /SchemaResetRequiredError$/u },
      );
      const changed = stored().filter(([name, bytes]) => before.find(([earlier]) => earlier === name)?.[1] !== bytes).map(([name]) => name);
      assert.deepEqual(changed, []);
    });
  });
}

for (const [file, store] of [
  ["definitions.sqlite", "definitions"],
  ["process-instances.sqlite", "Operate"],
  ["work.sqlite", "Work"],
  ["audit.sqlite", "Work audit"],
  ["incident-audit.sqlite", "incident audit"],
] as const) {
  test(`a local ${store} database of another schema is told with what to do`, async () => {
    const dataDirectory = mkdtempSync(join(tmpdir(), "bpmn-server-failure-"));
    try {
      const database = new DatabaseSync(join(dataDirectory, file));
      database.exec(`CREATE TABLE ${marker} (id TEXT); PRAGMA user_version = 99`);
      database.close();
      const { error } = toldFailure(await toldBy(
        runPlatformServer({ ...environment, PLATFORM_DATA_DIRECTORY: dataDirectory }),
      ));
      assert.match(error.name, /SchemaResetRequiredError$/u);
      assert.equal(
        error.message,
        `The local ${store} database does not have the schema of this release; keep the old PLATFORM_DATA_DIRECTORY and set it to a new, empty directory, because the local databases belong together`,
      );
    } finally {
      rmSync(dataDirectory, { recursive: true, force: true });
    }
  });
}

test("a parser's quotation of what it read stays out of the log", async () => {
  const { message, error } = toldFailure(await toldBy(runPlatformServer(environment, {
    createServer: async () => JSON.parse(`{"${marker}":?}`) as never,
  })));
  assert.equal(message, "The platform server could not start");
  assert.equal(error.name, "SyntaxError");
});

test("a failed connection is told by its code, without the address and password in its text", async () => {
  const refused = Object.assign(
    new Error(`cannot reach postgresql://runtime:${marker}@database/platform`),
    { code: "ECONNREFUSED" },
  );
  const { message, error } = toldFailure(await toldBy(runPlatformServer(environment, {
    createServer: async () => { throw refused; },
  })));
  assert.equal(message, "The platform server could not start");
  assert.deepEqual([error.name, error.code], ["Error", "ECONNREFUSED"]);
});

test("a failed start whose cleanup fails too tells both failures", async () => {
  const { message, error } = toldFailure(await toldBy(runPlatformServer(environment, {
    createServer: async () => ({
      listen: async () => { throw Object.assign(new Error(marker), { code: "EADDRINUSE" }); },
      close: async () => { throw new RangeError(marker, { cause: Object.assign(new Error(marker), { code: "EIO" }) }); },
    }),
    lifecycle: new EventEmitter() as PlatformServerLifecycle,
  })));
  assert.equal(message, "The platform server could not start");
  assert.equal(error.name, "AggregateError");
  assert.deepEqual(error.errors!.map(({ name, code, cause }) => [name, code, cause?.code]), [
    ["Error", "EADDRINUSE", undefined],
    ["RangeError", undefined, "EIO"],
  ]);
});

test("a failed close is told as one", async () => {
  const lifecycle = new EventEmitter();
  const { message, error } = toldFailure(await toldBy(runPlatformServer(environment, {
    createServer: async () => ({
      listen: async () => "http://127.0.0.1:3000",
      close: async () => { throw new RangeError(marker); },
    }),
    lifecycle: lifecycle as PlatformServerLifecycle,
    writeOrigin: () => { lifecycle.emit("SIGTERM"); },
  })));
  assert.equal(message, "The platform server could not close");
  assert.equal(error.name, "RangeError");
});

test("a failure of failures ends, however it refers to itself", () => {
  const cyclic = new AggregateError([], marker);
  cyclic.errors.push(...Array(8).fill(cyclic));
  (cyclic as { cause?: unknown }).cause = cyclic;
  const lines: string[] = [];
  reportPlatformServerFailure(cyclic, (line) => lines.push(line));
  assert.equal(lines.length, 1);
  const { error } = toldFailure(lines[0]!);
  assert.deepEqual([error.cause?.name, error.errors?.length], ["AggregateError", 7]);
  assert.ok(lines[0]!.split('"AggregateError"').length - 1 <= 9);
});

test("a closed stderr does not turn one failure into another", () => {
  for (const error of [new Error("cause"), undefined]) {
    assert.doesNotThrow(() => reportPlatformServerFailure(error, () => { throw new Error("stderr closed"); }));
  }
});

type Told = Readonly<{
  name: string;
  message?: string;
  code?: string;
  stack?: readonly string[];
  cause?: Told;
  errors?: readonly Told[];
}>;

/** What the entry point writes when the server ends with a failure. */
async function toldBy(running: Promise<void>): Promise<string> {
  const lines: string[] = [];
  await running.then(
    () => assert.fail("the server must fail"),
    (error: unknown) => reportPlatformServerFailure(error, (line) => lines.push(line)),
  );
  assert.equal(lines.length, 1);
  return lines[0]!;
}

function toldFailure(line: string): Readonly<{ message: string; error: Told }> {
  assert.equal(line.includes(marker), false, line);
  assert.equal(line.indexOf("\n"), line.length - 1);
  const record = JSON.parse(line) as { event: string; message: string; error: Told };
  assert.deepEqual(Object.keys(record), ["event", "message", "error"]);
  assert.equal(record.event, "serverFailure");
  return record;
}

async function serverProcess(settings: Readonly<Record<string, string>>) {
  const server = spawn(
    process.execPath,
    [fileURLToPath(new URL("../dist/main.js", import.meta.url))],
    { env: { PATH: process.env.PATH, ...settings }, stdio: ["ignore", "pipe", "pipe"], timeout: 30_000 },
  );
  const [stdout, stderr, [status]] = await Promise.all([text(server.stdout), text(server.stderr), once(server, "close") as Promise<[number | null]>]);
  return { status, stdout, stderr };
}
