import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { EventEmitter } from "node:events";
import { existsSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

import { SqliteConfirmedProcessInstanceRepository, SqliteDefinitionRepository } from "@bpmn-lean/platform-definitions";
import { createPlatformServer, reportPlatformServerFailure, runPlatformServer } from "@bpmn-lean/platform-server";
import type { PlatformServerLifecycle } from "@bpmn-lean/platform-server";

const marker = "PRIVATE204";
const engineDeployment = {
  profiles: {},
  servedRequirements: { timers: true, messages: true, effects: true, userTasks: true, calls: true },
  effectStartToCloseMs: 30_000,
};
const environment = { PLATFORM_ENGINE_DEPLOYMENT_JSON: JSON.stringify(engineDeployment) };

test("a wrong setting is told in its own sentence, and the process exits with 1", () => {
  assert.deepEqual(serverProcess({ ...environment, PLATFORM_PORT: "http" }), {
    status: 1,
    stdout: "",
    stderr: "PLATFORM_PORT must be a positive safe integer\n",
  });
});

for (const [name, wrong, sentence] of [
  ["read from the environment", { PLATFORM_STORAGE_MODE: marker }, "PLATFORM_STORAGE_MODE must be local or shared"],
  ["checked as a whole", { PLATFORM_PUBLIC_ORIGIN: `http://runtime:${marker}@host` }, "publicOrigin must be an absolute HTTP or HTTPS origin without credentials, path, query, or fragment"],
  ["holding a list", { PLATFORM_FAKE_ACTOR_GROUPS_JSON: `["${marker}"` }, "PLATFORM_FAKE_ACTOR_GROUPS_JSON must be a strict JSON array"],
  ["holding the missing engine deployment", { PLATFORM_ENGINE_DEPLOYMENT_JSON: undefined }, "PLATFORM_ENGINE_DEPLOYMENT_JSON is required"],
  ["holding a wrong engine deployment", { PLATFORM_ENGINE_DEPLOYMENT_JSON: JSON.stringify({ ...engineDeployment, profiles: marker }) }, "engine deployment.profiles must be a JSON object"],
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
      "PLATFORM_MAX_SOURCE_BYTES", "PLATFORM_PARSER_DEADLINE_MS", "PLATFORM_TEMPORAL_CONNECT_TIMEOUT_MS", "PLATFORM_FAKE_ACTOR_GROUPS_JSON",
      "PLATFORM_MAX_WORK_PROCESSES", "PLATFORM_MAX_WORK_TASKS", "PLATFORM_ENGINE_DEPLOYMENT_JSON", "PLATFORM_WEB_ASSET_DIRECTORY",
    ].map((name) => ({ [name]: value })),
    { PLATFORM_FAKE_ACTOR_GROUPS_JSON: JSON.stringify([value, value]) },
    { PLATFORM_OPERATIONS_GROUP_ID: `${value}\ud800` },
    { PLATFORM_ENGINE_DEPLOYMENT_JSON: JSON.stringify({ ...engineDeployment, profiles: { [value]: false } }) },
    { PLATFORM_ENGINE_DEPLOYMENT_JSON: JSON.stringify({ ...engineDeployment, [value]: value }) },
  ];
  for (const settings of wrong) {
    const line = await toldBy(runPlatformServer({ ...environment, ...settings }));
    assert.match(line, /^(?:PLATFORM_[A-Z_]+|publicOrigin|engine deployment|profile 1 of engine deployment\.profiles) [^\n]+\n$/u, JSON.stringify(settings));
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
  ["empty web root", { PLATFORM_WEB_ASSET_DIRECTORY: "" }, "PLATFORM_WEB_ASSET_DIRECTORY must not be blank"],
] as const) {
  test(`a ${name} is a wrong setting`, async () => {
    assert.equal(await toldBy(runPlatformServer({ ...environment, ...settings })), `${sentence}\n`);
  });
}

test("a web root that is missing or no directory ends the start once, before anything is opened", () => {
  const parent = mkdtempSync(join(tmpdir(), "bpmn-server-failure-"));
  try {
    const file = join(parent, "file");
    writeFileSync(file, "");
    for (const webRoot of [join(parent, marker), file, join(file, "below")]) {
      for (const storage of [
        {},
        { PLATFORM_STORAGE_MODE: "shared", PLATFORM_POSTGRESQL_RUNTIME_URL: "postgresql://127.0.0.1:1/none", PLATFORM_PROJECTION_MAX_AGE_MS: "5000" },
      ]) {
        const dataDirectory = join(parent, "data");
        assert.deepEqual(
          serverProcess({ ...environment, ...storage, PLATFORM_DATA_DIRECTORY: dataDirectory, PLATFORM_WEB_ASSET_DIRECTORY: webRoot }),
          { status: 1, stdout: "", stderr: "PLATFORM_WEB_ASSET_DIRECTORY must name a directory that the server can read\n" },
        );
        assert.equal(existsSync(dataDirectory), false);
      }
    }
  } finally {
    rmSync(parent, { recursive: true, force: true });
  }
});

test("a stored value that fails the start stays out of the log, and the process exits with 1", () => {
  const dataDirectory = mkdtempSync(join(tmpdir(), "bpmn-server-failure-"));
  try {
    const databaseFile = join(dataDirectory, "definitions.sqlite");
    new SqliteDefinitionRepository(databaseFile).close();
    new SqliteConfirmedProcessInstanceRepository(databaseFile).close();
    const database = new DatabaseSync(databaseFile);
    database.prepare(`
      INSERT INTO confirmed_process_instances
        (process_instance_id, public_instance_json, work_locator, state, operate_pending, work_pending)
      VALUES ('process-1', ?, 'locator-1', 'confirmed', 0, 0)
    `).run(`{"${marker}":?}`);
    database.close();

    const { status, stdout, stderr } = serverProcess({ ...environment, PLATFORM_DATA_DIRECTORY: dataDirectory });
    assert.deepEqual([status, stdout], [1, ""]);
    const { message, error } = toldFailure(stderr);
    assert.equal(message, "The platform server could not start");
    assert.deepEqual([error.name, error.cause?.name], ["ConfirmedProcessInstanceStoredValueError", "SyntaxError"]);
    assert.ok(error.cause!.stack!.some((site) => site.includes("confirmed-process-instance-values.js")));
  } finally {
    rmSync(dataDirectory, { recursive: true, force: true });
  }
});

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

function serverProcess(settings: Readonly<Record<string, string>>) {
  const { status, stdout, stderr } = spawnSync(
    process.execPath,
    [fileURLToPath(new URL("../dist/main.js", import.meta.url))],
    { env: { PATH: process.env.PATH, ...settings }, encoding: "utf8", timeout: 30_000 },
  );
  return { status, stdout, stderr };
}
