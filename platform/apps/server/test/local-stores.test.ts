/** What a local server does with a data directory one of whose files is missing, empty or damaged. */
import assert from "node:assert/strict";
import { once } from "node:events";
import { mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync } from "node:fs";
import { createServer } from "node:http";
import type { AddressInfo } from "node:net";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";
import { test } from "node:test";

import { FailureDiagnosis, incidentAuditPath, processInstancesPath, workAuditPath, workTasksPath } from "@bpmn-lean/platform-contracts";
import { createMemoryEngineHostRuntime } from "@bpmn-lean/platform-engine-gateway/testing";
import { createFailureReporter } from "@bpmn-lean/platform-failure-log";
import { createPlatformServer, createStderrInternalFailureReporter, readPlatformServerConfig, reportPlatformServerFailure, runPlatformServer } from "@bpmn-lean/platform-server";
import type { PlatformServerConfig, PlatformServerCompositionOverrides } from "@bpmn-lean/platform-server";

import { localStoreNames, makeLocalStores } from "./support/local-stores.ts";

const environment = {
  PLATFORM_ENGINE_DEPLOYMENT_JSON: JSON.stringify({ profiles: {}, servedRequirements: { timers: true, messages: true, effects: true, userTasks: true, calls: true } }),
};
const quiet = { reportInternalFailure: () => undefined, reportServiceFailure: () => undefined, writeEngineLine: () => undefined };
const start = async (config: PlatformServerConfig, overrides: PlatformServerCompositionOverrides = {}) =>
  await createPlatformServer(config, { engineHostRuntime: createMemoryEngineHostRuntime({ taskQueue: "bpmn-semantic" }), ...quiet, ...overrides });

async function withLocalStores(use: (dataDirectory: string) => Promise<void>, names = localStoreNames): Promise<void> {
  const dataDirectory = mkdtempSync(join(tmpdir(), "bpmn-local-stores-"));
  try {
    await makeLocalStores(dataDirectory, names);
    await use(dataDirectory);
  } finally {
    rmSync(dataDirectory, { recursive: true, force: true });
  }
}

/** One row of what a start or a person stores, in a table of each file. */
const stored: Readonly<Record<string, string>> = {
  "definitions.sqlite": "INSERT INTO confirmed_process_instances (process_instance_id, public_instance_json, work_locator, state, operate_pending, work_pending) VALUES ('one', '{}', 'one', 'confirmed', 0, 0)",
  "process-instances.sqlite": "INSERT INTO incident_action_audit_outbox (event_id, action_id, action_outcome, event_json, delivered) VALUES ('one', 'one', 'reserved', '{}', 1)",
  "work.sqlite": "INSERT INTO work_audit_outbox (event_id, action_id, action_outcome, event_json, delivered) VALUES ('one', 'one', 'claimed', '{}', 1)",
  "audit.sqlite": "INSERT INTO work_audit_events VALUES (1, 'one', 'ada', 'one', 'one', 'claim', 'one', 'claimed', '{}')",
  "incident-audit.sqlite": "INSERT INTO incident_audit_events (ordinal, event_id, actor_id, hosting_process_instance_id, action_id, action_kind, outcome, event_json) VALUES (1, 'one', 'ada', 'one', 'one', 'cancelInstance', 'reserved', '{}')",
};

const bytesOf = (dataDirectory: string) => readdirSync(dataDirectory).toSorted().map((name) => [name, readFileSync(join(dataDirectory, name)).toString("base64")]);

/** What the start on `dataDirectory` says before it ends, which names no path. */
async function refusedStart(dataDirectory: string): Promise<Readonly<{ message?: string; file?: string }>> {
  const lines: string[] = [];
  await runPlatformServer({ ...environment, PLATFORM_DATA_DIRECTORY: dataDirectory, PLATFORM_PORT: String(await freePort()) }, {
    // One that starts all the same ends at once.
    createServer: start, lifecycle: { once: (_signal, stop) => { setImmediate(stop); }, off: () => undefined }, writeOrigin: () => undefined,
  }).then(
    () => assert.fail("the server must fail"),
    (error: unknown) => { reportPlatformServerFailure(error, (line) => lines.push(line)); },
  );
  assert.equal(lines.length, 1);
  assert.equal(lines[0]!.includes(dataDirectory), false, lines[0]);
  const { message, file } = (JSON.parse(lines[0]!) as { error: { message?: string; file?: string } }).error;
  return { ...(message === undefined ? {} : { message }), ...(file === undefined ? {} : { file }) };
}

for (const lost of localStoreNames) test(`a start is refused where ${lost} is missing or empty and another file holds data, and changes no file`, async () => {
  for (const [index, holding] of localStoreNames.filter((name) => name !== lost).entries()) await withLocalStores(async (dataDirectory) => {
    const database = new DatabaseSync(join(dataDirectory, holding));
    database.exec(stored[holding]!);
    database.close();
    if (index % 2 === 0) rmSync(join(dataDirectory, lost));
    else writeFileSync(join(dataDirectory, lost), "");
    const before = bytesOf(dataDirectory);
    assert.deepEqual(await refusedStart(dataDirectory), { message: FailureDiagnosis.LocalFileMissing, file: lost }, holding);
    assert.deepEqual(bytesOf(dataDirectory), before);
  });
});

test("a first start that was interrupted goes on, since none of its files holds data", async () => {
  for (const made of [...localStoreNames.map((_, index) => localStoreNames.slice(0, index)), ...localStoreNames.map((name) => [name])]) {
    await withLocalStores(async (dataDirectory) => {
      await (await start(readPlatformServerConfig({ ...environment, PLATFORM_DATA_DIRECTORY: dataDirectory }))).close();
      assert.deepEqual(readdirSync(dataDirectory).filter((name) => name.endsWith(".sqlite")).toSorted(), localStoreNames.toSorted(), String(made));
    }, made);
  }
});

for (const name of localStoreNames) test(`${name} is named where it is no database any more, and where its first page is damaged`, async () => {
  for (const [at, bytes] of [[0, Buffer.from("no database at all")], [100, Buffer.alloc(8, 0xff)]] as const) await withLocalStores(async (dataDirectory) => {
    const file = join(dataDirectory, name);
    const content = readFileSync(file);
    bytes.copy(content, at);
    writeFileSync(file, content);
    assert.deepEqual(await refusedStart(dataDirectory), { message: FailureDiagnosis.LocalFileDamaged, file: name }, String(at));
  });
});

for (const [name, path, status] of [
  ["definitions.sqlite", "/api/v1/definitions", 500], ["definitions.sqlite", "/readyz", 503], ["process-instances.sqlite", processInstancesPath({}), 500],
  ["work.sqlite", workTasksPath(), 500], ["audit.sqlite", workAuditPath(), 500], ["incident-audit.sqlite", incidentAuditPath(), 500],
] as const) {
  test(`a request to ${path} that meets a damaged page of ${name} names the file in the log and not in its answer`, async () => {
    await withLocalStores(async (dataDirectory) => {
      const port = await freePort();
      const lines: string[] = [];
      const runtime = await start(readPlatformServerConfig({
        ...environment, PLATFORM_DATA_DIRECTORY: dataDirectory, PLATFORM_PORT: String(port),
      }), {
        reportInternalFailure: createStderrInternalFailureReporter((line) => lines.push(line)),
        reportServiceFailure: createFailureReporter<string>("serviceFailure", { writeLine: (line) => { lines.push(line); } }),
      });
      try {
        const origin = await runtime.listen();
        const file = join(dataDirectory, name);
        const database = new DatabaseSync(file);
        const pageSize = Number(database.prepare("PRAGMA page_size").get()!["page_size"]);
        // SQLite keeps pages in memory until the file says that it changed.
        database.exec("CREATE TABLE changed (one TEXT); DROP TABLE changed");
        database.close();
        const content = readFileSync(file);
        writeFileSync(file, content.fill(0xff, pageSize));
        lines.length = 0;
        const answer = await fetch(`${origin}${path}`, { signal: AbortSignal.timeout(5_000) });
        const body = await answer.text();
        assert.deepEqual([answer.status, body.includes(name), body.includes(dataDirectory)], [status, false, false], body);
      } finally {
        await runtime.close();
      }
      assert.ok(lines.length > 0);
      for (const line of lines) {
        assert.equal(line.includes(dataDirectory), false, line);
        let { error } = JSON.parse(line) as { error: LoggedError };
        while (error.cause !== undefined) error = error.cause;
        assert.deepEqual([error.message, error.file], [FailureDiagnosis.LocalFileDamaged, name], line);
      }
    });
  });
}

type LoggedError = Readonly<{ message?: string; file?: string; cause?: LoggedError }>;

async function freePort(): Promise<number> {
  const server = createServer().listen(0, "127.0.0.1");
  await once(server, "listening");
  const { port } = server.address() as AddressInfo;
  server.close();
  await once(server, "close");
  return port;
}
