/** A start bears its caller's identity: however often and whenever it is sent, there is one instance, and the stored row answers. */
import assert from "node:assert/strict";
import { execFile } from "node:child_process";
import { readFile } from "node:fs/promises";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";
import { test } from "node:test";
import { promisify } from "node:util";

import { decodeWorkTaskSnapshot, definitionVersionStartPath, workTasksPath } from "@bpmn-lean/platform-contracts";
import type { DeployedDefinitionVersion } from "@bpmn-lean/platform-contracts";

import { instanceIdCommand, localWorkflowIdQuery } from "../../../modules/definitions/test/support/open-start-guide.ts";
import { repositoryFile, withSilenceableServer } from "./support/silenceable-server.ts";
import type { Answer, SilenceableServer } from "./support/silenceable-server.ts";

const starting = (value: string) => JSON.stringify({ initialVariables: [{ name: "note", value: { kind: "string", value } }] });
const instanceOf = ({ status, body }: Answer): string => {
  assert.ok(status === 200 || status === 201, JSON.stringify(body));
  return (body as Readonly<{ instance: Readonly<{ processInstanceId: string }> }>).instance.processInstanceId;
};

type Started = Readonly<{
  server: SilenceableServer;
  definition: DeployedDefinitionVersion;
  start: (startId: string, value?: string, version?: number) => Promise<Answer>;
  /** The instances with an open task, which every instance of the model has. */
  instances: () => Promise<readonly string[]>;
}>;

const withDefinition = (use: (started: Started) => Promise<void>) => withSilenceableServer(async (server) => {
  const definition = await server.deploy("review.bpmn", "cibseven-2.2.0", await readFile(repositoryFile("scenarios/user-task-assignment-form-metadata/process.bpmn")));
  await use({
    server, definition,
    start: (startId, value = "a", version = definition.version) =>
      server.send("PUT", definitionVersionStartPath(definition.processId, version, startId), starting(value)),
    instances: async () => decodeWorkTaskSnapshot((await server.send("GET", workTasksPath())).body).tasks.map(({ task }) => task.id.processInstanceId),
  });
});

for (const [when, asked] of [
  ["before the start is stored", () => true],
  ["after it was sent", (name: string) => name === "start" || name === "describe"],
] as const) {
  test(`a repeat after an uncertain answer finds the same instance, when the engine fell silent ${when}`, { timeout: 30_000 }, async () => {
    await withDefinition(async ({ server, start, instances }) => {
      await server.restart(300);
      server.engine.fallSilent(asked);
      for (const { status, body } of [await start("once"), await start("once")]) {
        assert.deepEqual([status, (body as Readonly<{ error: Readonly<{ code: string }> }>).error.code], [503, "startUndecided"]);
      }
      server.engine.answerAgain();
      const deadline = Date.now() + 5_000;
      let repeated = await start("once");
      while (repeated.status === 503 && Date.now() < deadline) repeated = await start("once");
      await server.restart();
      assert.deepEqual(await instances(), [instanceOf(repeated)]);
      assert.equal((await start("once")).status, 200);
    });
  });
}

test("two starts of one identity at once give one instance", { timeout: 30_000 }, async () => {
  await withDefinition(async ({ start, instances }) => {
    const answers = await Promise.all(Array.from({ length: 6 }, () => start("both")));
    assert.equal(answers.filter(({ status }) => status === 201).length, 1);
    // One that meets the other's start under way is told that it is undecided.
    for (const { status } of answers) assert.ok(status !== undefined && [200, 201, 503].includes(status));
    const again = await start("both");
    assert.equal(again.status, 200);
    assert.deepEqual(await instances(), [instanceOf(again)]);
  });
});

test("one identity takes one set of values, also when two come at once", { timeout: 30_000 }, async () => {
  await withDefinition(async ({ start, instances }) => {
    const first = await start("one");
    const other = await start("one", "b");
    assert.equal(other.status, 409, JSON.stringify(other.body));
    assert.equal((other.body as Readonly<{ error: Readonly<{ code: string }> }>).error.code, "conflict");
    assert.deepEqual(await instances(), [instanceOf(first)]);

    const statuses = (await Promise.all([start("race", "a"), start("race", "b")])).map(({ status }) => status).sort();
    assert.deepEqual(statuses, [201, 409]);
    assert.equal((await instances()).length, 2);
  });
});

test("another version, another process or another identity is another start", { timeout: 30_000 }, async () => {
  await withDefinition(async ({ server, definition, start }) => {
    const source = await readFile(repositoryFile("scenarios/user-task-assignment-form-metadata/process.bpmn"), "utf8");
    const second = await server.deploy("review.bpmn", "cibseven-2.2.0", source);
    assert.equal(second.version, definition.version + 1);
    const started = [await start("x"), await start("x", "a", second.version), await start("y")];
    assert.deepEqual(started.map(({ status }) => status), [201, 201, 201]);
    assert.equal(new Set(started.map(instanceOf)).size, 3);
  });
});

test("the stored start answers a repeat without the engine, whatever became of the instance, also after a restart", { timeout: 30_000 }, async () => {
  await withDefinition(async ({ server, start }) => {
    const instance = instanceOf(await start("kept"));
    await server.restart();
    // As when the instance has ended and Temporal has deleted it: nobody asks.
    server.engine.fallSilent();
    const asked = server.engine.unanswered();
    const repeated = await start("kept");
    assert.deepEqual([repeated.status, instanceOf(repeated)], [200, instance]);
    assert.equal((await start("kept", "b")).status, 409);
    assert.equal(server.engine.unanswered(), asked);
  });
});

test("the README leads from a start ID to the row of its start and its Workflow in the engine", { timeout: 30_000 }, async () => {
  await withDefinition(async ({ server, definition, start }) => {
    const startId = "1/2 – \"ü\"";
    const instance = instanceOf(await start(startId));
    const { stdout } = await promisify(execFile)("/bin/sh", ["-c", instanceIdCommand(definition.processId, definition.version, startId)]);
    assert.equal(stdout, `${instance}\n`);
    await server.close();

    const database = new DatabaseSync(join(server.dataDirectory, "definitions.sqlite"), { readOnly: true });
    const row = database.prepare(localWorkflowIdQuery(instance)).get();
    database.close();

    assert.equal(row?.["state"], "confirmed");
    assert.equal(await server.engine.hasWorkflow(String(row["workflow_id"])), true);
  });
});

test("the former address of a start is gone", { timeout: 30_000 }, async () => {
  await withDefinition(async ({ server, definition }) => {
    const { status } = await server.send("POST", `/api/v1/definitions/${definition.processId}/versions/${definition.version}/start`, starting("a"));
    assert.equal(status, 404);
  });
});
