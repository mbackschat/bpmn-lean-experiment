/**
 * The engine API sends an instance its inputs in one place, `submitCommand`, under the name of their content, so that one
 * sent again is answered as the first time (`@bpmn-lean/temporal-host` `inputUpdateId`). A second sender would lack that.
 */
import assert from "node:assert/strict";
import { readFile, readdir } from "node:fs/promises";
import { test } from "node:test";

import { completeWork, engineProcessLocatorForCanonicalProcess } from "@bpmn-lean/engine-api";

import { testHost, testPopulation } from "./support.ts";

const sources = new URL("../src/", import.meta.url);

test("one place of the engine API sends an instance its inputs, and names them by their content", async () => {
  const sends: string[] = [];
  const holds: string[] = [];
  for (const file of (await readdir(sources)).filter((name) => name.endsWith(".ts"))) {
    const source = await readFile(new URL(file, sources), "utf8");
    // A population command is no input of an instance: the ingress keeps its own ledger.
    for (const [call] of source.matchAll(/(?<!\bpopulation)\??\.(?:command|deliver|timerFire|effectResult)\s*\([^;]*;/gu)) sends.push(`${file}: ${call}`);
    // The port under another name, which the search above would not follow.
    for (const [held] of source.matchAll(/\bhost\.processes\b(?!\s*\.)|\{[^{}]*\bprocesses\b[^{}]*\}\s*=|\bsubmitUpdate\b/gu)) holds.push(`${file}: ${held}`);
  }
  assert.deepEqual(sends, ['process-observation.ts: .command(workflowId, stimulus, inputUpdateId("command", stimulus), sendBeforeEpochMs);']);
  assert.deepEqual(holds, []);
});

test("a value nested deeper than the kernel decodes is refused before anything is sent", async () => {
  const sent: string[] = [];
  const host = testHost();
  const command: typeof host.processes.command = async (workflowId) => {
    sent.push(workflowId);
    return { outcome: "committed", code: null, revision: 1 };
  };
  type Value = Parameters<typeof completeWork>[0]["completion"]["values"][number]["value"];
  const lists = (depth: number): Value => Array.from({ length: depth }).reduce<Value>((inner) => ({ kind: "list", value: [inner] }), { kind: "null" });
  const complete = async (value: Value) => completeWork({
    host: { ...host, processes: { ...host.processes, command } as typeof host.processes },
    locator: engineProcessLocatorForCanonicalProcess(testPopulation, "I"), hostingProcessInstanceId: "I",
    completion: { commandId: "c", taskId: { processInstanceId: "I", elementId: "T", activation: 1 }, values: [{ name: "x", value }] },
  }, Infinity);
  for (const depth of [100, 5_000]) await assert.rejects(complete(lists(depth)), /^TypeError: values\.value nests too many levels/u);
  assert.deepEqual(sent, []);
  await complete(lists(4));
  assert.equal(sent.length, 1);
});

test("equal content has one name whatever the order of its keys, other content another", async () => {
  const names: (string | undefined)[] = [];
  const host = testHost();
  const command: typeof host.processes.command = async (_workflowId, _stimulus, updateId) => {
    names.push(updateId);
    return { outcome: "committed", code: null, revision: 1 };
  };
  const complete = (values: Parameters<typeof completeWork>[0]["completion"]["values"], commandId = "c") => completeWork({
    host: { ...host, processes: { ...host.processes, command } as typeof host.processes },
    locator: engineProcessLocatorForCanonicalProcess(testPopulation, "I"), hostingProcessInstanceId: "I",
    completion: { commandId, taskId: { processInstanceId: "I", elementId: "T", activation: 1 }, values },
  }, Infinity);
  await complete([{ name: "x", value: { kind: "string", value: "a" } }]);
  await complete([{ value: { value: "a", kind: "string" }, name: "x" }]);
  await complete([{ name: "x", value: { kind: "string", value: "b" } }]);
  await complete([{ name: "x", value: { kind: "string", value: "a" } }], "d");
  assert.match(names[0] ?? "", /^input-sha256:[0-9a-f]{64}$/u);
  assert.equal(names[1], names[0]);
  assert.equal(new Set(names).size, 3);
});
