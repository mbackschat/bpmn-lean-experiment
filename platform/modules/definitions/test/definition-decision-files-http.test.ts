/** DMN files over HTTP: sent with the BPMN file, listed with the other holders of their decisions, and read back as deployed. */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  DefinitionDeployStatus,
  decodeDefinitionDecisionFilesResponse,
  decodeDefinitionDeployResult,
  definitionDecisionFilePath,
  definitionDecisionFilesPath,
} from "@bpmn-lean/platform-contracts";
import type { InternalFailureReporter } from "@bpmn-lean/platform-contracts";
import { unexpectedInternalFailure } from "@bpmn-lean/platform-contracts/testing";
import { DefinitionHttpRoutes } from "@bpmn-lean/platform-definitions";

import { decisionPlatform, files, profile, ruleProcess, sha256, table, text } from "./support/decision-file-platform.ts";

type Sent = Readonly<{ name: string; bytes: Uint8Array; type?: string }>;

function server(maxSourceBytes = 1_048_576, own = decisionPlatform(), reportInternalFailure: InternalFailureReporter = unexpectedInternalFailure) {
  const routes = new DefinitionHttpRoutes(own.deployment, own.starts, { operator: () => ({ actorId: "olga" }), maxSourceBytes, reportInternalFailure });
  const ask = async (path: string, init?: RequestInit) =>
    await routes.handle(new Request(`http://test${path}`, init)) ?? assert.fail(`no route for ${path}`);
  const post = async (body: FormData) =>
    await ask(`/api/v1/definitions?${new URLSearchParams({ sourceId: "s", semanticProfile: profile.id }).toString()}`, { method: "POST", body });
  const deploy = async (process: string, sent: readonly Sent[]) => await post(upload(ruleProcess(process), sent));
  return { ...own, ask, post, deploy };
}

function upload(bpmn: Uint8Array, sent: readonly Sent[]): FormData {
  const form = new FormData();
  form.append("bpmn", new Blob([Uint8Array.from(bpmn)], { type: "application/xml" }), "p.bpmn");
  for (const { name, bytes, type } of sent) form.append("dmn", new Blob([Uint8Array.from(bytes)], type === undefined ? {} : { type }), name);
  return form;
}

test("DMN files sent with the BPMN file are deployed under their names, whatever media type a browser gives them", async () => {
  const { deploy, ask } = server();
  const sent: Sent[] = [{ ...files[0], name: "Rabatt '\u00fc\u{1f680}'.dmn" }, { ...files[1], type: "text/plain" }];
  const response = await deploy("P", sent);
  assert.equal(response.status, 201, await response.clone().text());
  assert.equal(decodeDefinitionDeployResult(await response.json()).status, DefinitionDeployStatus.Deployed);
  const listed = await ask(definitionDecisionFilesPath("P", 1));
  assert.deepEqual(decodeDefinitionDecisionFilesResponse(await listed.json()), { processId: "P", version: 1, files: [
    { name: sent[0]!.name, sha256: sha256(files[0].bytes), byteLength: files[0].bytes.byteLength, decisions: [{ id: "rate", elsewhere: [] }] },
    { name: "a-second.dmn", sha256: sha256(files[1].bytes), byteLength: files[1].bytes.byteLength, decisions: [{ id: "discount", elsewhere: [] }] },
  ] });
  const read = await ask(definitionDecisionFilePath("P", 1, sent[0]!.name));
  assert.deepEqual(new Uint8Array(await read.arrayBuffer()), files[0].bytes);
  assert.equal(read.headers.get("etag"), `"sha256-${sha256(files[0].bytes)}"`);
  assert.equal(read.headers.get("content-disposition"), "attachment; filename*=UTF-8''Rabatt%20%27%C3%BC%F0%9F%9A%80%27.dmn");
});

test("a version names the other processes whose newest version holds its decision in another file", async () => {
  const { deploy, ask } = server();
  const other = [{ name: "rate.dmn", bytes: table("6") }];
  for (const [process, sent] of [["P", files], ["Same", files], ["Changed", other], ["Back", other], ["Back", files], ["Zuletzt", files], ["Zuletzt", other]] as const) {
    assert.equal((await deploy(process, sent)).status, 201);
  }
  const elsewhere = async (process: string, version: number) =>
    decodeDefinitionDecisionFilesResponse(await (await ask(definitionDecisionFilesPath(process, version))).json())
      .files.flatMap(({ decisions }) => decisions).map(({ id, elsewhere: holders }) => [id, holders]);
  assert.deepEqual(await elsewhere("P", 1), [
    ["discount", []], ["rate", [{ processId: "Changed", version: 1 }, { processId: "Zuletzt", version: 2 }]],
  ]);
  assert.deepEqual(await elsewhere("Changed", 1), [
    ["rate", [{ processId: "Back", version: 2 }, { processId: "P", version: 1 }, { processId: "Same", version: 1 }]],
  ]);
});

test("a version without files lists none, and an unknown version or name is not found", async () => {
  const { ask, definitions } = server();
  const noFiles = ruleProcess("Plain");
  await definitions.allocateNext({ processId: "Plain", semanticProfile: profile.id, sourceOverlay: null, startCapabilities: { messageStarts: [], timerStarts: [] },
    source: { kind: "bpmnSource", id: "s", sha256: sha256(noFiles), byteLength: noFiles.byteLength, declaredEncoding: null, decodedAs: "UTF-8" } }, null, []);
  assert.deepEqual(await (await ask(definitionDecisionFilesPath("Plain", 1))).json(), { processId: "Plain", version: 1, files: [] });
  for (const path of [definitionDecisionFilesPath("Plain", 2), definitionDecisionFilePath("Plain", 1, "rate.dmn")]) assert.equal((await ask(path)).status, 404);
  assert.equal((await ask(definitionDecisionFilesPath("Plain", 1), { method: "PUT" })).status, 405);
  assert.equal((await ask(`${definitionDecisionFilesPath("Plain", 1)}/%ff`)).status, 400);
});

test("a version number that the engine gave out with other DMN files after it was asked is told as used up, and the next deployment goes on", async () => {
  const before = decisionPlatform();
  await before.deploy(ruleProcess("P"), [{ name: "rate.dmn", bytes: table("5") }]);
  before.host.population.labelled = async () => null;
  const recorded = before.host.population.deployment.bind(before.host.population);
  let isAsked = false;
  // The engine is asked for a record of the number first, and registers the version of another platform right after.
  before.host.population.deployment = async (requestId) => {
    if (isAsked) return await recorded(requestId);
    isAsked = true;
    return null;
  };
  const reported: unknown[] = [];
  const { deploy } = server(undefined, decisionPlatform(before.host), ({ error }) => { reported.push(error); });
  const changed = [{ name: "rate.dmn", bytes: table("6") }];
  const refused = await deploy("P", changed);
  assert.equal(refused.status, 409);
  const { error } = await refused.json() as { error: { code: string; message: string } };
  assert.equal(error.code, "conflict");
  assert.match(error.message, /already has version 1 of P with other DMN files[\s\S]*restored[\s\S]*Number 1 is used up[\s\S]*never show the instances[\s\S]*Deploying again makes the next version/u);
  assert.equal(reported.length, 1, "the log tells it too");
  const next = decodeDefinitionDeployResult(await (await deploy("P", changed)).json());
  assert.equal(next.status === DefinitionDeployStatus.Deployed && next.definition.version, 2);
});

test("what the engine refuses about a file is a finding of the deployment, and nothing is stored", async () => {
  const { deploy, content, definitions } = server();
  for (const sent of [[], [{ name: "rate.txt", bytes: table("5") }], [files[0], files[0]], [{ name: "rate.dmn", bytes: text("<x/>") }]]) {
    const response = await deploy("P", sent);
    assert.equal(response.status, 422);
    assert.equal(decodeDefinitionDeployResult(await response.json()).status, DefinitionDeployStatus.Rejected);
  }
  assert.deepEqual([content.size, await definitions.listVersions("P")], [0, []]);
});

for (const [name, change, status] of [
  ["a DMN part that is no file", (form: FormData) => { form.append("dmn", "text"); }, 400],
  ["an empty DMN file", (form: FormData) => { form.append("dmn", new Blob([]), "e.dmn"); }, 400],
  ["a DMN file of another media type", (form: FormData) => { form.append("dmn", new Blob(["{}"], { type: "application/json" }), "j.dmn"); }, 415],
  ["a name that is not UTF-8", (form: FormData) => { form.append("dmn", new Blob(["x"]), "\ufffd.dmn"); }, 400],
  ["more than 16 files", (form: FormData) => { for (let i = 0; i < 17; i += 1) form.append("dmn", new Blob(["x"]), `${i}.dmn`); }, 400],
  ["files that are too large together", (form: FormData) => { form.append("dmn", new Blob([new Uint8Array(2_000)]), "a.dmn"); }, 413],
] as const) {
  test(`${name} is refused before the engine is asked`, async () => {
    const { post, content, definitions } = server(2_000);
    const form = upload(ruleProcess("P"), []);
    change(form);
    assert.equal((await post(form)).status, status);
    assert.deepEqual([content.size, await definitions.listVersions("P")], [0, []]);
  });
}

test("16 files with the longest names the engine takes pass the framing bound", async () => {
  const { deploy, definitions } = server();
  const sent = Array.from({ length: 16 }, (_, index) => ({
    name: `${String(index).padStart(2, "0")}${"\u6f22".repeat(249)}.dmn`, bytes: table("5", index === 0 ? "rate" : `other${index}`),
  }));
  const response = await deploy("P", sent);
  assert.equal(response.status, 201, await response.clone().text());
  assert.equal((await definitions.decisionFiles({ processId: "P", version: 1 })).length, 16);
});
