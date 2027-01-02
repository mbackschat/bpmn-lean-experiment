/** The days of history of a version: what its deployment answers and hands to the store, what its page is told, and how a recovery Worker reads an old one. */
import assert from "node:assert/strict";
import { test, type TestContext } from "node:test";

import { decodeDefinitionDeployResult, decodeDefinitionNoticesResponse, DefinitionDeployStatus, definitionNoticesPath, UndecodableValueError } from "@bpmn-lean/platform-contracts";
import type { VersionHistoryDays } from "@bpmn-lean/platform-contracts";
import { unexpectedInternalFailure } from "@bpmn-lean/platform-contracts/testing";
import { DefinitionArtifactIntegrityError, DefinitionDeploymentService, DefinitionHttpRoutes, DefinitionsRecoveryFamily, encodeDefinitionsRecoveryCandidateKey, MissingHistoryDays, PostgresqlDefinitionRepository, PostgresqlHistoryDaysRecoveryStep } from "@bpmn-lean/platform-definitions";
import type { DefinitionRepository } from "@bpmn-lean/platform-definitions";

import { decisionPlatform, profile, sha256, standardReading, text } from "./support/decision-file-platform.ts";
import { days, model } from "./support/versions-from-before.ts";

function server() {
  const own = decisionPlatform();
  const routes = new DefinitionHttpRoutes(own.deployment, own.starts, { operator: () => ({ actorId: "olga" }), maxSourceBytes: 1_048_576, reportInternalFailure: unexpectedInternalFailure });
  const ask = async (path: string, init?: RequestInit) => await routes.handle(new Request(`http://test${path}`, init)) ?? assert.fail(`no route for ${path}`);
  const deploy = async (attribute: string, semanticProfile = profile.id) => {
    const answer = await ask(`/api/v1/definitions?${new URLSearchParams({ sourceId: "s", semanticProfile }).toString()}`,
      { method: "POST", body: Uint8Array.from(model(attribute)), headers: { "content-type": "application/xml" } });
    const result = decodeDefinitionDeployResult(await answer.json());
    assert.ok(result.status === DefinitionDeployStatus.Deployed, JSON.stringify(result));
    return result;
  };
  const told = async (version = 1) => decodeDefinitionNoticesResponse(await (await ask(definitionNoticesPath("Kept", version))).json());
  return { ...own, deploy, told };
}

/** What each deployment hands to the store, which in shared mode keeps it with the version. */
function handedOver(context: TestContext, { definitions }: Readonly<{ definitions: DefinitionRepository }>): readonly unknown[] {
  const handed: unknown[] = [];
  const allocate = definitions.allocateNext.bind(definitions);
  context.mock.method(definitions, "allocateNext", async (...given: Parameters<DefinitionRepository["allocateNext"]>) => {
    handed.push(given[6]);
    return await allocate(...given);
  });
  return handed;
}

test("a deployment answers the days that its file names, or that it names none, and hands them to the store", async (context) => {
  const platform = server();
  const handed = handedOver(context, platform);
  const expected = [{ kind: "days", days: 180 }, { kind: "days", days: 0 }, { kind: "none" }] as const;
  for (const [index, attribute] of [days("P180D"), days("0"), ""].entries()) {
    assert.deepEqual((await platform.deploy(attribute)).historyDays, expected[index]);
    assert.deepEqual((await platform.told(index + 1)).historyDays, expected[index], "local mode keeps none and reads the file when it is asked");
  }
  assert.deepEqual(handed, expected);
});

test("a deployment whose days cannot be understood succeeds under the standard's reading and says so at once, in a notice and apart from a model without days", async (context) => {
  const platform = server();
  const handed = handedOver(context, platform);
  const texts = [["P1Y", "P1Y", '"P1Y"'], ["", "", '""'], ["&#0;", "\0", String.raw`"\u0000"`]] as const;
  for (const [index, [written, stated, detail]] of texts.entries()) {
    const expected = { kind: "notUnderstood", text: stated };
    const { historyDays, notices } = await platform.deploy(days(written), standardReading);
    assert.deepEqual([historyDays, handed[index], (await platform.told(index + 1)).historyDays], [expected, expected, expected]);
    assert.deepEqual(notices, [{ code: "reader.historyDaysNotUnderstood", element: "Kept", detail }]);
  }
});

test("what the store has of a version goes before what its file says now, since the instances go by the store", async (context) => {
  const platform = server();
  await platform.deploy(days("P5D"));
  let stored: VersionHistoryDays = { kind: "notRead" };
  context.mock.method(platform.definitions, "historyDays", async () => stored);
  assert.deepEqual((await platform.told()).historyDays, { kind: "notRead" }, "no Worker has read it yet");
  stored = { kind: "notUnderstood", text: "P1Y" };
  assert.deepEqual((await platform.told()).historyDays, stored);
});

test("a version whose file the engine cannot read says that nobody has read its days, unless the store has them", async (context) => {
  const platform = server();
  await platform.deploy(days("P5D"));
  context.mock.method(platform.engine, "readDefinitionNotices", async () => null);
  assert.deepEqual(await platform.told(), { processId: "Kept", version: 1, notices: null, historyDays: { kind: "notRead" } }, "and never that it names none");
  context.mock.method(platform.definitions, "historyDays", async () => ({ kind: "days", days: 5 }) as never);
  assert.deepEqual((await platform.told()).historyDays, { kind: "days", days: 5 });
});

test("a version whose stored file is missing still tells the days that the store has, and the operator learns of the damage", async (context) => {
  const platform = server();
  await platform.deploy(days("P5D"));
  const reported: unknown[] = [];
  const service = new DefinitionDeploymentService(platform.engine, platform.artifacts, platform.definitions, null, undefined, null, (error) => reported.push(error));
  context.mock.method(platform.artifacts, "get", async () => null);
  const told = async () => await service.getNotices({ processId: "Kept", version: 1 });
  assert.deepEqual(await told(), { notices: null, historyDays: { kind: "notRead" } });
  context.mock.method(platform.definitions, "historyDays", async () => ({ kind: "days", days: 5 }) as never);
  assert.deepEqual(await told(), { notices: null, historyDays: { kind: "days", days: 5 } });
  assert.deepEqual(reported.map((error) => error instanceof DefinitionArtifactIntegrityError), [true, true]);
  const unreachable = new Error("the store does not answer");
  context.mock.method(platform.artifacts, "get", async () => { throw unreachable; });
  await assert.rejects(told(), unreachable, "what may pass is not told as damage");
});

test("damage in the stored days is told to the operator, passes for no value and keeps back no notice", async (context) => {
  const platform = server();
  await platform.deploy("");
  const reported: unknown[] = [];
  const service = new DefinitionDeploymentService(platform.engine, platform.artifacts, platform.definitions, null, undefined, null, (error) => reported.push(error));
  const damage = new UndecodableValueError("damaged");
  context.mock.method(platform.definitions, "historyDays", async () => { throw damage; });
  assert.deepEqual([(await service.getNotices({ processId: "Kept", version: 1 }))?.historyDays, reported], [{ kind: "notRead" }, [damage]]);
});

test("a version that a shared store has no row for is one that nobody has read, whatever its file says", async () => {
  const empty = new PostgresqlDefinitionRepository({ query: async () => ({ rowCount: 0, rows: [] }) } as never);
  assert.deepEqual(await empty.historyDays({ processId: "Kept", version: 1 }), { kind: "notRead" });
});

test("a recovery Worker adds the rows of versions without one when it begins and once a day, and a failure keeps nothing else waiting", async () => {
  const asked: string[] = [];
  const reported: unknown[] = [];
  let [now, failure]: [number, Error | null] = [5, null];
  const missing = new MissingHistoryDays({
    runtime: { query: async ({ text: sql }: Readonly<{ text: string }>) => { asked.push(sql); if (failure !== null) throw failure; return { rowCount: 0, rows: [] }; } } as never,
    now: () => now, reportFailure: (error) => reported.push(error),
  });
  const timesAt = async (at: number): Promise<number> => { now = at; await missing.addWhenDue(); return asked.length; };
  const [hour, day] = [3_600_000, 86_400_000];
  assert.deepEqual([await timesAt(5), await timesAt(6), await timesAt(5 + day - 1), await timesAt(5 + day), await timesAt(6 + day)], [1, 1, 1, 2, 2]);
  failure = new Error("the database ends");
  assert.deepEqual([await timesAt(5 + 2 * day), await timesAt(6 + 2 * day), reported], [3, 3, [failure]], "it is told, and the rounds go on");
  failure = null;
  assert.deepEqual([await timesAt(5 + 2 * day + hour), await timesAt(4 + 3 * day + hour), reported.length], [4, 4, 1], "an hour later it is tried again");
  assert.match(asked[0]!, /^INSERT INTO bpmn_platform\.definition_history_days .* ON CONFLICT DO NOTHING$/su, "two Workers can do it at once");
});

/** A recovery Worker's look at one version whose source is `bytes`, and the statements that it then writes. */
async function recover({ bytes, kept = bytes, capabilities = '{"messageStarts":[],"timerStarts":[]}' }: Readonly<{ bytes: Uint8Array; kept?: Uint8Array | null; capabilities?: string }>) {
  const { engine } = server();
  const definition = {
    process_id: Buffer.from("Kept"), version: "1", source_kind: "bpmnSource", source_id: Buffer.from("s"), source_sha256: sha256(bytes), source_byte_length: String(bytes.byteLength),
    source_declared_encoding: null, source_decoded_as: "UTF-8", source_overlay_id: null, source_overlay_sha256: null, semantic_profile: Buffer.from(profile.id),
    start_capabilities_json: capabilities, human_task_catalog_json: null,
  };
  const runtime = { query: async ({ text: sql }: Readonly<{ text: string }>) => ({ rowCount: 1, rows: sql.includes("definition_decision_files") ? [] : [definition] }) };
  const step = new PostgresqlHistoryDaysRecoveryStep({ runtime: runtime as never, artifacts: { get: async () => kept } as never, compiler: engine });
  const result = await step.prepare(encodeDefinitionsRecoveryCandidateKey({ family: DefinitionsRecoveryFamily.HistoryDays, reference: { processId: "Kept", version: 1 } }));
  assert.ok(result.kind === "complete", result.kind);
  const written: Readonly<{ text: string; values: readonly unknown[] }>[] = [];
  await result.apply({ query: async (query: (typeof written)[number]) => { written.push(query); return { rowCount: 1, rows: [] }; } } as never);
  assert.ok(written.length === 1 && written[0]!.text.endsWith("AND kind = 'notRead'"), "what is stored already stays");
  return { text: written[0]!.text, values: written[0]!.values.slice(2), cause: result.cause };
}

test("a recovery Worker keeps what the file of an old version says, also that it cannot be understood", async () => {
  for (const [attribute, values] of [[days("P30D"), ["days", 30, null]], ["", ["none", null, null]], [days("P1Y"), ["notUnderstood", null, Buffer.from("P1Y")]]] as const) {
    const { text: sql, values: kept, cause } = await recover({ bytes: model(attribute) });
    assert.match(sql, /SET kind = \$3/u);
    assert.deepEqual([kept.map((value) => value instanceof Uint8Array ? Buffer.from(value) : value), cause], [values, null]);
  }
});

test("a file that the engine cannot read, and a lost or damaged one, rests for a day and is never kept as one without days", async () => {
  const sound = model(days("P30D"));
  const unreadable = await recover({ bytes: text("<definitions/>") });
  const [lost, changed, damaged] = [await recover({ bytes: sound, kept: null }), await recover({ bytes: sound, kept: text("x") }), await recover({ bytes: sound, capabilities: "{}" })];
  for (const { text: sql, values } of [unreadable, lost, changed, damaged]) {
    assert.match(sql, /SET read_again_at_epoch_ms = .* \+ \$3/u);
    assert.deepEqual(values, [86_400_000]);
  }
  assert.equal(unreadable.cause, null, "the version's page tells it, and no operator can do anything");
  for (const { cause } of [lost, changed, damaged]) assert.ok(cause !== null && "error" in cause, "damage in the store is told to the operator");
});
