/**
 * Versions that the engine has and the platform lost: two platforms with a store each stand over one engine, the second as one
 * restored from an older backup. No number of a lost version may name another file, and no deployment may replace the engine's
 * current version without saying so.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  DefinitionDeployStatus, PublicApiErrorCode, decodeDefinitionDeployResult, decodeLostDefinitionVersionsResponse, lostDefinitionVersionsPath,
} from "@bpmn-lean/platform-contracts";
import { DefinitionDeploymentService, DefinitionEngineRegistrationError, DefinitionEngineVersionsUntoldError, DefinitionHttpRoutes, DefinitionNotRestorableError } from "@bpmn-lean/platform-definitions";
import type { DefinitionNotice } from "@bpmn-lean/platform-definitions";

import { byMessage, decisionPlatform, files, profile, ruleProcess, sha256, table, text } from "./support/decision-file-platform.ts";

const { engineVersions } = await import(new URL("../dist/engine-numbers.js", import.meta.url).href) as typeof import("../src/engine-numbers.ts");

/** The process `P`, told apart from its other versions by a comment. */
const file = (name: string, process = "P"): Uint8Array => text(`${new TextDecoder().decode(ruleProcess(process))}<!-- ${name} -->`);
const other = [{ name: "rate.dmn", bytes: table("6") }, files[1]];

type Platform = ReturnType<typeof decisionPlatform>;

/** Deploys `bytes` and answers its number and the codes of what the sender is told with their details. */
async function send(platform: Platform, bytes: Uint8Array, asVersion: number | null = null, sent: Parameters<Platform["deploy"]>[1] = files) {
  const result = await platform.deployment.deploy({ bytes, decisionFiles: sent, sourceId: "s", semanticProfile: profile.id, expectedSha256: undefined, asVersion });
  if (result.status !== "deployed") throw new Error(JSON.stringify(result.diagnostics));
  return [result.definition.version, ...result.notices.map(({ code, detail }: DefinitionNotice) => `${code} ${detail}`)];
}

const numbers = async (platform: Platform): Promise<readonly number[]> => [...(await platform.definitions.storedNumbers("P")).all].sort();
const deployments = async ({ host }: Platform): Promise<readonly number[]> => await host.population.deploymentIds();

/** A platform that lost everything over an engine that has the versions `one`, `two` and `three` of `P`. */
async function restored(...names: readonly string[]): Promise<Platform> {
  const before = decisionPlatform();
  for (const name of names.length === 0 ? ["one", "two", "three"] : names) await send(before, file(name));
  return decisionPlatform(before.host);
}

test("the file of the highest lost version comes back under its number, and the engine is given nothing new", async () => {
  const platform = await restored();
  assert.deepEqual(await send(platform, file("three")), [3, "platform.versionRestored 3"]);
  assert.deepEqual([await numbers(platform), await deployments(platform)], [[3], [1, 2, 3]]);
  assert.deepEqual(await send(platform, file("four")), [4], "nothing the platform lost is replaced");
});

test("an older lost file is a new version unless its sender names the number, however often it is sent", async () => {
  const platform = await restored();
  await send(platform, file("three"));
  await send(platform, file("two"), 2);
  assert.deepEqual(await send(platform, file("one"), 1), [1, "platform.versionRestoredNotCurrent 3"]);
  // The answer was lost, and the request is sent again: the oldest rules must not become the current ones.
  assert.deepEqual(await send(platform, file("one"), 1), [1, "platform.versionRestoredNotCurrent 3"]);
  assert.deepEqual([await numbers(platform), await deployments(platform)], [[1, 2, 3], [1, 2, 3]]);
  assert.deepEqual(await send(platform, file("one")), [4], "without a number it is a return to the older file");
});

test("a version that the engine refused does not keep the highest lost one from coming back", async () => {
  const before = decisionPlatform();
  for (const name of ["one", "two", "three"]) await send(before, file(name));
  await send(before, byMessage);
  const platform = decisionPlatform(before.host);
  const named = text(new TextDecoder().decode(byMessage).replace(`<process id="ByMessage"`, `<process id="P"`));
  await assert.rejects(send(platform, named), DefinitionEngineRegistrationError);
  assert.deepEqual(await numbers(platform), [4], "the refused one keeps its number");
  assert.deepEqual(await send(platform, file("three")), [3, "platform.versionRestored 3"]);
  assert.deepEqual((await platform.deployment.listLatestDefinitions()).definitions.map(({ processId, version }) => [processId, version]), [["P", 3]]);
  // The refused registration took the engine's fifth number.
  assert.deepEqual([await send(platform, file("three")), await deployments(platform)], [[5], [1, 2, 3, 4, 6]]);
});

test("a lost version that the engine had refused gets the old refusal once more under its number, and sent again the next number", async () => {
  const before = decisionPlatform();
  await send(before, file("one"));
  await send(before, byMessage);
  const named = text(new TextDecoder().decode(byMessage).replace(`<process id="ByMessage"`, `<process id="P"`));
  await assert.rejects(send(before, named), DefinitionEngineRegistrationError);
  // The other process gives the name back, so nothing speaks against the file any more.
  await send(before, ruleProcess("ByMessage"));
  const platform = decisionPlatform(before.host);
  await send(platform, file("one"));
  await assert.rejects(send(platform, named), DefinitionEngineRegistrationError);
  assert.deepEqual([await send(platform, named), await numbers(platform)], [[3], [1, 2, 3]]);
});

test("a return to an older file while a newer version is lost becomes the current one, and says what it replaced", async () => {
  const platform = await restored();
  await send(platform, file("two"), 2);
  assert.deepEqual(await send(platform, file("two")), [4, "platform.lostVersionReplaced 3"]);
  assert.deepEqual([await numbers(platform), await deployments(platform)], [[2, 4], [1, 2, 3, 4]]);
});

test("the same file under two lost numbers comes back under the higher one by itself, and under the lower one by its number", async () => {
  const platform = await restored("one", "two", "three", "two");
  assert.deepEqual(await send(platform, file("two")), [4, "platform.versionRestored 4"]);
  assert.deepEqual(await send(platform, file("two"), 2), [2, "platform.versionRestoredNotCurrent 4"]);
});

test("a number is given back for the very files the engine has under it alone, and a refusal stores nothing", async () => {
  const platform = await restored();
  const refused = (error: unknown): boolean => error instanceof DefinitionNotRestorableError && error.definition.processId === "P";
  await assert.rejects(send(platform, file("one"), 2), refused);
  await assert.rejects(send(platform, file("two"), 2, other), refused, "other DMN files are another version");
  await assert.rejects(send(platform, file("two"), 7), refused);
  assert.deepEqual([await numbers(platform), platform.content.size, await deployments(platform)], [[], 0, [1, 2, 3]]);
  // The number of the highest version is no other file's either, though nobody named it.
  assert.deepEqual(await send(platform, file("three"), null, other), [4, "platform.lostVersionReplaced 3"]);
  await assert.rejects(send(platform, file("four"), 4), refused, "nor is one that the platform holds");
});

/** The engine of `platform` at the time that `at` names, for a server that keeps running while Temporal is put back to an older state. */
function overEngine(at: { platform: Platform }): Platform["host"] {
  const population = new Proxy(at.platform.host.population, { get: (_, key) => {
    const current = at.platform.host.population;
    const held: unknown = Reflect.get(current, key);
    return typeof held === "function" ? held.bind(current) as unknown : held;
  } });
  return { ...at.platform.host, population };
}

test("a number that a Temporal put back to an older state gave out again names its new version, also for a server that knew the former one", async () => {
  const [before, after] = [decisionPlatform(), decisionPlatform()];
  for (const name of ["one", "two", "three"]) await send(before, file(name));
  // Put back to the state with `one` alone, and then deployed to by somebody else; the last number even went to the very file it had.
  for (const name of ["one", "other", "three"]) await send(after, file(name));
  const at = { platform: before };
  const running = decisionPlatform(overEngine(at));
  assert.deepEqual((await running.deployment.listLostVersions()).versions.map(({ sourceSha256 }) => sourceSha256), ["one", "two", "three"].map((name) => sha256(file(name))));
  at.platform = after;
  assert.deepEqual((await running.deployment.listLostVersions()).versions.map(({ sourceSha256 }) => sourceSha256), ["one", "other", "three"].map((name) => sha256(file(name))));
  await assert.rejects(send(running, file("two"), 2), DefinitionNotRestorableError);
  assert.deepEqual(await send(running, file("other"), 2), [2, "platform.versionRestoredNotCurrent 3"]);
  assert.deepEqual(await send(running, file("two")), [4, "platform.lostVersionReplaced 3"]);
});

/** Two servers over one store; with `together` both read the store before either writes, else the second begins once the first ended. */
async function atOnce(platform: Platform, sent: readonly [Uint8Array, Uint8Array], together: boolean) {
  const servers = [platform, { ...platform, deployment: new DefinitionDeploymentService(platform.engine, platform.artifacts, platform.definitions) }] as const;
  if (!together) return [await send(servers[0], sent[0]), await send(servers[1], sent[1])];
  const read = platform.definitions.storedNumbers.bind(platform.definitions);
  const both = Promise.withResolvers<void>();
  let asked = 0;
  platform.definitions.storedNumbers = async (processId) => {
    const stored = await read(processId);
    if ((asked += 1) === 2) both.resolve();
    await both.promise;
    return stored;
  };
  const answers = await Promise.all(servers.map(async (server, index) => await send(server, sent[index]!)));
  platform.definitions.storedNumbers = read;
  return answers;
}

/** The names of the files by their numbers in the engine, the last being the current one, once each stored version is found to be the engine's. */
async function agreed(platform: Platform, names: readonly string[]): Promise<Readonly<Record<number, string | undefined>>> {
  const { versions } = await platform.engine.registeredVersions(Date.now() + 1_000);
  assert.equal(new Set(versions.map(({ version }) => version)).size, versions.length, "no number names two files");
  assert.equal(versions.at(-1)?.version, Math.max(...versions.map(({ version }) => version)), "the current version is the one of the highest number");
  for (const { version, source } of await platform.definitions.listVersions("P")) {
    assert.equal(source.sha256, versions.find((registered) => registered.version === version)?.sourceSha256, `version ${String(version)} is the engine's`);
  }
  return Object.fromEntries(versions.map(({ version, sourceSha256 }) => [version, names.find((name) => sha256(file(name)) === sourceSha256)]));
}

test("two servers over one store give no number to two files and leave the current version that one after the other leaves", async () => {
  const names = ["one", "two", "three", "four", "five"];
  const lost = { 1: "one", 2: "two", 3: "three" };
  const cases = [
    { sent: ["three", "three"], together: [[3, "platform.versionRestored 3"], [3, "platform.versionRestored 3"]], left: lost },
    { sent: ["three", "four"], together: [[3, "platform.versionRestored 3"], [4, "platform.lostVersionReplaced 3"]], left: { ...lost, 4: "four" } },
    { sent: ["four", "three"], together: [[4, "platform.lostVersionReplaced 3"], [3, "platform.versionRestored 3"]], left: { ...lost, 4: "four" } },
  ] as const;
  for (const { sent: [first, second], together, left } of cases) {
    const platform = await restored();
    assert.deepEqual(await atOnce(platform, [file(first), file(second)], true), together, `${first} and ${second}`);
    assert.deepEqual(await agreed(platform, names), left, `${first} and ${second}`);
  }
  const two = await restored();
  const given = await atOnce(two, [file("four"), file("five")], true);
  assert.deepEqual(given.map(([version]) => version).sort(), [4, 5]);
  assert.deepEqual(Object.values(await agreed(two, names)).sort(), [...names].sort());
  // One after the other: a repeated file is a new version, as it is where nothing was lost.
  const later = await restored();
  assert.deepEqual(await atOnce(later, [file("three"), file("three")], false), [[3, "platform.versionRestored 3"], [4]]);
  assert.deepEqual(await agreed(later, names), { ...lost, 4: "three" });
});

test("a version that another server deploys while the engine is asked is no lost one", async () => {
  for (const sent of ["one", "two"]) {
    const platform = decisionPlatform();
    const first = Object.assign(Object.create(platform.engine) as typeof platform.engine, {
      compileDefinition: platform.engine.compileDefinition.bind(platform.engine), registerDefinitionVersion: platform.engine.registerDefinitionVersion.bind(platform.engine),
      registeredVersions: async (sendBeforeEpochMs: number) => {
        await send(platform, file("one"));
        return await platform.engine.registeredVersions(sendBeforeEpochMs);
      },
    });
    assert.deepEqual(await send({ ...platform, deployment: new DefinitionDeploymentService(first, platform.artifacts, platform.definitions) }, file(sent)), [2], sent);
    assert.deepEqual(await agreed(platform, ["one", "two"]), { 1: "one", 2: sent });
  }
});

test("without the engine's answer nothing is stored, and the wait for it ends", async () => {
  const platform = decisionPlatform();
  const engine = Object.assign(Object.create(platform.engine) as typeof platform.engine, {
    compileDefinition: platform.engine.compileDefinition.bind(platform.engine), registeredVersions: async () => { throw new Error("no Worker answers"); },
  });
  const silent = { ...platform, deployment: new DefinitionDeploymentService(engine, platform.artifacts, platform.definitions) };
  await assert.rejects(send(silent, file("one")), DefinitionEngineVersionsUntoldError);
  assert.deepEqual([await numbers(platform), platform.content.size], [[], 0]);
  await assert.rejects(engineVersions({ registeredVersions: () => new Promise(() => undefined) }, Date.now() + 20), DefinitionEngineVersionsUntoldError);
});

function server(platform: Platform) {
  const reported: unknown[] = [];
  const routes = new DefinitionHttpRoutes(platform.deployment, platform.starts, { operator: () => ({ actorId: "olga" }), maxSourceBytes: 1_048_576, reportInternalFailure: ({ error }) => { reported.push(error); } });
  const ask = async (path: string, init?: RequestInit) => await routes.handle(new Request(`http://test${path}`, init)) ?? assert.fail(`no route for ${path}`);
  const post = async (bytes: Uint8Array, query: Readonly<Record<string, string>> = {}) => {
    const form = new FormData();
    form.append("bpmn", new Blob([Uint8Array.from(bytes)], { type: "application/xml" }), "p.bpmn");
    for (const { name, bytes: content } of files) form.append("dmn", new Blob([Uint8Array.from(content)]), name);
    return await ask(`/api/v1/definitions?${new URLSearchParams({ sourceId: "s", semanticProfile: profile.id, ...query }).toString()}`, { method: "POST", body: form });
  };
  const error = async (response: Response) => [response.status, ((await response.json()) as { error: { code: string; message: string } }).error] as const;
  return { ask, post, error, reported };
}

test("the lost versions are listed with what tells their files, and leave the list once they are back", async () => {
  const platform = await restored();
  const { ask, post } = server(platform);
  const list = async () => decodeLostDefinitionVersionsResponse(await (await ask(lostDefinitionVersionsPath())).json());
  const lost = (version: number, name: string) => ({ processId: "P", version, deployment: version, sourceSha256: sha256(file(name)), semanticProfile: profile.id,
    sourceOverlayId: null, decisionFiles: files.map(({ bytes }) => sha256(bytes)).sort(), current: version === 3 });
  assert.deepEqual(await list(), { versions: [lost(1, "one"), lost(2, "two"), lost(3, "three")], unreadableDeployments: [] });
  const back = await post(file("two"), { asVersion: "2" });
  assert.equal(back.status, 201);
  const result = decodeDefinitionDeployResult(await back.json());
  assert.deepEqual(result.status === DefinitionDeployStatus.Deployed && result.notices, [{ code: "platform.versionRestoredNotCurrent", element: "P", detail: "3" }]);
  assert.deepEqual((await list()).versions.map(({ version }) => version), [1, 3]);
});

test("a deployment that registered without a label is told by its number", async () => {
  const platform = decisionPlatform();
  await send(platform, file("one"));
  const { program } = (await platform.host.population.registered(1))!;
  await platform.host.population.registerDeployment({ deploymentRequestId: "an earlier release's", label: null, digest: "d", program });
  assert.deepEqual(await send(platform, file("two")), [2, "platform.deploymentUnreadable 2"]);
  assert.deepEqual((await platform.deployment.listLostVersions()).unreadable, [2]);
});

test("no new version gets a number under which the engine registered its file already, though nobody can read that deployment", async () => {
  const platform = await restored();
  assert.deepEqual(await send(platform, file("one"), 1), [1, "platform.versionRestoredNotCurrent 3"]);
  const { labelled } = platform.host.population;
  platform.host.population.labelled = async (deploymentId) => deploymentId === 2 || deploymentId === 3 ? null : await labelled(deploymentId);
  // The engine answers this file under 2 with what it registered then and would go on by its version 3.
  assert.deepEqual(await send(platform, file("two")), [3, "platform.deploymentUnreadable 2 and 3"]);
  assert.deepEqual([await numbers(platform), await deployments(platform)], [[1, 3], [1, 2, 3, 4]]);
  assert.equal((await platform.engine.registeredVersions(Infinity)).versions.at(-1)?.sourceSha256, sha256(file("two")), "it is the one the engine starts by");
});

test("a number that another server takes while the engine is asked for its record is passed over", async () => {
  const platform = await restored("one");
  platform.host.population.labelled = async () => null;
  const { recordedVersion } = platform.engine;
  let taken = false;
  platform.engine.recordedVersion = async (version, sendBeforeEpochMs) => {
    const recorded = await recordedVersion.call(platform.engine, version, sendBeforeEpochMs);
    if (!taken) {
      taken = true;
      await send(platform, file("four"));
    }
    return recorded;
  };
  assert.deepEqual(await send(platform, file("five")), [2, "platform.deploymentUnreadable 1"]);
  assert.deepEqual(await numbers(platform), [1, 2]);
});

test("each refusal of a number has its own code and says that nothing was stored", async () => {
  const platform = await restored();
  const { post, error } = server(platform);
  const [status, { code, message }] = await error(await post(file("one"), { asVersion: "2" }));
  assert.deepEqual([status, code], [409, PublicApiErrorCode.VersionNotRestorable]);
  assert.match(message, /no version 2 of P that was deployed with exactly this BPMN file[\s\S]*Nothing was stored/u);
  for (const asVersion of ["0", "-1", "two", ""]) assert.equal((await post(file("one"), { asVersion })).status, 400, asVersion);
  platform.engine.registeredVersions = async () => { throw new Error("no Worker answers"); };
  const [unanswered, untold] = await error(await post(file("one")));
  assert.deepEqual([unanswered, untold.code], [503, PublicApiErrorCode.EngineVersionsUnavailable]);
  assert.match(untold.message, /Nothing was stored/u);
  assert.deepEqual(await numbers(platform), []);
});

test("a Message name that a lost process still has is a refusal with its reason", async () => {
  const before = decisionPlatform();
  await send(before, byMessage);
  const { post, error } = server(decisionPlatform(before.host));
  const renamed = text(new TextDecoder().decode(byMessage).replace(`<process id="ByMessage"`, `<process id="Renamed"`));
  const [status, { code, message }] = await error(await post(renamed));
  assert.deepEqual([status, code], [409, PublicApiErrorCode.Conflict]);
  assert.match(message, /another process already starts by a message of the same name[\s\S]*lost versions/u);
});
