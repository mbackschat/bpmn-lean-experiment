/** The instances the engine holds, as a caller finds them that has no record of its own, and what it learns of each one's start. */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  EngineDefinitionStartStatus, EngineFailingReason, EngineInstanceStart, cancelEngineProcess, engineDirectStartProtocol, engineEndedInstances, engineInstanceIdAt, engineInstanceStart, engineInstancesSince, engineProcessLocatorForCanonicalProcess,
  startBpmnDefinitionVersion, type EngineHost,
} from "@bpmn-lean/engine-api";
import { ChainState, type ListedChain, type ProcessHost } from "@bpmn-lean/temporal-host/host";

import { deployed, limits, scenarioBytes, sha256, standardProfile, testHost, testPopulation } from "./support.ts";

const workflowIdOf = (id: string, population = testPopulation) => decodeURIComponent(engineProcessLocatorForCanonicalProcess(population, id).slice("bpmn-process:".length));
const started = (processInstanceId: string, population = testPopulation) => ({ populationStart: { population, deploymentId: 7, processInstanceId } });

async function begun() {
  const host = testHost();
  const bytes = await scenarioBytes("user-task-preserved-notation/process.bpmn");
  const start = await startBpmnDefinitionVersion(await deployed({
    host, bytes, sourceId: "approval", expectedSha256: await sha256(bytes), profile: standardProfile,
    expectedProcessId: "Process_SequentialUserTask", version: 1, processInstanceId: "direct", initialVariables: [], limits,
  }));
  assert.equal(start.status, EngineDefinitionStartStatus.Started);
  if (start.status !== EngineDefinitionStartStatus.Started) throw new Error("not started");
  /** The host whose processes answer as `differing` says. */
  const at = (differing: Partial<ProcessHost>): EngineHost =>
    ({ ...host, processes: Object.assign(Object.create(host.processes) as ProcessHost, Object.fromEntries(Object.entries(host.processes)), {
      describe: (id: string) => host.processes.describe(id), hostView: (id: string) => host.processes.hostView(id), ...differing,
    }) });
  return { host, at, definition: start.definition };
}

test("the engine lists a caller's start with its definition, one it made itself with its deployment, and counts what is no instance of it", async () => {
  const { host, at, definition } = await begun();
  const { memo } = (await host.processes.describe(workflowIdOf("direct")))!;
  const chain = (workflowId: string, of: ListedChain["memo"]): ListedChain => ({ workflowId, memo: of, startedMs: 5_000, mark: `of ${workflowId}` });
  const asked: unknown[] = [];
  const answer = await engineInstancesSince(at({ instancesSince: async (...given) => {
    asked.push(given);
    return { next: "more", chains: [
      chain(workflowIdOf("direct"), memo), chain(workflowIdOf("by signal"), started("by signal")), chain("another client's", null),
      chain(workflowIdOf("elsewhere", "another population"), started("elsewhere", "another population")), chain("no address", started("\ud800")),
    ] };
  } }), 4_000, "page", Infinity);
  assert.deepEqual(answer, { foreign: 3, next: "more", instances: [
    { processInstanceId: "direct", startedAtEpochMs: 5_000, definition, deploymentId: null, mark: `of ${workflowIdOf("direct")}` },
    { processInstanceId: "by signal", startedAtEpochMs: 5_000, definition: null, deploymentId: 7, mark: `of ${workflowIdOf("by signal")}` },
  ] });
  assert.deepEqual(asked, [[testPopulation, 4_000, "page", false]]);
  const { instances: [listed] } = await engineInstancesSince(host, null, null, Infinity);
  assert.deepEqual([listed?.processInstanceId, listed?.definition], ["direct", definition], "the memory host lists what it was given");
  assert.equal(listed?.mark, (await host.processes.describe(workflowIdOf("direct")))!.mark, "and the mark that it describes");
});

test("the engine lists what the server closed, asked for once, and counts what is no instance of it", async () => {
  const { host, at } = await begun();
  const { memo } = (await host.processes.describe(workflowIdOf("direct")))!;
  const asked: unknown[] = [];
  const answer = await engineEndedInstances(at({ endedSince: async (...given) => {
    asked.push(given);
    return { next: null, chains: [{ workflowId: workflowIdOf("direct"), memo, startedMs: 5_000, mark: "run:9" }, { workflowId: "another client's", memo: null, startedMs: 5_000, mark: null }] };
  } }), 4_000, "page", Infinity);
  assert.deepEqual([answer.instances.map(({ processInstanceId, mark }) => [processInstanceId, mark]), answer.foreign, answer.next, asked], [[["direct", "run:9"]], 1, null, [[testPopulation, 4_000, "page"]]]);
  assert.deepEqual((await engineEndedInstances(host, 0, null, Infinity)).instances, [], "the one that runs is none of them");
});

test("the instance at a locator is told by what its chain retains, and none where nobody can tell", async () => {
  const { host, at } = await begun();
  const { processes } = host;
  const direct = engineProcessLocatorForCanonicalProcess(testPopulation, "direct");
  assert.equal(await engineInstanceIdAt(host, direct, 1_000), "direct");
  assert.equal(await engineInstanceIdAt(host, engineProcessLocatorForCanonicalProcess(testPopulation, "never there"), 1_000), null);
  const another = async (id: string) => ({ ...(await processes.describe(id))!, memo: started("another") });
  assert.equal(await engineInstanceIdAt(at({ describe: another }), direct, 1_000), null);
  assert.equal(await engineInstanceIdAt(at({ describe: () => Promise.reject(new Error("away")) }), direct, 1_000), null);
  assert.equal(await engineInstanceIdAt(at({ describe: () => new Promise(() => undefined) }), direct, 1), null, "an answer that takes too long");
});

test("only the running instances are listed where only those are asked for", async () => {
  const { host } = await begun();
  const names = async (running: boolean) => (await engineInstancesSince(host, null, null, Infinity, running)).instances.map(({ processInstanceId }) => processInstanceId);
  assert.deepEqual([await names(true), await names(false)], [["direct"], ["direct"]]);
  const locator = engineProcessLocatorForCanonicalProcess(testPopulation, "direct");
  await cancelEngineProcess({ host, locator, hostingProcessInstanceId: "direct", commandId: "end" }, Infinity);
  assert.deepEqual([await names(true), await names(false)], [[], ["direct"]]);
});

test("a start is committed, not committed, undecided or gone by what its chain says, and undecided where nothing answers", async () => {
  const { host, at } = await begun();
  const { processes } = host;
  const ask = async (on: EngineHost, id = "direct", committed = false) => (await engineInstanceStart(on, id, committed, Infinity)).status;
  const hidden: ProcessHost["hostView"] = async (id) => ({ ...await processes.hostView(id), view: null });
  const describedAs = (differing: object): ProcessHost["describe"] => async (id) => ({ ...(await processes.describe(id))!, ...differing });
  assert.equal(await ask(host), EngineInstanceStart.Committed);
  assert.equal(await ask(host, "never there"), EngineInstanceStart.Missing);
  assert.equal(await ask(at({ describe: describedAs({ memo: started("another") }) })), EngineInstanceStart.OtherInstance);
  assert.equal(await ask(at({ describe: describedAs({ memo: started("another") }) }), "direct", true), EngineInstanceStart.OtherInstance, "which is no word that this one is gone");
  assert.equal(await ask(at({ hostView: hidden, describe: describedAs({ chain: ChainState.Running }) })), EngineInstanceStart.Undecided);
  assert.equal(await ask(at({ hostView: hidden, describe: describedAs({ chain: ChainState.Ended }) })), EngineInstanceStart.NotCommitted);
  const silent = () => Promise.reject(new Error("no Worker answers"));
  assert.equal(await ask(at({ hostView: silent })), EngineInstanceStart.Undecided);
  assert.equal(await ask(at({ hostView: () => assert.fail("a failing chain answers no Query"), describe: describedAs({ failing: EngineFailingReason.Failed }) })), EngineInstanceStart.Undecided);
  assert.equal(await ask(at({ hostView: () => assert.fail("asked once already") }), "direct", true), EngineInstanceStart.Committed);
  assert.equal(await ask(at({ describe: silent })), EngineInstanceStart.Undecided);
});

test("a committed start tells the intent of a direct one alone, and whether its chain has ended", async () => {
  const { host, at } = await begun();
  const { memo } = (await host.processes.describe(workflowIdOf("direct")))!;
  const intent = (memo as Readonly<{ intent: Readonly<{ protocol: string; intentSha256: string }> }>).intent;
  assert.equal(intent.protocol, engineDirectStartProtocol);
  const answer = async (differing: object, committed: boolean) => await engineInstanceStart(at({
    describe: async (id) => ({ ...(await host.processes.describe(id))!, ...differing }),
  }), "direct", committed, Infinity);
  for (const committed of [false, true]) {
    assert.deepEqual(await answer({ chain: ChainState.Running }, committed), { status: "committed", directIntent: intent, ended: false });
    assert.deepEqual(await answer({ chain: ChainState.Ended }, committed), { status: "committed", directIntent: intent, ended: true });
    for (const other of [{ ...memo, intent: { ...intent, protocol: "bpmn-kernel-message-start" } }, started("direct")]) {
      assert.deepEqual(await answer({ memo: other }, committed), { status: "committed", directIntent: null, ended: false });
    }
  }
});
