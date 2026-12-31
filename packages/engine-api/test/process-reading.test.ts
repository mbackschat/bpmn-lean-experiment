/** One reading of an instance tells what the four single ones tell, for one description and one of each Query, and a part that fails takes no other with it. */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  EngineDefinitionStartStatus, EngineIncidentObservationStatus, EngineOpenWorkStatus, EnginePublicationStatus, completeWork, engineProcessLocatorForCanonicalProcess,
  observeEngineProcessExecution, observeEngineProcessFlowNodeOccurrences, observeEngineProcessIncidents, observeOpenWork, readEngineProcess, startBpmnDefinitionVersion,
  type EngineHost, type EngineProcessReading,
} from "@bpmn-lean/engine-api";
import { ChainState, type ProcessHost } from "@bpmn-lean/temporal-host/host";

import { deployed, limits, scenarioBytes, sha256, standardProfile, testHost, testPopulation } from "./support.ts";

const locator = engineProcessLocatorForCanonicalProcess(testPopulation, "read");
const now = 1_000_000;

async function started() {
  const host = testHost();
  const bytes = await scenarioBytes("user-task-preserved-notation/process.bpmn");
  const start = await startBpmnDefinitionVersion(await deployed({
    host, bytes, sourceId: "approval", expectedSha256: await sha256(bytes), profile: standardProfile,
    expectedProcessId: "Process_SequentialUserTask", version: 1, processInstanceId: "read", initialVariables: [], limits,
  }));
  if (start.status !== EngineDefinitionStartStatus.Started) throw new Error("not started");
  const named = { locator, definition: start.definition, processInstanceId: "read", afterRevision: 0 };
  /** `host` with some of its questions answered otherwise, the names of those asked, and what its reporter was told. */
  const at = (differing: Partial<ProcessHost> = {}) => {
    const [asked, told]: [string[], unknown[]] = [[], []];
    const processes = new Proxy(host.processes, { get: (target, name: keyof ProcessHost) => (...given: never[]) => {
      asked.push(name);
      return ((differing[name] ?? target[name]) as (...args: never[]) => unknown).apply(target, given);
    } }) as ProcessHost;
    return { host: { ...host, processes, reportFailure: (error: unknown) => { told.push(error); } } as EngineHost, asked, told };
  };
  const single = async (from: EngineHost, request = named) => ({
    work: await observeOpenWork({ host: from, locator, hostingProcessInstanceId: request.processInstanceId }),
    incidents: await observeEngineProcessIncidents({ host: from, locator, hostingProcessInstanceId: request.processInstanceId }, now),
    execution: await observeEngineProcessExecution({ ...request, host: from }),
    occurrences: await observeEngineProcessFlowNodeOccurrences({ ...request, host: from }),
  });
  const parts = ({ work, incidents, execution, occurrences }: EngineProcessReading) => ({ work, incidents, execution, occurrences });
  const complete = async () => {
    const open = await observeOpenWork({ host, locator, hostingProcessInstanceId: "read" });
    if (open.status !== EngineOpenWorkStatus.Open) throw new Error(open.status);
    await completeWork({ host, locator, hostingProcessInstanceId: "read", completion: { commandId: "complete", taskId: open.openUserTasks[0]!.id, values: [] } }, Infinity);
  };
  return { host, at, named, single, parts, complete };
}

const questions = ["describe", "publication", "observation", "hostView"];
const lost = () => Promise.reject(new Error("connection refused"));

test("one reading tells of a running instance, a stopped one and an ended one what the four single ones do, with one of each question", async () => {
  const { host, at, named, single, parts, complete } = await started();
  const halt = { commandId: "host:population", outcome: "unsupported", code: "host.population.registrationCapacity" };
  const same = async (differing: Partial<ProcessHost>, asks: readonly string[]) => {
    const { host: shown, asked, told } = at(differing);
    const reading = await readEngineProcess({ ...named, host: shown }, now);
    assert.deepEqual(asked, asks);
    assert.deepEqual(parts(reading), await single(shown));
    assert.deepEqual(told, []);
    return reading;
  };
  const running = await same({}, questions);
  assert.equal(running.mark, (await host.processes.describe(running.workflowId))!.mark);
  assert.deepEqual([running.revision, running.activities], [(await host.processes.hostView(running.workflowId)).revision, false]);
  const halted = await same({ hostView: async (id) => ({ ...await host.processes.hostView(id), halt }) }, questions);
  assert.deepEqual([halted.work.status, halted.running], [EngineOpenWorkStatus.Closed, true], "the list of running instances still shows it");
  assert.equal((await same({ describe: async (id) => ({ ...(await host.processes.describe(id))!, chain: ChainState.EndedOutside }) }, questions)).work.status, EngineOpenWorkStatus.Closed);
  const untold = await same({ describe: async (id) => ({ ...(await host.processes.describe(id))!, pending: null }) }, questions);
  assert.equal(untold.activities, true, "one of which the server's answer lacks something may be under way");
  await complete();
  const over = await same({}, questions);
  assert.deepEqual([over.incidents.status, over.running], [EngineIncidentObservationStatus.Closed, false]);
});

test("an instance that the engine does not know, or that another one stands for, is asked nothing more", async () => {
  const { at, named, single, parts } = await started();
  const absent = at({ describe: async () => null });
  const reading = await readEngineProcess({ ...named, host: absent.host }, now);
  assert.deepEqual(absent.asked, ["describe"]);
  assert.deepEqual([reading.mark, reading.revision], [null, null]);
  assert.deepEqual(parts(reading), await single(absent.host));
  const other = at();
  const another = { ...named, processInstanceId: "of another instance" };
  assert.deepEqual(parts(await readEngineProcess({ ...another, host: other.host }, now)), await single(other.host, another));
});

test("a question without an answer leaves what the others tell, and each failure is told once", async () => {
  const { at, named } = await started();
  const read = async (differing: Partial<ProcessHost>) => {
    const { host, told } = at(differing);
    const { work, incidents, execution, occurrences } = await readEngineProcess({ ...named, host }, now);
    return [work.status, incidents.status, execution.status, occurrences.status, told.length];
  };
  const [open, observed, available, unavailable] = [EngineOpenWorkStatus.Open, EngineIncidentObservationStatus.Observed, EnginePublicationStatus.Available, "unavailable"];
  assert.deepEqual(await read({}), [open, observed, available, available, 0]);
  assert.deepEqual(await read({ describe: lost }), [unavailable, unavailable, unavailable, unavailable, 1]);
  assert.deepEqual(await read({ publication: lost }), [open, observed, unavailable, unavailable, 1]);
  assert.deepEqual(await read({ observation: lost }), [unavailable, unavailable, unavailable, available, 1]);
  assert.deepEqual(await read({ hostView: lost }), [unavailable, unavailable, unavailable, available, 1]);
  assert.deepEqual(await read({ observation: async () => ({ status: "running" }) }), ["unreadable", "unreadable", available, available, 0]);
});

test("a step between two questions gives neither an older mark's reading as new nor a later state as that of the head", async () => {
  for (const [name, seen] of [["observation", EngineOpenWorkStatus.Closed], ["hostView", EngineOpenWorkStatus.Open]] as const) {
    const { host, at, named, complete } = await started();
    const { mark, revision } = await readEngineProcess({ ...named, host }, now);
    const { host: shown } = at({ [name]: async (id: string) => {
      await complete();
      return await host.processes[name](id);
    } });
    const reading = await readEngineProcess({ ...named, host: shown }, now);
    assert.equal(reading.mark, mark, "the mark is the one from before the step, so the list's newer one has the instance asked again");
    assert.equal(reading.work.status, seen);
    assert.ok(reading.revision! > revision!, "more was published than the page tells");
    assert.ok(reading.execution.status === EnginePublicationStatus.Available && reading.execution.current === null, name);
  }
});
