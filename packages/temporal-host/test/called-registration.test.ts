/**
 * The registration of a program that carries a process of another deployment, assembled before it is sent for the number and
 * the versions its sender expects (PC-SCOPE-03): the ingress takes it only while both still hold, over the compiled
 * Workflows, Activities and clients on the stand-in for Temporal, and the memory host alike.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { programWithCalled, type KernelJson } from "@bpmn-lean/bpmn-source";

import type { HostConfig, ProgramVerdict } from "../src/host-contract.ts";
import type { JsonValue } from "../src/port.ts";
import { createdIngress } from "./fixtures/created-ingress.ts";
import { programOf } from "./fixtures/programs.ts";
import { TemporalStandIn, inOrder } from "./temporal-stand-in.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const workflows = { ...await load("workflows") as object } as ConstructorParameters<typeof TemporalStandIn>[0]["workflows"];
const { createHostActivities } = await load("activities") as typeof import("../src/activities.ts");
const { PopulationClient } = await load("client") as typeof import("../src/client.ts");
const { createMemoryProcessHost } = await load("memory-host") as typeof import("../src/memory-host.ts");
const { populationIngressWorkflowId } = await load("population-address") as typeof import("../src/population-address.ts");

const config: HostConfig = { scheduling: "durable" as HostConfig["scheduling"], historyEventBudget: null };
const overtaken = { refused: "host.population.calledOvertaken" };

/** A document of one Process `key` that waits in a User Task and then calls `called`, if it names one. */
const document = (key: string, called: string | null = null): Promise<JsonValue> => programOf(new TextEncoder().encode(
  `<?xml version="1.0" encoding="UTF-8"?><definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:t="urn:test" id="D" targetNamespace="urn:test">
  <process id="${key}" isExecutable="true">${[`<startEvent id="${key}_S"/>`, `<userTask id="${key}_T"/>`,
    ...called === null ? [] : [`<callActivity id="${key}_C" calledElement="t:${called}"/>`], `<endEvent id="${key}_E"/>`].join("")}
  ${(called === null ? ["S", "T", "E"] : ["S", "T", "C", "E"]).map((id, index, ids) => index === 0 ? ""
    : `<sequenceFlow id="${key}_${ids[index - 1]!}${id}" sourceRef="${key}_${ids[index - 1]!}" targetRef="${key}_${id}"/>`).join("")}</process></definitions>`));
const [check, order, back] = [await document("Check"), await document("Order", "Check"), await document("Return", "Check")];

const request = (deploymentRequestId: string, program: JsonValue) => ({ deploymentRequestId, label: null, digest: `digest of ${deploymentRequestId}`, program });

/** The registration of `own`, whose Process is `key`, for a sender who expects `number` and `version` and found `Check` newest at `called`. */
function calling(deploymentRequestId: string, key: string, own: JsonValue, number: number, called: number, version = 1) {
  const versions = [[key, version]] as const;
  const bound = programWithCalled(own as KernelJson, { deploymentId: number, versions }, [{ deploymentId: called, versions: [["Check", called]], program: check as KernelJson }]);
  assert.ok("program" in bound, JSON.stringify(bound));
  return { ...request(deploymentRequestId, own), program: bound.program as JsonValue, assembledFor: { deploymentId: number, versions, called: [["Check", called]] as const } };
}

type Held = "writeShardRecords" | "startDeployment";

/** A population on the stand-in, whose programs `judges` judges and takes all without it; `heldAt` holds one of its Activities up. */
function hosted(judges: (request: { readonly program: JsonValue }) => Promise<ProgramVerdict> = async () => ({ refused: null })) {
  const real = createHostActivities({ effects: async () => { throw new Error("no effect runs"); }, scriptTimeoutMs: 1_000 });
  let held: { readonly name: Held; readonly gate: PromiseWithResolvers<void>; waiting: boolean } | null = null;
  const gated = <Request, Answer>(name: Held, activity: (request: Request) => Promise<Answer>) => async (given: Request): Promise<Answer> => {
    if (held?.name === name) {
      held.waiting = true;
      await held.gate.promise;
    }
    return activity(given);
  };
  const temporal = new TemporalStandIn({ workflows, scheduler: inOrder, judges, activities: { ...real, writeShardRecords: gated("writeShardRecords", real.writeShardRecords),
    startDeployment: gated("startDeployment", real.startDeployment) } as unknown as ConstructorParameters<typeof TemporalStandIn>[0]["activities"] });
  createdIngress(temporal, config);
  const population = new PopulationClient(temporal.client(), "P", config);
  let callers = 0;
  const sent = <T>(call: () => Promise<T>) => {
    callers += 1;
    const told: { answer?: T; error?: unknown; settled: boolean } = { settled: false };
    void temporal.as(`client ${String(callers)}`, call).then((answer) => { Object.assign(told, { answer, settled: true }); },
      (error: unknown) => { Object.assign(told, { error, settled: true }); });
    return told;
  };
  const settled = async <T>(told: ReturnType<typeof sent<T>>): Promise<T> => {
    assert.ok(await temporal.settle(() => told.settled, { limit: 5_000 }), `no answer: ${temporal.history.slice(-3).join("; ")}`);
    if (told.error !== undefined) throw told.error;
    return told.answer as T;
  };
  const deploying = (given: ReturnType<typeof request>) => sent(() => population.registerDeployment(given));
  return {
    temporal, population, deploying, settled, ask: <T>(call: () => Promise<T>): Promise<T> => settled(sent(call)),
    deploy: (given: ReturnType<typeof request>) => settled(deploying(given)),
    /** Sends `given` and lets everything happen up to the held Activity `name`, whose release it answers. */
    heldAt: async (name: Held, given: ReturnType<typeof request>) => {
      const gate = held = { name, gate: Promise.withResolvers<void>(), waiting: false };
      const told = deploying(given);
      assert.ok(await temporal.settle(() => gate.waiting, { limit: 5_000 }), `${name} is not reached`);
      return { told, release: () => { held = null; gate.gate.resolve(); } };
    },
    ingress: () => temporal.run(populationIngressWorkflowId("P"))!,
  };
}

const numbered = (answer: { readonly deploymentId: number } | { readonly refused: string }) => "refused" in answer ? answer.refused : answer.deploymentId;

test("a caller assembled while a newer version of its called process wrote no record yet has the right number and the old version, and is refused", async () => {
  const { deploy, heldAt, deploying, settled, temporal, population, ask } = hosted();
  assert.equal(numbered(await deploy(request("check 1", check))), 1);
  // The ingress holds the second version by now, so number 3 is the next; its record still names deployment 1.
  const second = await heldAt("writeShardRecords", request("check 2", check));
  const stale = deploying(calling("order", "Order", order, 3, 1));
  assert.ok(!await temporal.settle(() => stale.settled, { patient: false, limit: 500 }), "it is compared before the records are written");
  second.release();
  assert.equal(numbered(await settled(second.told)), 2);
  assert.deepEqual(await settled(stale), overtaken);
  assert.equal(await ask(() => population.deployment("order")), null, "nothing is recorded");
  assert.equal(numbered(await deploy(calling("order", "Order", order, 3, 2))), 3, "and no number is used");
});

test("a deployment sent while a caller is being registered waits for its turn: the caller keeps the number and the version it was assembled for", async () => {
  const { deploy, heldAt, deploying, settled, temporal, population, ask } = hosted();
  await deploy(request("check 1", check));
  const caller = await heldAt("startDeployment", calling("order", "Order", order, 2, 1));
  const newer = deploying(request("check 2", check));
  assert.ok(!await temporal.settle(() => newer.settled, { patient: false, limit: 500 }), "a deployment registered within another's turn");
  caller.release();
  assert.deepEqual([numbered(await settled(caller.told)), numbered(await settled(newer))], [2, 3]);
  // The caller's copy of `Check` counts as no version of it.
  const { ordinals, newest } = await ask(() => population.newestVersions(["Check", "Order", "None"]));
  assert.deepEqual([ordinals, Object.fromEntries(newest.map(([key, ...version]) => [key, version]))], [3, { Check: [2, 3], Order: [1, 2] }]);
});

test("a program is refused for another number, for another version of its own process and for a called process that is not there", async () => {
  const { deploy } = hosted();
  assert.deepEqual(await deploy(calling("order", "Order", order, 1, 1)), overtaken);
  await deploy(request("check 1", check));
  assert.deepEqual(await deploy(calling("order", "Order", order, 1, 1)), overtaken);
  assert.deepEqual(await deploy(calling("order", "Order", order, 3, 1)), overtaken);
  assert.deepEqual(await deploy(calling("order", "Order", order, 2, 1, 2)), overtaken);
  assert.equal(numbered(await deploy(calling("order", "Order", order, 2, 1))), 2);
});

test("a program for another registry that the Worker refuses is overtaken and not refused for good", async () => {
  const { deploy, population, ask } = hosted(async ({ program }) => ({ refused: JSON.stringify(program).includes("Order_C") ? "work.call.ambiguous" : null }));
  await deploy(request("check 1", check));
  await deploy(request("check 2", check));
  assert.deepEqual(await deploy(calling("order", "Order", order, 2, 1)), overtaken);
  assert.equal(await ask(() => population.deployment("order")), null);
  assert.deepEqual(numbered(await deploy(calling("order", "Order", order, 3, 2))), "work.call.ambiguous");
});

test("a caller sent again is answered as it was registered, whatever was deployed since and whatever it is assembled for now", async () => {
  const { deploy } = hosted();
  await deploy(request("check 1", check));
  const first = await deploy(calling("order", "Order", order, 2, 1));
  await deploy(request("check 2", check));
  assert.deepEqual(await deploy(calling("order", "Order", order, 2, 1)), first);
  assert.deepEqual(await deploy(calling("order", "Order", order, 4, 3, 2)), first);
  assert.equal(numbered(await deploy({ ...calling("order", "Order", order, 4, 3, 2), digest: "another" })), "host.population.deploymentRequestConflict");
  assert.equal(numbered(await deploy(calling("order again", "Order", order, 4, 3, 2))), 4, "another request is another version");
});

/** Each registered caller with the deployment its `Check` was taken from. */
const bindings = (registered: readonly { readonly deploymentId: number; readonly program: JsonValue }[]) => registered.flatMap(({ deploymentId, program }) =>
  (program as unknown as { readonly processes: readonly { readonly definition: { readonly key: string; readonly deployment: number | null } }[] }).processes
    .map(({ definition }) => [deploymentId, definition.deployment]));

for (const newerFirst of [true, false]) {
  test(`of two callers and a version of the process they call, all sent at once with the newer version ${newerFirst ? "first" : "last"}, each takes a number of its own and no caller an old version`, async () => {
    const { deploy, deploying, settled, population, ask } = hosted();
    await deploy(request("check 1", check));
    const callers = [["order", "Order", order], ["return", "Return", back]] as const;
    const newer = newerFirst ? deploying(request("check 2", check)) : null;
    const sent = callers.map(([id, key, own]) => ({ id, key, own, told: deploying(calling(id, key, own, 2, 1)) }));
    const later = newer ?? deploying(request("check 2", check));
    const answers: [string, ReturnType<typeof numbered>][] = [];
    for (const { id, told } of sent) answers.push([id, numbered(await settled(told))]);
    const version = numbered(await settled(later));
    assert.deepEqual(answers, newerFirst ? [["order", overtaken.refused], ["return", overtaken.refused]] : [["order", 2], ["return", overtaken.refused]]);
    for (const { id, key, own } of sent.filter((_, index) => answers[index]![1] === overtaken.refused)) {
      const { ordinals, newest } = await ask(() => population.newestVersions(["Check"]));
      assert.ok("deploymentId" in await deploy(calling(id, key, own, ordinals + 1, newest[0]![2])));
    }
    const registered = await ask(() => population.deployments());
    assert.deepEqual([version, bindings(registered)], newerFirst ? [2, [[3, 2], [4, 2]]] : [3, [[2, 1], [4, 3]]]);
  });
}

test("a Run that ends with a caller under way hands it to the next Run, which compares it with what was registered there", async () => {
  const text = JSON.stringify(calling("order", "Order", order, 2, 1).program);
  const { promise: judged, resolve: finish } = Promise.withResolvers<void>();
  let asked = 0;
  const { temporal, deploy, deploying, settled, ask, population, ingress } = hosted(async ({ program }) => {
    if (JSON.stringify(program) === text) {
      asked += 1;
      await judged;
    }
    return { refused: null };
  });
  await deploy(request("check 1", check));
  const caller = deploying(calling("order", "Order", order, 2, 1));
  assert.ok(await temporal.settle(() => asked === 1, { limit: 5_000 }));
  const { runId } = ingress().info;
  ingress().info.continueAsNewSuggested = true;
  await ask(() => population.command("publish", { commandId: "n", address: { name: "Nobody" }, criteria: [], variables: [], mode: "executionsOnly" }));
  assert.ok(await temporal.settle(() => ingress().info.runId !== runId && asked === 2, { limit: 5_000 }), "the next Run does not take it");
  assert.equal(numbered(await deploy(request("check 2", check))), 2);
  finish();
  assert.deepEqual(await settled(caller), overtaken);
  assert.equal(numbered(await deploy(calling("order", "Order", order, 3, 2))), 3);
});

test("a refused deployment uses a number, which a caller's sender is told and no registered deployment shows", async () => {
  const { deploy, population, ask } = hosted(async ({ program }) => ({ refused: JSON.stringify(program).includes("Return") ? "refused" : null }));
  await deploy(request("check 1", check));
  await deploy(request("refused", back));
  const { ordinals, newest } = await ask(() => population.newestVersions(["Check"]));
  assert.deepEqual([ordinals, newest, await ask(() => population.deploymentIds())], [2, [["Check", 1, 1]], [1]]);
  assert.equal(numbered(await deploy(calling("order", "Order", order, ordinals + 1, 1))), 3);
});

test("the memory host refuses, records and answers alike", async () => {
  const { deploy, population, ask } = hosted();
  const memory = createMemoryProcessHost({ taskQueue: "q", now: () => 0 }).createPopulation("P", config);
  const steps = [request("check 1", check), calling("order", "Order", order, 3, 1), calling("order", "Order", order, 2, 1), request("check 2", check),
    calling("order", "Order", order, 2, 1), calling("return", "Return", back, 4, 1), calling("return", "Return", back, 4, 3), calling("none", "Return", back, 5, 4)];
  const told = [];
  for (const step of steps) {
    const answers = [await deploy(step), await memory.registerDeployment(step)].map(numbered);
    assert.equal(answers[0], answers[1], step.deploymentRequestId);
    told.push(answers[0]);
  }
  assert.deepEqual(told, [1, overtaken.refused, 2, 3, 2, overtaken.refused, 4, overtaken.refused]);
  const reads: ((host: typeof memory | typeof population) => Promise<unknown>)[] = [(host) => host.newestVersions(["Return", "Check", "None"]),
    (host) => host.registeredVersions(3), (host) => host.registeredVersions(9)];
  for (const read of reads) {
    assert.deepEqual(await read(memory), await ask(() => read(population)));
  }
});

test("the processes that begin with a Message are read alike of Temporal and of the memory host, and a newer version without it is one no more", async () => {
  const begun = (key: string, name: string): Promise<JsonValue> => programOf(new TextEncoder().encode(
    `<?xml version="1.0" encoding="UTF-8"?><definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" id="D" targetNamespace="urn:test"><message id="M" name="${name}"/>
    <process id="${key}" isExecutable="true"><startEvent id="S"><messageEventDefinition id="By" messageRef="M"/></startEvent><endEvent id="E"/><sequenceFlow id="F" sourceRef="S" targetRef="E"/></process></definitions>`));
  const { deploy, population, ask } = hosted();
  const memory = createMemoryProcessHost({ taskQueue: "q", now: () => 0 }).createPopulation("P", config);
  const readBy = async (names: readonly string[]) => {
    const [held, told] = [await memory.messageStarters(names), await ask(() => population.messageStarters(names))];
    assert.deepEqual(told, held);
    return Object.fromEntries(told.map(({ name, keys }) => [name, keys]));
  };
  assert.deepEqual(await readBy(["paid", "sent"]), {});
  for (const [id, program] of [["a", await begun("A", "paid")], ["b", await begun("B", "paid")], ["c", await begun("C", "sent")]] as const) {
    assert.equal(numbered(await deploy(request(id, program))), numbered(await memory.registerDeployment(request(id, program))));
  }
  assert.deepEqual(await readBy(["paid", "sent", "never"]), { paid: ["A", "B"], sent: ["C"] });
  const changed = request("a 2", await begun("A", "sent"));
  assert.equal(numbered(await deploy(changed)), numbered(await memory.registerDeployment(changed)));
  assert.deepEqual(await readBy(["paid", "sent"]), { paid: ["B"], sent: ["C", "A"] });
});
