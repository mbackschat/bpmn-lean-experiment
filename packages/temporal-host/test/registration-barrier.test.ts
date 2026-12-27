/**
 * The registration barrier (`workflow-host.ts`, `settled`): a caller's input is answered only once the registry
 * acknowledged exactly the addresses then due and no registration is outstanding. While one is, the registry holds the
 * value before it or its own, whatever the chain's state has become, so a population command sent after the answer could
 * miss a wait the caller saw open. The compiled Workflow runs on the real kernel over a stand-in for the SDK
 * (`workflow-stand-in.ts`), its registrations go to a real registry shard, and each test decides when a registration is
 * applied and when its answer arrives.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { kernelProfileOptions, readKernelProgram } from "@bpmn-lean/bpmn-source";

import type { JsonValue } from "../src/port.ts";
import type { RunProcessArgs } from "../src/protocol.ts";
import { Continued, holdRun, type OpenActivity } from "./workflow-stand-in.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { createRunProcess } = await load("workflow-host") as typeof import("../src/workflow-host.ts");
const { kernelPort } = await load("kernel-port") as typeof import("../src/kernel-port.ts");
const { populationPort } = await load("population-port") as typeof import("../src/population-port.ts");
const registry = await load("population-registry") as typeof import("../src/population-registry.ts");
const { keyedLookup, keyedRegistration } = await load("population-address") as typeof import("../src/population-address.ts");
const { expandStrings } = await load("wire-codec") as typeof import("../src/wire-codec.ts");
const { populationCapacity, registrationCapacityCode } = await load("population") as typeof import("../src/population.ts");

/** A Process of User Tasks one after another, each `[id, messages]` with an interrupting boundary per Message name. */
async function sequence(...tasks: readonly (readonly [id: string, messages: readonly string[]])[]): Promise<JsonValue> {
  const nodes = ["Start", ...tasks.map(([id]) => id), "End"];
  const flows = nodes.slice(1).map((target, index) => `<bpmn:sequenceFlow id="F${String(index)}" sourceRef="${nodes[index]!}" targetRef="${target}"/>`);
  const boundaries = tasks.flatMap(([id, messages]) => messages.map((name) => `<bpmn:boundaryEvent id="${id}${name}" attachedToRef="${id}">
    <bpmn:messageEventDefinition id="${id}${name}D" messageRef="${name}"/></bpmn:boundaryEvent><bpmn:endEvent id="${id}${name}E"/>
    <bpmn:sequenceFlow id="${id}${name}F" sourceRef="${id}${name}" targetRef="${id}${name}E"/>`));
  const xml = `<?xml version="1.0" encoding="UTF-8"?><bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" id="D" targetNamespace="urn:t">
    ${[...new Set(tasks.flatMap(([, messages]) => messages))].map((name) => `<bpmn:message id="${name}" name="${name}"/>`).join("")}
    <bpmn:process id="P" isExecutable="true"><bpmn:startEvent id="Start"/>${tasks.map(([id]) => `<bpmn:userTask id="${id}"/>`).join("")}<bpmn:endEvent id="End"/>
    ${boundaries.join("")}${flows.join("")}</bpmn:process></bpmn:definitions>`;
  const read = await readKernelProgram({ bytes: new TextEncoder().encode(xml), overlay: null, profile: "test-profile",
    limits: { maxBytes: 1_048_576, parserDeadlineMs: 1_000 } }, kernelProfileOptions([]));
  if (read.kind !== "read") throw new Error(`reader refused ${read.code}`);
  return JSON.parse(JSON.stringify(read.program)) as JsonValue;
}

const workflowId = "W";
/** The registry shard the chain registers in, and what becomes of a registration there. */
function shard() {
  let state = registry.emptyShard;
  return {
    /** Applies the registration and returns the shard's refusal, `null` when it holds it; `keyRoom` 0 refuses an addition. */
    apply: ({ request }: OpenActivity, keyRoom: number = populationCapacity.addressKeys): string | null => {
      const { registration } = request as import("../src/population-contract.ts").RegistrationRequest;
      const keyed = keyedRegistration({ ...registration, addresses: expandStrings(registration.addresses) as unknown as import("../src/population-registry.ts").WaitAddress[] });
      const [next, { refused }] = registry.shardRegister({ population: "P", shard: 0 }, state, keyed, true, registrationCapacityCode, keyRoom);
      state = next;
      return refused;
    },
    /** Which Messages of `names` a lookup finds the chain by. */
    finds: (...names: readonly string[]): readonly string[] => names.filter((name) =>
      registry.shardLookupAll(state, keyedLookup({ kind: "message", name: null, channel: { kind: "directMessage", messageId: name }, deployments: null })).includes(workflowId)),
  };
}

const startOf = (program: JsonValue): RunProcessArgs => ({
  kind: "start", program, config: { scheduling: "external", effectStartToCloseMs: 60_000, historyEventBudget: null },
  population: { population: "P", deploymentId: 1 }, start: { kind: "start", commandId: "start", instanceId: "I", at: 1, variables: [] },
} as RunProcessArgs);
const hold = (args: RunProcessArgs) => holdRun(workflowId, () => createRunProcess(kernelPort, populationPort)(args));
const completing = (elementId: string): JsonValue => ({ kind: "command", commandId: `complete-${elementId}`, at: 1,
  occurrence: { processInstanceId: "I", elementId, activation: 1 }, action: { kind: "completeUserTask", values: [] } });
const outcome = (sent: { readonly answered: unknown }): string | null => (sent.answered as { readonly outcome: string } | null)?.outcome ?? null;
const only = (run: ReturnType<typeof hold>): OpenActivity => {
  assert.deepEqual(run.activities.map(({ name }) => name), ["registerPopulation"], "one registration is outstanding");
  return run.activities[0]!;
};

/** A Run whose start registered the first task's addresses. */
async function registered(program: JsonValue) {
  const run = hold(startOf(program));
  const held = shard();
  await run.settle();
  only(run).answer(held.apply(only(run)));
  await run.settle();
  return { run, held };
}

test("an input that makes the last acknowledged addresses due again waits for the registration under way and for its own", async () => {
  const { run, held } = await registered(await sequence(["H1", ["M"]], ["U", []], ["H2", ["M"]]));
  const leaving = run.update("command", completing("H1"));
  await run.settle();
  const removal = only(run);
  assert.equal(held.apply(removal), null, "the shard applied the removal, and its answer is on its way, or retried");
  const returning = run.update("command", completing("U"));
  await run.settle();
  assert.deepEqual([held.finds("M"), outcome(leaving), outcome(returning)], [[], null, null], "no caller is answered while no lookup finds H2's wait");
  removal.answer(null);
  await run.settle();
  assert.deepEqual([outcome(leaving), outcome(returning)], [null, null], "nor before the registry acknowledged what is due now");
  only(run).answer(held.apply(only(run)));
  await run.settle();
  assert.deepEqual([held.finds("M"), outcome(leaving), outcome(returning)], [["M"], "committed", "committed"]);
  assert.equal(run.activities.length, 0);
});

test("a start's caller waits for the start's registration under way, though a later input leaves no address due", async () => {
  const run = hold(startOf(await sequence(["H1", ["M"]], ["U", []])));
  const held = shard();
  const settle = run.update("settle");
  await run.settle();
  const first = only(run);
  held.apply(first);
  const leaving = run.update("command", completing("H1"));
  await run.settle();
  assert.deepEqual([held.finds("M"), settle.answered, leaving.answered], [["M"], null, null], "the registry holds an address no longer due");
  first.answer(null);
  await run.settle();
  only(run).answer(held.apply(only(run)));
  await run.settle();
  assert.deepEqual([held.finds("M"), typeof settle.answered, outcome(leaving)], [[], "number", "committed"]);
});

test("the input that ends the instance is answered once the registry holds the chain no more", async () => {
  const { run, held } = await registered(await sequence(["H1", ["M"]]));
  const ending = run.update("command", completing("H1"));
  await run.settle();
  assert.deepEqual([held.finds("M"), outcome(ending), run.ended()], [["M"], null, null]);
  only(run).answer(held.apply(only(run)));
  await run.settle();
  assert.deepEqual([held.finds("M"), outcome(ending), (run.ended() as { kind: string }).kind], [[], "committed", "ended"]);
});

test("a refused registration halts the chain and withdraws the addresses registered before it, before its caller is answered", async () => {
  const { run, held } = await registered(await sequence(["H1", ["M"]], ["H2", ["M", "N"]]));
  const moving = run.update("command", completing("H1"));
  await run.settle();
  const refused = held.apply(only(run), 0);
  assert.equal(refused, registry.addressKeyCapacityCode);
  only(run).answer(refused);
  await run.settle();
  assert.deepEqual([held.finds("M", "N"), outcome(moving)], [["M"], null], "the shard keeps the registration the refused one would have replaced");
  only(run).answer(held.apply(only(run)));
  await run.settle();
  assert.deepEqual([held.finds("M", "N"), outcome(moving)], [[], "committed"]);
  assert.deepEqual((run.ended() as { halt: unknown }).halt, { commandId: "host:population", outcome: "unsupported", code: refused });
});

test("a registration that fails for good fails the Run, and no caller is told that its input is registered", async () => {
  const { run } = await registered(await sequence(["H1", ["M"]], ["U", []], ["H2", ["M"]]));
  const sent = [run.update("command", completing("H1"))];
  await run.settle();
  sent.push(run.update("command", completing("U")));
  await run.settle();
  only(run).fail(new Error("the service refused the request as invalid"));
  await run.settle();
  assert.deepEqual([(run.ended() as Error).message, ...sent.map(outcome)], ["the service refused the request as invalid", null, null]);
});

test("a Run continues as new only with a registration the registry acknowledged, which its successor takes as held", async () => {
  const { run, held } = await registered(await sequence(["H1", ["M"]], ["U", []], ["H2", ["M"]], ["H3", ["N"]]));
  run.info.continueAsNewSuggested = true;
  const leaving = run.update("command", completing("H1"));
  await run.settle();
  const removal = only(run);
  held.apply(removal);
  const returning = run.update("command", completing("U"));
  await run.settle();
  assert.deepEqual([run.ended(), outcome(leaving), outcome(returning)], [null, null, null], "the drain waits for the registration under way");
  removal.answer(null);
  await run.settle();
  assert.equal(run.ended(), null, "and for the one due after it");
  only(run).answer(held.apply(only(run)));
  await run.settle();
  assert.deepEqual([held.finds("M"), outcome(leaving), outcome(returning)], [["M"], "committed", "committed"]);
  const continued = run.ended();
  assert.ok(continued instanceof Continued && continued.next.kind === "continue");
  assert.deepEqual(continued.next.carry.registeredAddresses, [{ message: { channel: { kind: "directMessage", messageId: "M" } } }]);
  const next = hold(JSON.parse(JSON.stringify(continued.next)) as RunProcessArgs);
  await next.settle();
  assert.equal(next.activities.length, 0, "the successor registers nothing again");
  const onward = next.update("command", completing("H2"));
  await next.settle();
  assert.equal(outcome(onward), null);
  only(next).answer(held.apply(only(next)));
  await next.settle();
  assert.deepEqual([held.finds("M", "N"), outcome(onward)], [["N"], "committed"]);
});
