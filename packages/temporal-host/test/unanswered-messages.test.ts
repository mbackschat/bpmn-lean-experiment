/**
 * What the ingress tells of the Messages that it refused because an instance did not answer (`unanswered-messages.ts`): the
 * instance and the Message in one line, until it is past the instance. The compiled Workflows, Activities and clients run on
 * the stand-in for Temporal, whose Queries of a broken chain fail at once.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { PopulationStandCause } from "@bpmn-lean/temporal-host/host";

import type { KeyedRegistration } from "../src/population-registry.ts";
import type { UnansweredLine } from "../src/unanswered-messages.ts";
import type { JsonValue } from "../src/port.ts";
import { wireProgram } from "./fixtures/boundary-sequence.ts";
import { flows } from "./fixtures/service-tasks.ts";
import { hosted, ingressId } from "./fixtures/standing-host.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { soughtMessage, toldOf, unansweredKept, withAnswered, withLookedThrough, withRefused } = await load("unanswered-messages") as typeof import("../src/unanswered-messages.ts");
const { keyedRegistration, registrationUpdateId } = await load("population-address") as typeof import("../src/population-address.ts");
const { expandStrings } = await load("wire-codec") as typeof import("../src/wire-codec.ts");
const { populationRegisterUpdate } = await load("protocol") as typeof import("../src/protocol.ts");
const { silenceKeptMs } = await load("population-silent") as typeof import("../src/population-silent.ts");

const minute = 60_000;
const refusal = { kind: "rejected", code: "host.population.receiverUnanswered" };
const direct = (messageId: string): JsonValue => ({ kind: "directMessage", messageId });

/** A population with an instance `v1` of version 1 and `v2` of version 2 of one process, which each take the Message `M` any number of times. */
async function versions() {
  const host = await hosted();
  const { temporal, population, calling, settled, deploying, starting } = host;
  const programs: JsonValue[] = [];
  for (const [index, task] of ["A", "B"].entries()) {
    const program = await wireProgram("message", ["M"], [`<bpmn:userTask id="${task}"/>`,
      `<bpmn:boundaryEvent id="On" attachedToRef="${task}" cancelActivity="false"><bpmn:messageEventDefinition id="OnD" messageRef="M"/></bpmn:boundaryEvent><bpmn:userTask id="Took"/>`,
      flows(["Start", task], [task, "End"], ["On", "Took"], ["Took", "End"])].join(""), null, { key: "K" });
    programs.push(program);
    assert.ok("deploymentId" in await settled(deploying(task, program), true));
    assert.equal((await settled(starting(`v${String(index + 1)}`, program, index + 1), true)).outcome, "committed");
  }
  let sent = 0;
  /** What becomes of the Message `M` with a key and a payload, sent to the version `deploymentId` as the platform sends it, or as `address` says. */
  const sends = async (deploymentId: number, address: Readonly<Record<string, JsonValue>> = { channel: direct("M") }): Promise<unknown> => {
    sent += 1;
    const told = calling(() => population.command("publish", { commandId: `secret-command-${String(sent)}`, address: { ...address, definition: { deploymentId } },
      criteria: [], variables: [{ name: "secretName", value: { kind: "string", value: "secret value" } }], mode: "executionsOnly" }));
    assert.ok(await temporal.settle(() => told.settled, { limit: 20_000 }), "no answer");
    if (told.error !== undefined) throw told.error;
    return "resolution" in told.answer! ? told.answer.resolution : told.answer;
  };
  const standing = () => settled(calling(() => population.standing()));
  const lines = async () => (await standing()).unanswered.messages.map(({ chain, deploymentId, messageId, refused, firstMs, lastMs, answeredMs }) =>
    ({ of: chain.workflowId, deploymentId, messageId, refused, since: lastMs - firstMs, answered: answeredMs === null ? null : answeredMs >= lastMs }));
  return { ...host, programs, sends, standing, lines };
}

test("a Message refused for a silent instance is told with that instance, once for each version, and nothing of what it brought", async () => {
  const { temporal, sends, standing, lines } = await versions();
  const quiet = await standing();
  assert.deepEqual([quiet.unanswered.messages, typeof quiet.unanswered.sinceMs], [[], "number"]);
  temporal.breaks("v1");
  temporal.breaks("v2");
  assert.deepEqual([await sends(1), await sends(1), await sends(2)], [refusal, refusal, refusal]);
  const line = { deploymentId: 1, messageId: "M", answered: null };
  assert.deepEqual((await lines()).map(({ since: _since, ...told }) => told), [{ ...line, of: "v1", refused: 2 }, { ...line, of: "v2", deploymentId: 2, refused: 1 }]);
  const told = await standing();
  assert.ok(told.unanswered.messages.every(({ chain }) => chain.memo !== null), "their memos name the instances");
  assert.doesNotMatch(JSON.stringify(told), /secret|directMessage/u);
});

test("a Message sent by a name is told without it, since the name can come from an instance's data", async () => {
  const { temporal, sends, standing, lines } = await versions();
  temporal.breaks("v1");
  assert.deepEqual([await sends(1, { name: "M" }), await sends(1)], [refusal, refusal]);
  assert.deepEqual((await lines()).map(({ of, messageId, refused }) => [of, messageId, refused]), [["v1", null, 1], ["v1", "M", 1]]);
  assert.deepEqual((await standing()).unanswered.messages.map((line) => Object.keys(line).sort()),
    Array.from({ length: 2 }, () => ["answeredMs", "chain", "deploymentId", "firstMs", "lastMs", "messageId", "refused"]));
  temporal.mends("v1");
  assert.equal((await sends(1) as { readonly kind: string }).kind, "committed");
  assert.deepEqual((await lines()).map(({ answered }) => answered), [true, true], "the instance answered, whatever it was asked for");
});

for (const [when, pause] of [["at once", 0], ["after the Run forgot that it was silent", silenceKeptMs + minute]] as const) {
  test(`a line tells that the engine is past the instance once it answers ${when}, and takes that back with the next refusal`, async () => {
    const { temporal, sends, lines } = await versions();
    temporal.breaks("v1");
    assert.deepEqual(await sends(1, { name: "M" }), refusal);
    temporal.now += pause;
    temporal.mends("v1");
    assert.deepEqual((await lines()).map(({ answered }) => answered), [null], "nobody asked it yet");
    assert.equal((await sends(1, { name: "M" }) as { readonly kind: string }).kind, "committed");
    assert.deepEqual((await lines()).map(({ refused, answered }) => [refused, answered]), [[1, true]]);
    temporal.breaks("v1");
    assert.deepEqual(await sends(1, { name: "M" }), refusal);
    assert.deepEqual((await lines()).map(({ refused, answered }) => [refused, answered]), [[2, null]]);
  });
}

test("an instance that was ended in Temporal holds up no Message any more, and the line says so with the next one", async () => {
  const { temporal, sends, lines } = await versions();
  temporal.breaks("v1");
  assert.deepEqual(await sends(1), refusal);
  temporal.terminate("v1");
  assert.deepEqual(await sends(1), { kind: "noMatch" });
  assert.deepEqual((await lines()).map(({ of, refused, answered }) => [of, refused, answered]), [["v1", 1, true]]);
});

test("of several silent instances of one version each refusal tells the first alone, and the next one once that is past", async () => {
  const { temporal, sends, lines, starting, settled, programs } = await versions();
  for (const name of ["w1", "w2"]) assert.equal((await settled(starting(name, programs[0]!, 1), true)).outcome, "committed");
  for (const name of ["v1", "w1", "w2"]) temporal.breaks(name);
  for (let count = 0; count < 4; count += 1) assert.deepEqual(await sends(1), refusal);
  const [first, ...others] = await lines();
  assert.deepEqual([first?.refused, others], [4, []]);
  temporal.terminate(first!.of);
  assert.deepEqual(await sends(1), refusal);
  assert.deepEqual((await lines()).map(({ of, answered }) => [of === first!.of, answered]), [[true, true], [false, null]]);
});

test("a broken instance whose Worker repeats an offer to the next Run passes for one that answered, until the next refusal", async () => {
  const { temporal, sends, lines, settled, calling, run } = await versions();
  const [, [offered]] = temporal.run("v1")!.scheduled.find(([name]) => name === "registerPopulation")!;
  const { registration: packed } = offered as { readonly registration: KeyedRegistration };
  const registration = keyedRegistration({ ...packed, addresses: expandStrings(packed.addresses as never) as never });
  temporal.breaks("v1");
  run().info.continueAsNewSuggested = true;
  assert.equal((await sends(2) as { readonly kind: string }).kind, "committed");
  assert.ok(await temporal.settle(() => run().ordinal === 2, { limit: 5_000 }));
  assert.deepEqual(await sends(1), refusal);
  await settled(calling(() => temporal.client().workflow.getHandle(ingressId).executeUpdate(populationRegisterUpdate, { args: [registration], updateId: registrationUpdateId(registration) })), true);
  assert.deepEqual((await lines()).map(({ refused, answered }) => [refused, answered]), [[1, true]], "an Activity repeats it without the instance");
  assert.deepEqual(await sends(1), refusal);
  assert.deepEqual((await lines()).map(({ refused, answered }) => [refused, answered]), [[2, null]]);
});

test("while a Message waits for a silent instance, the engine tells which one it is", async () => {
  const { temporal, population, calling, standing } = await versions();
  temporal.breaks("v2");
  const told = calling(() => population.command("publish", { commandId: "waits", address: { channel: direct("M"), definition: { deploymentId: 2 } }, criteria: [], variables: [], mode: "executionsOnly" }));
  const until = temporal.now + 3 * minute;
  await temporal.settle(() => temporal.now >= until, { limit: 50_000 });
  const { stands: [stand] } = await standing();
  assert.ok(!told.settled && stand?.cause === PopulationStandCause.InstanceSilent);
  assert.deepEqual([stand.chain.workflowId, stand.message], ["v2", { deploymentId: 2, messageId: "M" }]);
});

test("the next Run carries no line and tells that it counts anew", async () => {
  const { temporal, sends, standing, lines, run } = await versions();
  temporal.breaks("v1");
  assert.deepEqual(await sends(1), refusal);
  const before = (await standing()).unanswered.sinceMs!;
  run().info.continueAsNewSuggested = true;
  temporal.mends("v1");
  assert.equal((await sends(1) as { readonly kind: string }).kind, "committed");
  assert.ok(await temporal.settle(() => run().ordinal === 2, { limit: 5_000 }));
  assert.deepEqual(await lines(), []);
  assert.ok((await standing()).unanswered.sinceMs! > before);
  assert.doesNotMatch(JSON.stringify(run().args), /answeredMs|"look"|"v1"/u);
});

test("the newest lines are kept, their times never run backwards, and only a line without an answer takes one", () => {
  const channel = soughtMessage({ channel: direct("M"), name: null }, 1);
  assert.deepEqual([channel.told, soughtMessage({ channel: { kind: "unspecifiedMessage" }, name: null }, null).told, soughtMessage({ channel: null, name: "secret" }, 1).told],
    [{ deploymentId: 1, messageId: "M" }, { deploymentId: null, messageId: null }, { deploymentId: 1, messageId: null }]);
  const many = Array.from({ length: unansweredKept + 1 }, (_, index) => index).reduce<readonly UnansweredLine[]>((lines, index) => withRefused(lines, channel, String(index), index), []);
  assert.deepEqual(many.map(({ workflowId }) => workflowId), Array.from({ length: unansweredKept }, (_, index) => String(index + 1)));
  const [again] = withRefused(many, channel, "5", 2).slice(-1);
  assert.deepEqual([again?.workflowId, again?.refused, again?.firstMs, again?.lastMs], ["5", 2, 5, 5], "a clock that was set back");
  const answered = withAnswered(many, "5", 3);
  assert.deepEqual(answered.flatMap(({ workflowId, answeredMs }) => answeredMs === null ? [] : [[workflowId, answeredMs]]), [["5", 5]]);
  const through = withLookedThrough(answered, channel, 90);
  assert.deepEqual(new Set(through.map(({ workflowId, answeredMs }) => workflowId === "5" ? answeredMs === 5 : answeredMs === 90)), new Set([true]));
  assert.deepEqual(withLookedThrough(many, soughtMessage({ channel: direct("M"), name: null }, 2), 90), many, "another version's look says nothing of these");
  assert.ok(toldOf(many).every((line) => !("look" in line)));
});
