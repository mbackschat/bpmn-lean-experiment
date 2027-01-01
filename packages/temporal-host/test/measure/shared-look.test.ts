/** The shared look of the trial without a server: whom it finds, and when it does not use what it kept. */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { PopulationActivities, ScanRequest } from "../../src/population-contract.ts";
import type { JsonValue } from "../../src/port.ts";
import { settlement } from "../fixtures/settlement.ts";
import { SharedLook, Way } from "../fixtures/shared-look.ts";
import { isListed, listing } from "../fixtures/shared-look-port.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../../dist/${module}.js`, import.meta.url).href);
const { admittingPort: kernelPort } = await load("admitting-port") as typeof import("../../src/admitting-port.ts");
const { populationPort } = await load("population-port") as typeof import("../../src/population-port.ts");
const { packMessageScan, unpackScanAnswer } = await load("population-scan") as typeof import("../../src/population-scan.ts");
const { addressKey } = await load("population-address") as typeof import("../../src/population-address.ts");

const model = await settlement("");
const program = kernelPort.decodeProgram(model.program);
assert.equal(kernelPort.admit(program), null);
const port = listing(populationPort);

const stepped = (state: Parameters<typeof kernelPort.step>[1], stimulus: JsonValue) => {
  const made = kernelPort.step(program, state, kernelPort.decodeStimulus({ ...(stimulus as object), at: 1 }).input);
  assert.ok(made.committed, JSON.stringify(made));
  return made.state;
};
const waiting = (id: string, key: string) =>
  stepped(null, { kind: "start", commandId: `start-${id}`, instanceId: id, variables: model.variables(key) });
const decoded = (id: string, key: string) => populationPort.decodeCommand("publish", model.publication(id, 1, key));
const publicationOf = (id: string, key: string) => populationPort.publication(decoded(id, key).command) as { readonly [member: string]: JsonValue };

/** Instances by Workflow ID, and a look that reads them two a page; `asked` counts its questions, `again` those put to single instances. */
function world(keys: Readonly<Record<string, string>>) {
  const states = new Map(Object.entries(keys).map(([id, key]) => [id, waiting(id, key)]));
  const counts = { asked: 0, again: 0 };
  let nowMs = 0;
  const view = decoded("x", "x").view;
  assert.ok(view.kind === "publish" && view.channel !== null);
  const { channel } = view;
  const answered = (id: string, publication: JsonValue) => packMessageScan(port.messageReceivers(program, states.get(id)!, publication));
  const activities = {
    askReceivers: async ({ action, from }: ScanRequest) => {
      assert.ok(action.kind === "scanMessage");
      const ids = [...states.keys()].sort();
      const start = from === null ? 0 : ids.indexOf(from.after!) + 1;
      const page = ids.slice(start, start + 2);
      counts.asked += page.length;
      nowMs += 10;
      const chains = page.map((workflowId) => ({ workflowId, scan: answered(workflowId, action.publication) }))
        .filter(({ scan }) => scan.kind === "refused" || scan.receivers.count > 0);
      return { answer: { kind: "messageScan", chains }, next: start + 2 < ids.length ? { shard: 0, after: page.at(-1)!, deployment: 0 } : null };
    },
    deliverInOrder: async () => ({}),
    registerAtShard: async () => ({}),
  } as unknown as PopulationActivities;
  const look = new SharedLook();
  const served = look.around(activities, { again: () => false, now: () => nowMs,
    ask: async (id, publication) => {
      counts.again += 1;
      assert.ok(!isListed(publication));
      return states.has(id) ? answered(id, publication) : null;
    } });
  /** The instances that the look for this Message finds, as the ingress reads them, page after page. */
  const found = async (id: string, key: string): Promise<readonly string[]> => {
    const ids: string[] = [];
    let from: ScanRequest["from"] = null;
    do {
      const page = await served.askReceivers({ population: "P", openShards: "", from,
        action: { kind: "scanMessage", lookup: { kind: "message", name: null, channel, deployments: [1] }, publication: publicationOf(id, key) } } as unknown as ScanRequest);
      assert.ok("answer" in page);
      const answer = unpackScanAnswer(page.answer);
      assert.ok(answer.kind === "messageScan");
      for (const chain of answer.chains) {
        assert.ok(chain.scan.kind === "receivers");
        assert.equal(chain.scan.receivers.length, 1);
        ids.push(chain.workflowId);
      }
      from = page.next;
    } while (from !== null);
    return ids;
  };
  return { look, states, counts, found, sent: (id: string, key: string) => look.line.set(id, { publication: publicationOf(id, key), sentMs: nowMs - 1 }),
    wait: (ms: number) => { nowMs += ms; },
    delivered: (workflowId: string) => served.deliverInOrder({ workflowId } as never),
    registered: (workflowId: string, waits: boolean) => served.registerAtShard({ registration: { workflowId,
      addresses: waits ? [addressKey({ message: { channel } })] : [] } } as never) };
}
const keys = { a: "A", b: "B", c: "C", d: "D", e: "E" };
const ways = ({ ways: told }: SharedLook) => told.map(({ way, messages, because }) => [way, messages, because]);

test("one look serves the Messages in the line, each with its own instance", async () => {
  const { look, found, sent, counts } = world(keys);
  look.atMost = 32;
  for (const [index, key] of ["C", "A", "E"].entries()) sent(`m${String(index)}`, key);
  assert.deepEqual(await found("m0", "C"), ["c"]);
  assert.equal(counts.asked, 5);
  assert.deepEqual(await found("m1", "A"), ["a"]);
  assert.deepEqual(await found("m2", "E"), ["e"]);
  assert.deepEqual([counts.asked, counts.again], [5, 2]);
  assert.deepEqual(ways(look), [[Way.Look, 3, "no look took it along"], [Way.Kept, 1, undefined], [Way.Kept, 1, undefined]]);
  assert.equal(look.line.size, 0);
});

test("a look takes at most the number given, and none that is sent after it began", async () => {
  const { look, found, sent, wait } = world(keys);
  look.atMost = 2;
  for (const [index, key] of ["C", "A", "E"].entries()) sent(`m${String(index)}`, key);
  await found("m0", "C");
  assert.deepEqual(look.ways.map(({ messages }) => messages), [2]);
  look.line.clear();
  look.atMost = 32;
  look.line.set("later", { publication: publicationOf("later", "B"), sentMs: Number.MAX_SAFE_INTEGER });
  wait(1);
  await found("m3", "C");
  assert.deepEqual(look.ways.map(({ messages }) => messages), [2, 1]);
});

test("who took a delivery or registered since is asked again, and what was kept is not used where not exactly one is left", async () => {
  const { look, found, sent, states, delivered, registered, counts } = world(keys);
  look.atMost = 32;
  for (const [id, key] of [["m0", "C"], ["m1", "A"], ["m2", "A"], ["m3", "B"], ["m4", "D"]] as const) sent(id, key);
  await found("m0", "C");
  assert.deepEqual(await found("m1", "A"), ["a"]);
  // `a` took m1 and ended, and another instance that waits for `B` came.
  await delivered("a");
  states.delete("a");
  await registered("a", false);
  assert.deepEqual(await found("m2", "A"), []);
  states.set("f", waiting("f", "B"));
  await registered("f", true);
  assert.deepEqual(await found("m3", "B"), ["b", "f"]);
  const { asked } = counts;
  assert.deepEqual(await found("m4", "D"), ["d"]);
  assert.equal(counts.asked, asked);
  assert.deepEqual(ways(look).map(([way, , because]) => [way, because]),
    [[Way.Look, "no look took it along"], [Way.Kept, undefined], [Way.Look, "nobody"], [Way.Look, "several"], [Way.Kept, undefined]]);
});

test("an instance whose key changed since is not taken, and what is older than the look took is not used", async () => {
  const { look, found, sent, states, wait } = world(keys);
  look.atMost = 32;
  for (const [id, key] of [["m0", "C"], ["m1", "A"], ["m2", "D"]] as const) sent(id, key);
  await found("m0", "C");
  states.set("a", stepped(states.get("a")!, model.input("a", 1, "Z")));
  assert.deepEqual(await found("m1", "A"), []);
  wait(1_000);
  assert.deepEqual(await found("m2", "D"), ["d"]);
  assert.deepEqual(look.ways.map(({ because }) => because), ["no look took it along", "nobody", "too old"]);
});

test("a look that took nobody along leaves what an earlier one kept", async () => {
  const { look, found, sent } = world(keys);
  look.atMost = 32;
  sent("m0", "C");
  sent("m1", "A");
  await found("m0", "C");
  assert.deepEqual(await found("m9", "E"), ["e"]);
  assert.deepEqual(await found("m1", "A"), ["a"]);
  // `m9` was not in the line, and its look took `m1` along again.
  assert.deepEqual(ways(look).map(([way, messages]) => [way, messages]), [[Way.Look, 2], [Way.Look, 2], [Way.Kept, 1]]);
});

test("without a number it looks as the engine does", async () => {
  const { look, found, sent, counts } = world(keys);
  sent("m0", "C");
  sent("m1", "A");
  assert.deepEqual(await found("m0", "C"), ["c"]);
  assert.deepEqual(await found("m1", "A"), ["a"]);
  assert.deepEqual([counts.asked, counts.again, look.ways.length], [10, 0, 0]);
});
