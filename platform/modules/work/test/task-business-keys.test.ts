import assert from "node:assert/strict";
import { test } from "node:test";

import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import type { PublicWorkTask, WorkTaskSnapshot } from "@bpmn-lean/platform-contracts";
import { TaskBusinessKeys } from "@bpmn-lean/platform-work";
import type { BusinessKeyReader } from "@bpmn-lean/platform-work";

type Key = Awaited<ReturnType<BusinessKeyReader["readBusinessKeys"]>>["keys"][number];

const task = (hosting: string, own = hosting) =>
  ({ task: { id: { processInstanceId: own, elementId: "Review", activation: 1 } }, hostingInstance: { processInstanceId: hosting, definition: { processId: "Order" } } }) as unknown as PublicWorkTask;
const key = (hostingProcessInstanceId: string, processInstanceId: string, processId: string, businessKey: string): Key =>
  ({ hostingProcessInstanceId, processInstanceId, processId, businessKey });

function store(...keys: Key[]) {
  const state = { keys, damaged: 0, isAway: false, asked: [] as string[][], reported: [] as DiagnosedFailure[] };
  const reader: BusinessKeyReader = {
    readBusinessKeys: async (instances) => {
      state.asked.push(instances.map(({ hostingProcessInstanceId, processInstanceId }) => `${hostingProcessInstanceId}/${processInstanceId}`));
      if (state.isAway) throw new Error("the store is away");
      return { damaged: state.damaged, keys: state.keys.filter((stored) => instances.some((asked) =>
        asked.hostingProcessInstanceId === stored.hostingProcessInstanceId && asked.processInstanceId === stored.processInstanceId)) };
    },
  };
  const taskKeys = new TaskBusinessKeys({ reader, callersWithin: () => assert.fail("a row names only its own key and the original one"), reportFailure: (failure) => { state.reported.push(failure); } });
  const look = async (...tasks: PublicWorkTask[]) => (await taskKeys.addTo({ tasks } as WorkTaskSnapshot)).tasks.map(({ businessKeys }) => businessKeys);
  return { state, look, taskKeys };
}

test("a task names its own process's key and that of the original one, and leaves out what there is not", async () => {
  const { state, look } = store(
    key("order", "order", "Order", "4711"), key("order", "credit", "Check credit", "K-88"),
    key("keyless", "called", "Check credit", "K-89"), key("other", "credit", "Another", "4711"));
  const order = { processId: "Order", businessKey: "4711" };
  assert.deepEqual(await look(task("order"), task("order", "credit"), task("order", "deeper"), task("keyless", "called"), task("keyless")), [
    { thisProcess: order },
    { thisProcess: { processId: "Check credit", businessKey: "K-88" }, originalProcess: order },
    { originalProcess: order },
    { thisProcess: { processId: "Check credit", businessKey: "K-89" } },
    undefined,
  ]);
  assert.deepEqual(state.asked, [["order/order", "order/credit", "order/deeper", "keyless/called", "keyless/keyless"]], "each instance once");
});

test("a list without tasks asks for no key, and a computed key of any length is cut", async () => {
  const { state, look } = store(key("a", "a", "P", "\u{1F680}".repeat(256)));
  assert.deepEqual(await look(), []);
  assert.deepEqual(state.asked, []);
  assert.equal((await look(task("a")))[0]?.thisProcess?.businessKey, `${"\u{1F680}".repeat(255)}…`);
});

test("keys that cannot be read take no task from the list, and each outage and the damage are told once, without a key", async () => {
  const { state, look } = store(key("a", "a", "P", "4711"));
  state.isAway = true;
  assert.deepEqual([await look(task("a")), await look(task("a"))], [[undefined], [undefined]]);
  assert.equal(state.reported.length, 1);
  Object.assign(state, { isAway: false, damaged: 1 });
  assert.equal((await look(task("a"), task("b")))[0]?.thisProcess?.businessKey, "4711");
  state.damaged = 0;
  await look(task("a"));
  state.damaged = 1;
  await look(task("b"));
  assert.equal(state.reported.length, 2);
  state.isAway = true;
  await look(task("a"));
  assert.deepEqual(state.reported.map(({ diagnosis }) => diagnosis), Array(3).fill(FailureDiagnosis.BusinessKeysUnreadable));
  assert.equal(state.reported.some(({ message }) => message.includes("4711")), false);
});
