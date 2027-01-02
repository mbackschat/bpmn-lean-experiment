/** What the three local stores hold of an instance that the search takes up, and that a crash between them loses nothing. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { ConfirmedProcessInstancePublicationService, SqliteConfirmedProcessInstanceRepository } from "@bpmn-lean/platform-definitions";
import { SqliteProcessInstanceRepository, takingUp } from "@bpmn-lean/platform-operate";
import type { InstanceToTakeUp } from "@bpmn-lean/platform-operate";
import { SqliteWorkRepository } from "@bpmn-lean/platform-work";

const intent = { protocol: "bpmn-kernel-direct-start", intentSha256: "4".repeat(64) };
const found = (processInstanceId: string, ended: boolean): InstanceToTakeUp => ({
  instance: { processInstanceId, definition: {
    processId: "Order_Process", version: 4, semanticProfile: "cibseven-2.2.0",
    source: { kind: "bpmnSource", id: "order.bpmn", sha256: "5f".repeat(32), byteLength: 12, declaredEncoding: "UTF-8", decodedAs: "UTF-8" },
    sourceOverlay: null, startCapabilities: { messageStarts: [], timerStarts: [] },
  } }, directIntent: intent, ended, startedByEngine: false,
});

function stores() {
  const starts = new SqliteConfirmedProcessInstanceRepository(":memory:");
  const operate = new SqliteProcessInstanceRepository(":memory:");
  const work = new SqliteWorkRepository(":memory:");
  const published = new ConfirmedProcessInstancePublicationService({
    reportFailure: (error) => { throw error; }, repository: starts, operate: { recordConfirmedProcessInstance: async (publication) => { await operate.recordConfirmed(publication); } }, work,
  });
  return {
    options: { operate, work, starts: published, locators: { canonicalLocator: (id: string) => `locator of ${id}` } },
    held: async (id: string) => [
      (await operate.getRegistration(id))?.observation ?? null, (await work.getProcessRegistration(id))?.observation ?? null,
      (await starts.get(id))?.state ?? null, (await operate.search({ limit: 10 })).filter(({ takenUp }) => takenUp).length,
    ],
    starter: async (id: string) => (await starts.get(id))?.starter,
    close: () => { for (const store of [starts, operate, work]) store.close(); },
  };
}

test("one that runs is open in both lists and one that ended is closed in both, and each is marked", async () => {
  for (const [ended, observations] of [[false, ["active", "indeterminate"]], [true, ["closed", "closed"]]] as const) {
    const { options, held, close } = stores();
    try {
      assert.equal(await takingUp(options)(found("lost", ended)), true);
      assert.deepEqual(await held("lost"), [...observations, "confirmed", 1]);
    } finally { close(); }
  }
});

test("one that the engine began by itself is recorded without the mark of a lost one, and by nobody twice", async () => {
  const { options, held, starter, close } = stores();
  try {
    for (const _ of [1, 2]) assert.equal(await takingUp(options)({ ...found("signalled", false), directIntent: null, startedByEngine: true }), true);
    assert.deepEqual(await held("signalled"), ["active", "indeterminate", "confirmed", 0]);
    assert.deepEqual(await starter("signalled"), { person: null });
    for (const [id, changed] of [["lost", { startedByEngine: false }], ["asked for", { startedByEngine: true }]] as const) {
      await takingUp(options)({ ...found(id, false), ...changed });
      assert.equal(await starter(id), undefined, `${id}: who began it is not known, which is not nobody`);
    }
  } finally { close(); }
});

test("a crash at any point leaves the instance without its record, so that the next round takes it up whole", async () => {
  const crash = async () => { throw new Error("crashed"); };
  type Options = ReturnType<typeof stores>["options"];
  const breaks: readonly ((whole: Options) => Partial<Parameters<typeof takingUp>[0]>)[] = [
    () => ({ operate: { takeUp: crash } }),
    () => ({ work: { recordConfirmedProcessInstance: crash, recordObservation: crash } }),
    ({ work }) => ({ work: { recordConfirmedProcessInstance: async (publication) => { await work.recordConfirmedProcessInstance(publication); }, recordObservation: crash } }),
    () => ({ starts: { takeUp: crash } }),
  ];
  for (const broken of breaks) {
    const { options, held, close } = stores();
    try {
      await assert.rejects(takingUp({ ...options, ...broken(options) })(found("lost", true)), /crashed/u);
      assert.equal((await held("lost"))[2], null, "the search still finds it");
      assert.equal(await takingUp(options)(found("lost", true)), true);
      assert.deepEqual(await held("lost"), ["closed", "closed", "confirmed", 1]);
    } finally { close(); }
  }
});

test("one whose address has an open start here is not recorded by the taking up", async () => {
  const { options, held, close } = stores();
  const repository = new SqliteConfirmedProcessInstanceRepository(":memory:");
  try {
    const { instance } = found("lost", false);
    await repository.reserveDirect({ instance, locator: "locator of lost", intent: { ...intent, intentSha256: "5".repeat(64) }, startCommandBytes: new TextEncoder().encode('{"initialVariables":[]}') });
    const starts = new ConfirmedProcessInstancePublicationService({ reportFailure: (error) => { throw error; }, repository, operate: { recordConfirmedProcessInstance: async () => undefined }, work: options.work });
    assert.equal(await takingUp({ ...options, starts })(found("lost", false)), false);
    assert.equal((await repository.get("lost"))?.state, "reserved");
    assert.deepEqual(await held("lost"), ["active", "indeterminate", null, 1]);
  } finally { close(); repository.close(); }
});
