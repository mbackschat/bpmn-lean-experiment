/** A search of the shared store over rows as PostgreSQL would give them, of which some are damaged. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { PostgresqlProcessInstanceRepository, ProcessInstanceSearchService } from "@bpmn-lean/platform-operate";

import { processPublication } from "./support/process-instance-repository-contract.ts";

const row = (ordinal: number, id: string, over: object = {}) => {
  const { instance } = processPublication(id);
  return {
    ordinal, process_instance_id: Buffer.from(id), process_id: Buffer.from(instance.definition.processId), definition_version: 1,
    source_sha256: instance.definition.source.sha256, public_identity_json: JSON.stringify(instance), taken_up: false, released_at: null, ...over,
  };
};
const rows = [
  row(5, "sound"), row(4, "cut", { public_identity_json: '{"processInst' }), row(3, "another", { definition_version: 7 }),
  row(2, "release", { released_at: "[1" }), row(1, "last"),
];
const repository = new PostgresqlProcessInstanceRepository({ query: async () => ({ rows }) } as never);

test("a damaged row of the shared store is told to who can pass it over, and refuses the search of who cannot", async () => {
  const passedOver: unknown[] = [];
  const found = await repository.search({ limit: 10 }, ({ ordinal, processInstanceId, cause }) => { passedOver.push([ordinal, processInstanceId, cause instanceof Error]); });
  assert.deepEqual(found.map(({ instance: { processInstanceId } }) => processInstanceId), ["sound", "last"]);
  assert.deepEqual(passedOver, [[4, "cut", true], [3, "another", true], [2, "release", true]]);
  await assert.rejects(repository.search({ limit: 10 }));
});

test("a page of the shared store counts its damaged instances, and the look for exactly one of them fails", async () => {
  const reported: unknown[] = [];
  const service = new ProcessInstanceSearchService(repository, ({ processInstanceId }) => { reported.push(processInstanceId); });
  const page = await service.searchProcessInstances({});
  assert.deepEqual([page.instances.length, page.unnamed, reported], [2, 3, ["cut", "another", "release"]]);
  await assert.rejects(service.searchProcessInstances({ processInstanceId: "cut" }));
});

test("a mistake in the program passes over no instance, since it would make every record look damaged", async () => {
  const mistake = new RangeError("a mistake in a decoder");
  const mistaken = new PostgresqlProcessInstanceRepository({ query: async () => ({ rows: [Object.defineProperty(row(1, "a"), "source_sha256", { get: () => { throw mistake; } })] }) } as never);
  await assert.rejects(mistaken.search({ limit: 10 }, () => assert.fail("passed over")), mistake);
});

test("a row whose key is no text is told by its bytes", async () => {
  const damaged = new PostgresqlProcessInstanceRepository({ query: async () => ({ rows: [row(1, "a", { process_instance_id: Buffer.from([0xff, 0x01]) })] }) } as never);
  const passedOver: string[] = [];
  assert.deepEqual(await damaged.search({ limit: 10 }, ({ processInstanceId }) => { passedOver.push(processInstanceId); }), []);
  assert.deepEqual(passedOver, ["bytes ff01"]);
});
