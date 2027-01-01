/** A search of the shared store over rows as PostgreSQL would give them, of which some are damaged. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import { PostgresqlInstanceSearchRepository, PostgresqlProcessInstanceRepository, ProcessInstanceSearchService } from "@bpmn-lean/platform-operate";

import { mistake } from "../../../contracts/test/support/mistaken-decoder.ts";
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
  const [passedOver, damage]: [unknown[], string] = [[], "ProcessInstanceStoredValueError"];
  const found = await repository.search({ limit: 10 }, ({ ordinal, processInstanceId, cause }) => { passedOver.push([ordinal, processInstanceId, (cause as Error).name]); });
  assert.deepEqual(found.map(({ instance: { processInstanceId } }) => processInstanceId), ["sound", "last"]);
  assert.deepEqual(passedOver, [[4, "cut", damage], [3, "another", damage], [2, "release", damage]]);
  await assert.rejects(repository.search({ limit: 10 }));
});

test("a page of the shared store counts its damaged instances, and the look for exactly one of them fails", async () => {
  const reported: unknown[] = [];
  const service = new ProcessInstanceSearchService(repository, ({ diagnosis, processInstanceId }) => { reported.push([diagnosis, processInstanceId]); }, { startersOf: async () => new Map() });
  const page = await service.searchProcessInstances({});
  assert.deepEqual([page.instances.length, page.unnamed, reported], [2, 3, ["cut", "another", "release"].map((id) => [FailureDiagnosis.InstanceRecordDamaged, id])]);
  await assert.rejects(service.searchProcessInstances({ processInstanceId: "cut" }));
});

test("a mistake in the program passes over its instance alone and is not told as damage, and fails the look for exactly this one", async () => {
  const mistaken = new PostgresqlProcessInstanceRepository({ query: async () => ({ rows: [row(2, "b"), Object.defineProperty(row(1, "a"), "source_sha256", { get: () => { throw mistake; } })] }) } as never);
  const reported: unknown[] = [];
  const service = new ProcessInstanceSearchService(mistaken, ({ diagnosis, processInstanceId, cause }) => { reported.push([diagnosis, processInstanceId, cause]); }, { startersOf: async () => new Map() });
  const { instances, unnamed } = await service.searchProcessInstances({});
  assert.deepEqual([instances.map(({ processInstanceId }) => processInstanceId), unnamed, reported], [["b"], 1, [[FailureDiagnosis.RecordNotUnderstood, "a", mistake]]]);
  await assert.rejects(service.searchProcessInstances({ processInstanceId: "a" }), mistake);
});

test("the recovery passes over a found instance at whose row the program makes a mistake, tells it as such and leaves it due", async () => {
  const found = (id: string) => ({ process_instance_id: Buffer.from(id), start_state: "committed", definition_json: null, deployment_id: null, begun: false });
  const hit = Object.defineProperty(found("hit"), "definition_json", { get: () => { throw mistake; } });
  const search = new PostgresqlInstanceSearchRepository({ query: async () => ({ rows: [found("first"), hit, found("last")] }) } as never);
  const passedOver: unknown[] = [];
  const due = await search.due(1, 10, ({ diagnosis, processInstanceId, cause }) => { passedOver.push([diagnosis, processInstanceId, cause]); });
  assert.deepEqual([due.map(({ processInstanceId }) => processInstanceId), passedOver], [["first", "last"], [[FailureDiagnosis.RecordNotUnderstood, "hit", mistake]]]);
});

test("the notice of instances without a record goes on without a version or a deployment whose row cannot be read, and tells each", async () => {
  const definition = { ref: { definitionKey: "Order_Process", version: 4, sha256: "5f".repeat(32) }, profile: "cibseven-2.2.0", sourceOverlay: null };
  const answers = [
    [{ first_unasked_at_epoch_ms: null, unasked: "0", undecided: "0", taken_up: "0" }],
    [{ definition_json: JSON.stringify(definition), instances: "2" }, { definition_json: "{", instances: "1" }, { definition_json: JSON.stringify({ ...definition, ref: { ...definition.ref, version: 5 } }), instances: "3" }],
    [{ deployment_id: "7", process_id: "", source_sha256: null, instances: "1" }, { deployment_id: "8", process_id: null, source_sha256: null, instances: "4" }],
  ];
  const search = () => {
    const left = [...answers];
    return new PostgresqlInstanceSearchRepository({ query: async () => ({ rows: left.shift() }) } as never);
  };
  const passedOver: FailureDiagnosis[] = [];
  const { versions, deployments } = await search().tell(0, 10, ({ diagnosis }) => { passedOver.push(diagnosis); });
  assert.deepEqual([versions.map(({ definition: { ref }, instances }) => [ref.version, instances]), deployments], [[[4, 2], [5, 3]], [{ deploymentId: 8, source: null, instances: 4 }]]);
  assert.deepEqual(passedOver, [FailureDiagnosis.InstanceSearchDamaged, FailureDiagnosis.InstanceSearchDamaged]);
  await assert.rejects(search().tell(0, 10));
});

test("a row whose key is no text is told by its bytes", async () => {
  const damaged = new PostgresqlProcessInstanceRepository({ query: async () => ({ rows: [row(1, "a", { process_instance_id: Buffer.from([0xff, 0x01]) })] }) } as never);
  const passedOver: string[] = [];
  assert.deepEqual(await damaged.search({ limit: 10 }, ({ processInstanceId }) => { passedOver.push(processInstanceId); }), []);
  assert.deepEqual(passedOver, ["bytes ff01"]);
});
