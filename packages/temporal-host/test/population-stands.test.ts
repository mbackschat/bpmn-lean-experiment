/**
 * What an ingress says of itself when an operator asks and no command waits
 * ([lifecycle](../../../docs/TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#the-engines-own-workflows-that-stand)): the compiled
 * Workflows, Activities and clients run on the stand-in for Temporal, whose Queries of a broken chain fail at once.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { PopulationStandCause, type PopulationStand } from "@bpmn-lean/temporal-host/host";

import { startedBy } from "./fixtures/boundary-sequence.ts";
import { config, hosted, ingressId, withInstance } from "./fixtures/standing-host.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { deploymentWorkflowId, keyShardWorkflowId, registryShardWorkflowId } = await load("population-address") as typeof import("../src/population-address.ts");
const { PopulationClient } = await load("client") as typeof import("../src/client.ts");
const { keyShardOf } = await load("population-keys") as typeof import("../src/population-keys.ts");

const minute = 60_000;
type Host = Awaited<ReturnType<typeof hosted>>;
const stands = ({ settled, calling, population }: Host): Promise<readonly PopulationStand[]> => settled(calling(async () => (await population.standing()).stands));
const passes = async ({ temporal }: Host, minutes: number): Promise<void> => {
  const until = temporal.now + minutes * minute;
  await temporal.settle(() => temporal.now >= until, { limit: 50_000 });
};

test("an ingress that has nothing to do stands for nothing, however long, and the question leaves no Event", async () => {
  const host = await withInstance();
  await passes(host, 60);
  const events = host.run().info.historyLength;
  assert.deepEqual(await stands(host), []);
  assert.equal(host.run().info.historyLength, events);
});

test("an ingress tells how many instances wait and for how many addresses, against what it takes of each", async () => {
  const { settled, calling, population } = await withInstance();
  const { unanswered: { sinceMs, messages }, ...told } = await settled(calling(() => population.standing()));
  assert.deepEqual([typeof sinceMs, messages], ["number", []]);
  assert.deepEqual(told, { stands: [], notices: { cut: [], failed: [] },
    waiting: { instances: { held: 1, limit: 8_192 }, addresses: { held: 1, limit: 65_536 } } });
});

test("an ingress one of whose calls fails for good says so at once, and no more once it succeeds", async () => {
  const host = await withInstance();
  host.breaks("askReceivers");
  host.publishing("m1");
  await host.failed(1);
  assert.deepEqual(await stands(host), [{ cause: PopulationStandCause.ActionFailed, sinceMs: null }]);
  host.mends();
  await host.temporal.settle();
  assert.deepEqual(await stands(host), []);
});

test("an ingress that lost a shard says so at once", async () => {
  const host = await withInstance();
  host.temporal.terminate(registryShardWorkflowId("P", 0));
  host.publishing("m1");
  await passes(host, 1);
  assert.deepEqual(await stands(host), [{ cause: PopulationStandCause.ShardLost, sinceMs: null }]);
});

test("an ingress that lost a shard while another call fails for good tells both, and its step once that takes too long", async () => {
  const host = await withInstance();
  const shard = registryShardWorkflowId("P", 0);
  host.temporal.breaks(shard);
  const began = host.temporal.now;
  host.publishing("m1");
  host.breaks("registerAtShard");
  host.starting("Two");
  await host.failed(1);
  host.temporal.terminate(shard);
  await passes(host, 2);
  const both = [{ cause: PopulationStandCause.ShardLost, sinceMs: null }, { cause: PopulationStandCause.ActionFailed, sinceMs: null }];
  assert.deepEqual(await stands(host), both);
  await passes(host, 15);
  const [step, ...codes] = [...await stands(host)].reverse();
  assert.deepEqual([step?.cause, codes.reverse()], [PopulationStandCause.StepWaits, both], "and since when the Message waits");
  assert.ok(step!.sinceMs! < began + minute, String(step?.sinceMs));
});

test("a step that waits for a shard nobody can replay is told after fifteen minutes, with its beginning", async () => {
  const host = await withInstance();
  host.temporal.breaks(registryShardWorkflowId("P", 0));
  const began = host.temporal.now;
  host.publishing("m1");
  await passes(host, 14);
  assert.deepEqual(await stands(host), []);
  await passes(host, 2);
  const [stand, ...others] = await stands(host);
  assert.deepEqual([stand?.cause, others], [PopulationStandCause.StepWaits, []]);
  assert.ok(host.lastFailure().startsWith(`askReceivers: ${registryShardWorkflowId("P", 0)} did not answer: `), host.lastFailure());
  assert.ok(stand!.sinceMs! >= began && stand!.sinceMs! < began + minute, String(stand?.sinceMs));
  host.temporal.mends(registryShardWorkflowId("P", 0));
  await host.temporal.settle();
  assert.deepEqual(await stands(host), []);
});

test("a Message that waits for a deployment nobody can replay is told, and starts its instance once somebody can", async () => {
  const host = await hosted();
  assert.ok("deploymentId" in await host.settled(host.deploying("started", await startedBy("message", "N")), true));
  const deployment = deploymentWorkflowId("P", 1);
  host.temporal.breaks(deployment);
  host.publishing("m1", "N");
  await passes(host, 16);
  assert.deepEqual((await stands(host)).map(({ cause }) => cause), [PopulationStandCause.StepWaits]);
  assert.ok(host.lastFailure().startsWith(`askReceivers: ${deployment} did not answer: `), host.lastFailure());
  host.temporal.mends(deployment);
  await host.temporal.settle();
  const told = await host.settled(host.calling(() => host.population.result("m1")));
  const { kind, entries } = (told.kind === "settled" ? told.answer.resolution : assert.fail(told.kind)) as { readonly kind: string; readonly entries: readonly { readonly kind: string; readonly deploymentId: number }[] };
  assert.deepEqual([kind, entries.map((entry) => [entry.kind, entry.deploymentId])], ["fanOut", [["started", 1]]]);
});

test("a deployment that waits for a key shard nobody can replay is told, though no command waits for it", async () => {
  const host = await withInstance();
  const shard = keyShardWorkflowId("P", keyShardOf("request", "first"));
  host.temporal.breaks(shard);
  const began = host.temporal.now;
  host.deploying("first");
  await passes(host, 16);
  const [stand, ...others] = await stands(host);
  assert.deepEqual([stand?.cause, others], [PopulationStandCause.DeploymentWaits, []]);
  assert.ok(host.lastFailure().endsWith(`: the Worker cannot run the chain`) && host.lastFailure().includes(`: ${shard} did not answer: `), host.lastFailure());
  assert.ok(stand!.sinceMs! >= began && stand!.sinceMs! < began + minute, String(stand?.sinceMs));
  host.temporal.mends(shard);
  await passes(host, 16);
  assert.deepEqual(await stands(host), []);
});

test("a population whose ingress ended, or that nobody created, is told as gone, and an ingress that cannot be asked fails the question", async () => {
  const host = await withInstance();
  host.temporal.breaks(ingressId);
  await assert.rejects(stands(host));
  host.temporal.mends(ingressId);
  host.temporal.terminate(ingressId);
  const gone = [{ cause: PopulationStandCause.Gone, sinceMs: null }];
  assert.deepEqual(await stands(host), gone);
  const { calling, settled, temporal } = host;
  assert.deepEqual(await settled(calling(() => new PopulationClient(temporal.client(), "never created", config).standing())), { stands: gone, waiting: null, notices: { cut: [], failed: [] }, unanswered: { sinceMs: null, messages: [] } });
});
