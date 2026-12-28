/**
 * What an ingress says of itself when an operator asks and no command waits
 * ([lifecycle](../../../docs/TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#the-engines-own-workflows-that-stand)): the compiled
 * Workflows, Activities and clients run on the stand-in for Temporal, whose Queries of a broken chain fail at once.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { PopulationStandCause, type PopulationStand } from "@bpmn-lean/temporal-host/host";

import { hosted, ingressId, withInstance } from "./fixtures/standing-host.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { keyShardWorkflowId, registryShardWorkflowId } = await load("population-address") as typeof import("../src/population-address.ts");
const { keyShardOf } = await load("population-keys") as typeof import("../src/population-keys.ts");

const minute = 60_000;
type Host = Awaited<ReturnType<typeof hosted>>;
const stands = ({ settled, calling, population }: Host): Promise<readonly PopulationStand[]> => settled(calling(() => population.standing()));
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
  assert.ok(stand!.sinceMs! >= began && stand!.sinceMs! < began + minute, String(stand?.sinceMs));
  host.temporal.mends(registryShardWorkflowId("P", 0));
  await host.temporal.settle();
  assert.deepEqual(await stands(host), []);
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
  assert.deepEqual(await stands(host), [{ cause: PopulationStandCause.Gone, sinceMs: null }]);
});
