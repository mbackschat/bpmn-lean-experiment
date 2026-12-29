/**
 * Which population a Temporal server holds, told without a Worker (`population-sighting.ts`): the compiled clients and the
 * ingress run on the stand-in for Temporal, whose service throws the server's own errors.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { PopulationSightingKind } from "@bpmn-lean/temporal-host/host";

import { config, hosted, ingressId } from "./fixtures/standing-host.ts";
import { detailOf } from "./temporal-stand-in.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { PopulationClient, ProcessClient } = await load("client") as typeof import("../src/client.ts");

type Host = Awaited<ReturnType<typeof hosted>>;
const sight = ({ settled, calling, population }: Host) => settled(calling(() => population.sighting()));
const grpcNotFound = 5;

test("a running ingress is told by its first Run, and by how far it came", async () => {
  const host = await hosted();
  const begun = host.run();
  assert.deepEqual(await sight(host), { kind: PopulationSightingKind.Running, firstRunId: begun.info.runId, runStartedMs: begun.startedMs, historyLength: begun.info.historyLength });
  begun.info.continueAsNewSuggested = true;
  host.publishing("m1");
  await host.temporal.settle(() => host.run().info.runId !== begun.info.runId, { limit: 5_000 });
  const next = host.run();
  assert.notEqual(next.info.runId, begun.info.runId);
  const { firstRunId, runStartedMs } = await sight(host) as Extract<Awaited<ReturnType<typeof sight>>, { kind: "running" }>;
  assert.deepEqual([firstRunId, runStartedMs], [begun.info.runId, next.startedMs], "the first Run stays, and the present one began later");
});

test("the question reaches no Worker and leaves no Event", async () => {
  const host = await hosted();
  host.temporal.breaks(ingressId);
  const events = host.run().info.historyLength;
  assert.equal((await sight(host)).kind, PopulationSightingKind.Running);
  assert.equal(host.run().info.historyLength, events);
});

test("an ingress that ended is told apart from one that was never there", async () => {
  const host = await hosted();
  host.temporal.terminate(ingressId);
  assert.deepEqual(await sight(host), { kind: PopulationSightingKind.Ended });
  assert.deepEqual(await host.settled(host.calling(() => new PopulationClient(host.temporal.client(), "never created", config).sighting())),
    { kind: PopulationSightingKind.Absent });
});

test("only the server's own word tells an absence, for a Namespace as for a Workflow; a bare not-found is no answer", async () => {
  const host = await hosted();
  const asked = () => host.settled(host.calling(() => new PopulationClient(host.temporal.client(), "never created", config).sighting()));
  host.temporal.says([detailOf(grpcNotFound, "NamespaceNotFoundFailure", new Uint8Array())]);
  assert.deepEqual(await asked(), { kind: PopulationSightingKind.Absent });
  for (const details of [[], [detailOf(grpcNotFound, "PermissionDeniedFailure", new Uint8Array())]]) {
    host.temporal.says(details);
    await assert.rejects(asked(), /workflow not found/u);
  }
});

test("a chain is gone only by the server's own word too, and a bare not-found is thrown", async () => {
  const host = await hosted();
  const asked = (workflowId: string) => host.settled(host.calling(() => new ProcessClient(host.temporal.client(), "queue").describe(workflowId)));
  assert.equal(await asked("never created"), null);
  for (const details of [[], [detailOf(grpcNotFound, "PermissionDeniedFailure", new Uint8Array())], [detailOf(grpcNotFound, "NamespaceNotFoundFailure", new Uint8Array())]]) {
    host.temporal.says(details);
    await assert.rejects(asked("never created"), /workflow not found/u);
  }
  assert.equal((await asked(ingressId))?.workflowId, ingressId, "one that is there needs no second question");
});
