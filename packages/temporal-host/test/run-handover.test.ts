/**
 * What reaches a Run of a process chain before its first Workflow Task. The SDK buffers such an Update and hands it to
 * its handler the moment that is installed (`@temporalio/workflow` 1.27.0 `internals.ts`), so what a handler reads must
 * hold by then: a delivery is judged by the state the chain carried, and one that meets a start waits for its verdict.
 * The compiled Workflow runs on the real kernel over the stand-in for Temporal (`temporal-stand-in.ts`).
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { Told } from "../src/population-contract.ts";
import type { JsonValue, ReachOutcome } from "../src/port.ts";
import type { RunProcessArgs } from "../src/protocol.ts";
import { boundarySequence, boundarySequenceThrowing } from "./fixtures/boundary-sequence.ts";
import { TemporalStandIn, inOrder } from "./temporal-stand-in.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { createRunProcess } = await load("workflow-host") as typeof import("../src/workflow-host.ts");
const { kernelPort } = await load("kernel-port") as typeof import("../src/kernel-port.ts");
const { populationPort } = await load("population-port") as typeof import("../src/population-port.ts");

type Continued = Extract<RunProcessArgs, { readonly kind: "continue" }>;
const startOf = (program: JsonValue, variables: readonly JsonValue[] = []): RunProcessArgs => ({
  kind: "start", program, population: { population: "P", deploymentId: 1 },
  config: { scheduling: "external", effectStartToCloseMs: 60_000, historyEventBudget: null },
  start: { kind: "start", commandId: "start", instanceId: "I", at: 1, variables },
} as unknown as RunProcessArgs);
const completing = (elementId: string): JsonValue => ({ kind: "command", commandId: `complete-${elementId}`, at: 1,
  occurrence: { processInstanceId: "I", elementId, activation: 1 }, action: { kind: "completeUserTask", values: [] } });

/** The chain of `args`; an Update sent with `early` is there before the first task of the Run it reaches. */
function chain(args: RunProcessArgs) {
  const told = { suggests: false };
  const temporal = new TemporalStandIn({
    workflows: { runProcess: createRunProcess(kernelPort, populationPort) },
    activities: { registerPopulation: async () => ({ kind: "current" }), emitPopulation: async () => ({ kind: "deferred", run: "X" }) },
    scheduler: { ...inOrder, suggests: () => told.suggests, pick: (moves) => {
      const update = moves.findIndex(({ label }) => label.startsWith("populationDeliver"));
      return update === -1 ? inOrder.pick(moves) : update;
    } },
  });
  temporal.begin("runProcess", { workflowId: "W", args: [args] }, null);
  const quiet = async (): Promise<void> => { await temporal.settle(undefined, { patient: false }); };
  return {
    temporal, told, quiet,
    update: async (name: string, given: JsonValue): Promise<unknown> => {
      let answer: unknown = null;
      void temporal.as("a client", () => temporal.client().workflow.getHandle("W").executeUpdate(name, { args: [given] }))
        .then((value) => { answer = value; }, (error: unknown) => { answer = error; });
      await quiet();
      return answer;
    },
    status: (): string => (JSON.parse((temporal.peek("W", "hostView", 0) as { readonly text: string }).text) as
      { readonly view: { readonly status: string } | null }).view?.status ?? "none",
    waits: (): readonly string[] => (JSON.parse((temporal.peek("W", "hostView", 0) as { readonly text: string }).text) as
      { readonly view: { readonly openWaits: readonly { readonly id: { readonly elementId: string } }[] } }).view.openWaits.map(({ id }) => id.elementId),
  };
}

/** The second Run's argument of an instance of `program`, once `before` were sent to the first. */
async function carriedOver(program: JsonValue, ...before: readonly (readonly [string, JsonValue])[]): Promise<Continued> {
  const first = chain(startOf(program));
  await first.quiet();
  for (const [name, given] of before) await first.update(name, given);
  first.told.suggests = true;
  await first.update("settle", null);
  assert.equal(first.temporal.run("W")!.ordinal, 2);
  return first.temporal.run("W")!.args as Continued;
}

/** The delivery of the Message `M` to the one wait for it in the state `args` carries. */
function deliveryTo({ program: wire, state }: Continued): { readonly deliveryId: string; readonly delivery: JsonValue } {
  const program = kernelPort.decodeProgram(wire);
  const { command } = populationPort.decodeCommand("publish", { kind: "publish", commandId: "m", address: { name: "M" }, criteria: [], variables: [], mode: "any" });
  const found = populationPort.messageReceivers(program, kernelPort.decodeState(program, state), populationPort.publication(command));
  assert.ok(found.kind === "receivers" && found.receivers.length === 1);
  return { deliveryId: "m#1", delivery: populationPort.messageDelivery(command, ...found.receivers[0]!) as JsonValue };
}

test("a Message reaches a registered wait of a continued Run alike, before the Run's first task and after it", async () => {
  const args = await carriedOver(await boundarySequence("message", true, ["B", ["M"]]));
  assert.equal((args.carry.registeredAddresses as readonly unknown[]).length, 1, "the ingress finds the wait in the registry");
  for (const early of [false, true]) {
    const run = chain(args);
    if (!early) await run.quiet();
    const { outcome } = await run.update("populationDeliver", deliveryTo(args)) as Told<ReachOutcome>;
    assert.deepEqual([outcome.kind, run.waits()], ["committed", ["OnBM"]], early ? "before" : "after");
  }
});

test("before a continued Run's first task a delivery it answered gets that answer, and one to an ended instance finds it gone", async () => {
  const program = await boundarySequence("message", true, ["B", ["M"]]);
  const delivery = deliveryTo(await carriedOver(program));
  const answered = await carriedOver(program, ["populationDeliver", delivery]);
  const known = answered.carry.deliveries[0]?.[1];
  assert.equal(known?.kind, "committed");
  assert.deepEqual(await chain(answered).update("populationDeliver", delivery), { outcome: known, handOver: null });

  const throwing = await boundarySequenceThrowing("Z", ["B", ["M"]]);
  const missed = deliveryTo(await carriedOver(throwing));
  const over = chain(await carriedOver(throwing, ["command", completing("B")]));
  assert.deepEqual(await over.update("populationDeliver", missed), { outcome: { kind: "skipped" }, handOver: null });
  assert.equal(over.status(), "completed");
});

test("a delivery that is there before a start waits for its verdict: it reaches the instance, or finds none", async () => {
  const program = await boundarySequence("message", true, ["B", ["M"]]);
  const delivery = deliveryTo(await carriedOver(program));
  const started = chain(startOf(program));
  assert.equal((await started.update("populationDeliver", delivery) as Told<ReachOutcome>).outcome.kind, "committed");
  assert.deepEqual(started.waits(), ["OnBM"]);
  const refused = chain(startOf(program, [{ name: "x", value: { kind: "integer", value: "7" } }]));
  assert.deepEqual(await refused.update("populationDeliver", delivery), { outcome: { kind: "skipped" }, handOver: null });
  assert.equal((refused.temporal.run("W")!.closed as { readonly value: { readonly kind: string } }).value.kind, "notStarted");
});
