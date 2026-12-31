/**
 * An instance `I` on the stand-in for Temporal whose server fires a Timer no sooner than a second after the last one, as the real one
 * does with a Timer that is due already (`due-steps.ts`). At the end each Run is replayed on its own history.
 */
import assert from "node:assert/strict";
import type { TestContext } from "node:test";

import type { HostConfig, HostSnapshot } from "../../src/host-contract.ts";
import type { JsonValue, OccurrenceId, WaitView } from "../../src/port.ts";
import { TemporalStandIn, inOrder } from "../temporal-stand-in.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../../dist/${module}.js`, import.meta.url).href);
const workflows = { ...await load("workflows") as object } as ConstructorParameters<typeof TemporalStandIn>[0]["workflows"];
const { ProcessClient } = await load("client") as typeof import("../../src/client.ts");
export const { kernelPort } = await load("kernel-port") as { kernelPort: { timerInput: (timer: OccurrenceId, deadlineMs: number, atMs: number) => unknown } };

const chain = "W";
const chainTask = `task ${chain}`;

/** `services` and `offers` say how long a service takes for its answer and the ingress for a Signal; past `budget` Events a Run goes on in the next. */
export async function onLateServer(context: TestContext, program: JsonValue, { services = 0, offers = 0, signals = false, budget = null as number | null } = {}) {
  const config = { scheduling: "durable", historyEventBudget: budget } as unknown as HostConfig;
  let away = false, rolling = false, calls = 0, thrown = 0;
  const wait = (ms: number, who: string): Promise<void> => ms === 0 ? Promise.resolve() : new Promise((done) => { temporal.after(ms, who, `${who} worked`, done); });
  const temporal: TemporalStandIn = new TemporalStandIn({ workflows, scheduler: { ...inOrder, suggests: ({ actor }) => rolling && actor === chainTask, pick: (open) => {
    const free = open.filter(({ actor }) => !away || actor !== chainTask);
    return free.length === 0 ? 0 : open.indexOf(free[inOrder.pick(free)]!);
  } }, activities: {
    executeEffect: async () => { calls += 1; await wait(services, "the service"); return { kind: "success", outputs: [] }; },
    registerPopulation: async () => ({ kind: "current" }),
    offerEmit: async ({ reference: { revision } }: { readonly reference: { readonly revision: number } }) => {
      thrown += 1;
      await wait(offers, "the ingress");
      temporal.after(1, "the ingress", "the ingress settles", () => { temporal.signal(temporal.run(chain)!, "emitSettled", [revision]); });
      return { kind: "accepted" };
    },
  } });
  const after = temporal.after.bind(temporal);
  let firedMs = Number.NEGATIVE_INFINITY;
  temporal.after = (ms, actor, label, make) => actor !== `timer of ${chain}` ? after(ms, actor, label, make)
    : after(Math.max(ms, firedMs + 1_001 - temporal.now), actor, label, () => { firedMs = temporal.now; make(); });
  /** Every firing the kernel judged: of what element, for what date and when. */
  const judged: (readonly [elementId: string, dateMs: number, atMs: number])[] = [];
  const { timerInput } = kernelPort;
  context.after(() => { kernelPort.timerInput = timerInput; });
  kernelPort.timerInput = (timer, deadlineMs, atMs) => {
    judged.push([timer.elementId, deadlineMs, Date.now()]);
    return timerInput(timer, deadlineMs, atMs);
  };
  temporal.begin("runProcess", { workflowId: chain, args: [{ kind: "start", program, config, population: signals ? { population: "P", deploymentId: 1 } : null,
    start: { kind: "start", commandId: "start", instanceId: "I", variables: [] } }] }, null);
  assert.ok(await temporal.settle(() => temporal.run(chain)!.tasked, { limit: 100 }));
  assert.equal(temporal.run(chain)!.status, "RUNNING", JSON.stringify(temporal.run(chain)!.closed));
  const snapshot = (): HostSnapshot | null => {
    const page = temporal.peek(chain, "hostView", 0) as { readonly text: string } | undefined;
    return page === undefined ? null : JSON.parse(page.text) as HostSnapshot;
  };
  const waits = (elementId: string): readonly WaitView[] => snapshot()?.view?.openWaits.filter(({ id }) => id.elementId === elementId) ?? [];
  const pass = async (ms: number): Promise<void> => {
    let over = false;
    after(ms, "the test", "the test waited", () => { over = true; });
    assert.ok(await temporal.settle(() => over, { limit: 200_000 }));
  };
  return {
    temporal, judged, snapshot, waits, pass,
    calls: () => calls,
    thrown: () => thrown,
    /** Whether the server suggests to each Workflow Task that the Run continues as new. */
    rolls: (now: boolean): void => { rolling = now; },
    /** Lets `ms` pass in which no Worker runs the instance. */
    outage: async (ms: number): Promise<void> => { away = true; await pass(ms); away = false; },
    /** The milliseconds until `done`. */
    until: async (done: () => boolean, withinMs = 60_000): Promise<number> => {
      const from = temporal.now;
      assert.ok(await temporal.settle(() => done() || temporal.now > from + withinMs, { limit: 200_000 }));
      assert.ok(done(), `not within ${String(withinMs)} ms`);
      return temporal.now - from;
    },
    /** Completes a User Task as a person does; the function tells the outcome. */
    complete: (elementId: string, activation = 1): (() => string | null) => {
      let outcome: string | null = null;
      const commandId = `complete-${elementId}-${String(activation)}`;
      const command = { kind: "command", commandId, occurrence: { processInstanceId: "I", elementId, activation }, action: { kind: "completeUserTask", values: [] } };
      void temporal.as("a person", () => new ProcessClient(temporal.client(), "q").command(chain, command, commandId))
        .then((result) => { outcome = result.outcome; }, (error: unknown) => { outcome = String(error); });
      return () => outcome;
    },
    replays: async (): Promise<void> => {
      const runs = temporal.executions.get(chain)!;
      for (const run of runs) {
        const { sent, again } = await temporal.replay(run);
        assert.deepEqual(again, sent, `Run ${String(run.ordinal)}`);
      }
    },
  };
}
