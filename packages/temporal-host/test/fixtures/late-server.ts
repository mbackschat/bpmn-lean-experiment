/**
 * An instance `I` on the stand-in for Temporal whose server fires each Timer late, as the real one does (`leastMs`, `latestMs`). At the end
 * each Run is replayed on its own history.
 */
import assert from "node:assert/strict";
import type { TestContext } from "node:test";

import type { HostConfig, HostSnapshot } from "../../src/host-contract.ts";
import type { JsonValue, OccurrenceId, WaitView } from "../../src/port.ts";
import { TemporalStandIn, inOrder } from "../temporal-stand-in.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../../dist/${module}.js`, import.meta.url).href);
const workflows = { ...await load("workflows") as object } as ConstructorParameters<typeof TemporalStandIn>[0]["workflows"];
const { ProcessClient } = await load("client") as typeof import("../../src/client.ts");
export const { kernelPort } = await load("kernel-port") as
  { kernelPort: Pick<(typeof import("../../src/kernel-port.ts"))["kernelPort"], "decodeProgram" | "decodeState"> & { timerInput: (timer: OccurrenceId, deadlineMs: number, atMs: number) => unknown } };

const chain = "W";
const chainTask = `task ${chain}`;
/** What the server takes for a Timer that is due as it is set (`history.timerProcessorMaxTimeShift`; Server 1.31.2, measured 2026-12-31). */
const leastMs = 1_000;
/** By how much a Timer comes late at most. Where each came on its date, two that wait for each other would always find the same order, which a real server does not keep. */
const latestMs = 250;

/**
 * `services`, `registers`, `offers` and `settles` say how long a service takes for its answer, and the ingress for a registration, to accept
 * a Signal and then to settle it; past `budget` Events a Run goes on in the next.
 */
export async function onLateServer(context: TestContext, program: JsonValue,
  { services = 0, registers = 0, offers = 0, settles = 1, signals = false, budget = null as number | null } = {}) {
  const config = { scheduling: "durable", historyEventBudget: budget } as unknown as HostConfig;
  let away = false, rolling = false, calls = 0, thrown = 0;
  const wait = (ms: number, who: string): Promise<void> => ms === 0 ? Promise.resolve() : new Promise((done) => { temporal.after(ms, who, `${who} worked`, done); });
  const temporal: TemporalStandIn = new TemporalStandIn({ workflows, scheduler: { ...inOrder, suggests: ({ actor }) => rolling && actor === chainTask, pick: (open) => {
    const free = open.filter(({ actor }) => !away || actor !== chainTask);
    return free.length === 0 ? 0 : open.indexOf(free[inOrder.pick(free)]!);
  } }, activities: {
    executeEffect: async () => { calls += 1; await wait(services, "the service"); return { kind: "success", outputs: [] }; },
    registerPopulation: async () => { await wait(registers, "the ingress"); return { kind: "current" }; },
    offerEmit: async ({ reference: { revision } }: { readonly reference: { readonly revision: number } }) => {
      thrown += 1;
      await wait(offers, "the ingress");
      temporal.after(settles, "the ingress", "the ingress settles", () => { temporal.signal(temporal.run(chain)!, "emitSettled", [revision]); });
      return { kind: "accepted" };
    },
  } });
  const after = temporal.after.bind(temporal);
  /** A fixed row of numbers, so that each run of a test is the same. */
  let row = 7;
  temporal.after = (ms, actor, label, make) => {
    if (actor !== `timer of ${chain}`) return after(ms, actor, label, make);
    row = (row * 1_103_515_245 + 12_345) % 2 ** 31;
    return after(Math.max(ms, leastMs) + (row >> 8) % (latestMs + 1), actor, label, make);
  };
  /** Every firing the kernel judged: of what element, for what date and when. */
  const judged: (readonly [elementId: string, dateMs: number, atMs: number])[] = [];
  const { timerInput } = kernelPort;
  let broken: string | null = null;
  context.after(() => { kernelPort.timerInput = timerInput; });
  kernelPort.timerInput = (timer, deadlineMs, atMs) => {
    if (timer.elementId === broken) throw new Error("a fault of ours");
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
  /** What `call` of `who` came to: the outcome of a command, the kind of any other answer, or the error; `null` before. */
  const asks = (who: string, call: () => Promise<unknown>): (() => string | null) => {
    let answer: string | null = null;
    void temporal.as(who, call).then((given) => {
      const { outcome, kind } = given as { readonly outcome?: string | { readonly kind: string }; readonly kind?: string };
      answer = typeof outcome === "object" ? outcome.kind : outcome ?? kind ?? "";
    }, (error: unknown) => { answer = String((error as Error).cause ?? error); });
    return () => answer;
  };
  /** Sends the command `commandId` with `action` at `occurrence`, as a person does. */
  const command = (commandId: string, occurrence: OccurrenceId, action: JsonValue): (() => string | null) =>
    asks("a person", () => new ProcessClient(temporal.client(), "q").command(chain, { kind: "command", commandId, occurrence: { ...occurrence }, action }, commandId));
  return {
    temporal, judged, snapshot, waits, pass, asks, command, config, program,
    /** From now on each Workflow Task fails in which the Timer or the job of `elementId` is to go. */
    breaks: (elementId: string): void => { broken = elementId; },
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
    /** Completes a User Task as a person does. */
    complete: (elementId: string, activation = 1): (() => string | null) => command(`complete-${elementId}-${String(activation)}`,
      { processInstanceId: "I", elementId, activation }, { kind: "completeUserTask", values: [] }),
    replays: async (): Promise<void> => {
      const runs = temporal.executions.get(chain)!;
      for (const run of runs) {
        const { sent, again } = await temporal.replay(run);
        assert.deepEqual(again, sent, `Run ${String(run.ordinal)}`);
      }
    },
  };
}
