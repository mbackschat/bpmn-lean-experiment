/** Reads on the pinned server whom full places for Timers touch: a person whose next step is a Timer, and two missed dates of which the earlier one counts. */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { fileURLToPath } from "node:url";
import { after, before, test, type TestContext } from "node:test";

import type { TestWorkflowEnvironment } from "@temporalio/testing";

import { ProcessClient, Scheduling, inputUpdateId, type HostSnapshot } from "@bpmn-lean/temporal-host/client";
import { chainHistories, createCachedLocalEnvironment, type RunHistoryEvent } from "@bpmn-lean/temporal-host/testing";

import type { JsonValue } from "../src/port.ts";
import { completeTask, instanceId } from "./fixtures/capacity-journey.ts";
import * as models from "./fixtures/flood-models.ts";
import { servedBy } from "./fixtures/live-instance.ts";

let environment: TestWorkflowEnvironment;
before(async () => {
  environment = await createCachedLocalEnvironment({ identity: "places", downloadDirectory: fileURLToPath(new URL("../../../.cache/temporal-cli/", import.meta.url)) });
}, { timeout: 60_000 });
after(async () => { await environment.teardown(); }, { timeout: 60_000 });

const pause = (ms: number): Promise<void> => new Promise((resolve) => setTimeout(resolve, ms));
const atMs = ({ eventTime }: RunHistoryEvent): number => Number(eventTime?.seconds ?? 0) * 1_000 + (eventTime?.nanos ?? 0) / 1_000_000;

function instanceOf(queue: string) {
  const client = new ProcessClient(environment.client, queue);
  const id = `flood-${randomUUID()}`;
  const view = (): Promise<HostSnapshot> => client.hostView(id);
  return {
    id, view,
    start: async (program: JsonValue, variables: readonly JsonValue[] = []): Promise<void> => {
      assert.equal((await client.start({ workflowId: id, program, config: { scheduling: Scheduling.Durable, historyEventBudget: null }, start: { kind: "start", commandId: "start", instanceId, variables } })).outcome, "committed");
    },
    complete: async (elementId: string, values: readonly JsonValue[] = []): Promise<void> => {
      const command = completeTask(`complete-${elementId}`, elementId, 1, values);
      assert.equal((await client.command(id, command, inputUpdateId("command", command))).outcome, "committed");
    },
    length: async (): Promise<number> => (await environment.client.workflow.getHandle(id).describe()).historyLength,
    events: async (): Promise<readonly RunHistoryEvent[]> => (await chainHistories(environment.client, id)).toReversed().flatMap(({ events }) => events),
  };
}
const say = (context: TestContext, what: string): void => { context.diagnostic(`READING ${what}`); };

test("a person whose next step is a Timer beside a reminder each second with a Timer of 70 s", { timeout: 175_000 }, async (context) => {
  const queue = `places-${randomUUID()}`;
  const one = instanceOf(queue);
  const program = await models.beside(70);
  await servedBy(environment.nativeConnection, queue, [], async () => {
    await one.start(program);
    await pause(70_000);
    const client = new ProcessClient(environment.client, queue);
    const answers: string[] = [];
    let most = 0, heldSteps = 0;
    for (const endsMs = Date.now() + 60_000; Date.now() < endsMs;) {
      const shot = await one.view();
      most = Math.max(most, shot.view?.openWaits.length ?? 0);
      heldSteps = Math.max(heldSteps, shot.holds.length);
      const open = shot.view?.openWaits.find(({ id }) => id.elementId === "Q");
      if (open !== undefined) {
        const command = completeTask(`again-${String(answers.length)}`, "Q", open.id.activation);
        answers.push(await client.command(one.id, command, inputUpdateId("command", command)).then((given) => given.outcome === "committed" ? "committed" : JSON.stringify(given).slice(0, 200), (error: unknown) => String(error).slice(0, 200)));
      }
      await pause(1_000);
    }
    const refused = answers.filter((answer) => answer !== "committed");
    say(context, `a person beside a full instance: ${String(answers.length)} completions, ${String(refused.length)} REFUSED ${refused[0] ?? ""}, at most ${String(most)} open waits, ${String(heldSteps)} held`);
    assert.ok(answers.length > 5, String(answers.length));
  });
});

/** Two dates missed in an instance with nearly all places taken: what the earlier one leads to, and what the later one leads to. */
for (const [what, program, right, wrong] of [["a gateway", models.gateway, "Four0", "Wrong"], ["a reminder and the deadline of its task", models.remindedFirst, "Told", null]] as const) {
  test(`${what} with two missed dates where few places are left`, { timeout: 120_000 }, async (context) => {
    const queue = `places-${randomUUID()}`;
    const one = instanceOf(queue);
    const wire = await program();
    await servedBy(environment.nativeConnection, queue, [], () => one.start(wire));
    await pause(15_000);
    await servedBy(environment.nativeConnection, queue, [], async () => {
      await pause(40_000);
      const { view, holds } = await one.view();
      const open = (id: string): boolean => view?.openWaits.some((wait) => wait.id.elementId === id) ?? false;
      say(context, `${what}: the earlier date ${open(right) ? "went" : "NEVER went"}${wrong !== null && open(wrong) ? ", the LATER one decided" : ""}, ${String(view?.openWaits.length)} open waits, ${String(holds.length)} held`);
      assert.ok(open(right) && (wrong === null || !open(wrong)));
    });
  });
}
