/** Reads how many instances that missed dates share the one thread of a Worker after an outage, and how long a person's completion takes meanwhile. */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { fileURLToPath } from "node:url";
import { after, before, test } from "node:test";

import type { TestWorkflowEnvironment } from "@temporalio/testing";

import { ProcessClient, Scheduling, inputUpdateId } from "@bpmn-lean/temporal-host/client";
import { chainHistories, createCachedLocalEnvironment, type RunHistoryEvent } from "@bpmn-lean/temporal-host/testing";

import type { JsonValue } from "../src/port.ts";
import { completeTask, instanceId } from "./fixtures/capacity-journey.ts";
import { servedBy } from "./fixtures/live-instance.ts";
import { asyncBefore, flows, model, user } from "./fixtures/service-tasks.ts";

const count = Number(process.env["COUNT"] ?? "30");
const turn = process.env["TURN"] ?? "as built";
const [dates, apartMs, timers] = [6, 6_000, 40];
let environment: TestWorkflowEnvironment;
before(async () => {
  environment = await createCachedLocalEnvironment({ identity: "many-catch-up", downloadDirectory: fileURLToPath(new URL("../../../.cache/temporal-cli/", import.meta.url)) });
}, { timeout: 60_000 });
after(async () => { await environment.teardown(); }, { timeout: 60_000 });

const pause = (ms: number): Promise<void> => new Promise((resolve) => setTimeout(resolve, ms));
const atMs = ({ eventTime }: RunHistoryEvent): number => Number(eventTime?.seconds ?? 0) * 1_000 + (eventTime?.nanos ?? 0) / 1_000_000;
const sorted = (values: readonly number[]): readonly number[] => values.map(Math.round).toSorted((one, other) => one - other);
const median = (values: readonly number[]): number => sorted(values)[Math.floor(values.length / 2)] ?? -1;
async function tens<T>(all: readonly T[], work: (one: T) => Promise<void>): Promise<void> {
  for (let from = 0; from < all.length; from += 10) await Promise.all(all.slice(from, from + 10).map(work));
}

test(`${String(count)} instances with missed dates at a turn of ${turn}`, { timeout: 640_000 }, async (context) => {
  const queue = `many-${randomUUID()}`;
  const client = new ProcessClient(environment.client, queue);
  const often = Array.from({ length: timers }, (_, index) => `Often${String(index)}`);
  const missing = await model(user("U"), ...often.map((id) => `<bpmn:boundaryEvent id="${id}" attachedToRef="U" cancelActivity="false"><bpmn:timerEventDefinition><bpmn:timeCycle>R${String(dates)}/PT${String(apartMs / 1_000)}S</bpmn:timeCycle></bpmn:timerEventDefinition></bpmn:boundaryEvent>`),
    `<bpmn:endEvent id="Passed"/>`, flows(["Start", "U"], ["U", "End"], ...often.map((id) => [id, "Passed"] as const)));
  const asking = await model(`<bpmn:parallelGateway id="Split"/><bpmn:exclusiveGateway id="Again"/>`, user("Never"), user("Go"), asyncBefore(`<bpmn:manualTask id="Next"/>`),
    flows(["Start", "Split"], ["Split", "Never"], ["Never", "End"], ["Split", "Again"], ["Again", "Go"], ["Go", "Next"], ["Next", "Again"]));
  const start = async (id: string, program: JsonValue): Promise<void> => {
    assert.equal((await client.start({ workflowId: id, program, config: { scheduling: Scheduling.Durable, historyEventBudget: null }, start: { kind: "start", commandId: "start", instanceId, variables: [] } })).outcome, "committed");
  };
  const ids = Array.from({ length: count }, () => `many-${randomUUID()}`);
  const person = `person-${randomUUID()}`;
  let round = 0;
  /** Completes `Go` once, again under the same name if that fails: the milliseconds until its answer, and until its next step is open. */
  const completes = async (): Promise<Readonly<{ answerMs: number; nextMs: number; failures: readonly string[] }>> => {
    round += 1;
    const command = completeTask(`go-${String(round)}`, "Go", round);
    const failures: string[] = [];
    const from = performance.now();
    for (;;) {
      try {
        assert.equal((await client.command(person, command, inputUpdateId("command", command))).outcome, "committed");
        break;
      } catch (error) { failures.push(String(error).slice(0, 120)); await pause(200); }
    }
    const answerMs = performance.now() - from;
    for (;;) {
      try {
        if ((await client.hostView(person)).view?.openWaits.some(({ id }) => id.elementId === "Go" && id.activation === round + 1) === true) break;
      } catch (error) { failures.push(String(error).slice(0, 120)); }
      await pause(50);
    }
    return { answerMs, nextMs: performance.now() - from, failures };
  };
  await servedBy(environment.nativeConnection, queue, [], async () => {
    await start(person, asking);
    const quiet: number[] = [];
    for (let n = 0; n < 5; n += 1) quiet.push((await completes()).answerMs);
    context.diagnostic(`READING ${turn} of ${String(count)}: with nothing else a completion is answered after ${sorted(quiet).join(", ")} ms`);
    await tens(ids, (id) => start(id, missing));
  });
  await pause(dates * apartMs + 1_000);

  let made = false;
  const asked: { readonly fromMs: number; readonly answerMs: number; readonly nextMs: number; readonly failures: readonly string[] }[] = [];
  let began = 0;
  await servedBy(environment.nativeConnection, queue, [], async () => {
    began = Date.now();
    const persons = (async () => {
      while (!made) {
        const fromMs = Date.now() - began;
        asked.push({ fromMs, ...await completes() });
        await pause(500);
      }
    })();
    const seen = new Map<string, { readonly length: number; readonly since: number }>(ids.map((id) => [id, { length: -1, since: Date.now() }]));
    while (seen.size > 0 && Date.now() - began < 480_000) {
      await tens([...seen.keys()], async (id) => {
        const { raw, historyLength } = await environment.client.workflow.getHandle(id).describe();
        const last = seen.get(id)!;
        if (last.length !== historyLength || raw.pendingWorkflowTask != null) seen.set(id, { length: historyLength, since: Date.now() });
        else if (Date.now() - last.since > 6_000) seen.delete(id);
      });
      await pause(2_000);
    }
    made = true;
    await persons;
    context.diagnostic(`READING ${turn} of ${String(count)}: ${String(seen.size)} not made up for within 480 s`);
    let behind = 0;
    await tens(ids, async (id) => { if ((await client.hostView(id)).view?.openWaits.some(({ id: { elementId } }) => elementId.startsWith("Often")) !== false) behind += 1; });
    context.diagnostic(`READING ${turn} of ${String(count)}: ${String(behind)} still wait for a date`);
  });

  const [tasksMs, endsMs, ranOut, failed]: [number[], number[], number[], number[]] = [[], [], [], []];
  await tens(ids, async (id) => {
    const events = (await chainHistories(environment.client, id)).toReversed().flatMap(({ events: all }) => all).filter((event) => atMs(event) >= began);
    let startedAt: number | null = null;
    for (const event of events) {
      if (event.workflowTaskStartedEventAttributes != null) startedAt = atMs(event);
      if (event.workflowTaskTimedOutEventAttributes != null) ranOut.push(atMs(event) - began);
      if (event.workflowTaskFailedEventAttributes != null) failed.push(atMs(event) - began);
      if (event.workflowTaskCompletedEventAttributes != null && startedAt !== null) tasksMs.push(atMs(event) - startedAt);
      if (event.workflowTaskCompletedEventAttributes != null) endsMs[ids.indexOf(id)] = atMs(event) - began;
    }
  });
  const say = (what: string): void => { context.diagnostic(`READING ${turn} of ${String(count)}: ${what}`); };
  say(`${String(tasksMs.length)} Workflow Tasks, the longest ${sorted(tasksMs).slice(-5).join(", ")} ms, in the median ${String(median(tasksMs))} ms`);
  say(`${String(ranOut.length)} ran out after ${sorted(ranOut).slice(0, 10).join(", ")} ms, ${String(failed.length)} failed`);
  say(`made up for after ${String(median(endsMs))} ms in the median and ${String(sorted(endsMs).at(-1))} ms at the latest`);
  const answers = asked.map(({ answerMs }) => answerMs);
  say(`${String(asked.length)} completions of a person answered after ${String(median(answers))} ms in the median and ${String(sorted(answers).at(-1))} ms at the most, the next step after ${String(median(asked.map(({ nextMs }) => nextMs)))} and ${String(sorted(asked.map(({ nextMs }) => nextMs)).at(-1))} ms`);
  say(`each, begun after s: answer/next ms: ${asked.slice(0, 40).map(({ fromMs, answerMs, nextMs }) => `${String(Math.round(fromMs / 1_000))}: ${String(Math.round(answerMs))}/${String(Math.round(nextMs))}`).join("; ")}`);
  say(`failures: ${JSON.stringify([...new Set(asked.flatMap(({ failures }) => failures))])}, ${String(asked.flatMap(({ failures }) => failures).length)} times`);
});
