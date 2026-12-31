/**
 * Reads how a hundred instances that missed dates share the one thread of a Worker after an outage, and how long two persons wait meanwhile
 * for an answer and for their next automatic step: one in an instance that missed nothing, and one beside 40 reminders of the own instance.
 */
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
const dates = Number(process.env["DATES"] ?? "6");
const [apartMs, timers] = [dates > 6 ? 5_000 : 6_000, 40];
const withinMs = dates > 6 ? 540_000 : 240_000;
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

test(`${String(count)} instances with missed dates of ${String(dates * timers)} each`, { timeout: 860_000 }, async (context) => {
  const queue = `many-${randomUUID()}`;
  const client = new ProcessClient(environment.client, queue);
  const often = Array.from({ length: timers }, (_, index) => `Often${String(index)}`);
  const reminders = [...often.map((id) => `<bpmn:boundaryEvent id="${id}" attachedToRef="U" cancelActivity="false"><bpmn:timerEventDefinition><bpmn:timeCycle>R${String(dates)}/PT${String(apartMs / 1_000)}S</bpmn:timeCycle></bpmn:timerEventDefinition></bpmn:boundaryEvent>`), `<bpmn:endEvent id="Passed"/>`];
  const missing = await model(user("U"), ...reminders, flows(["Start", "U"], ["U", "End"], ...often.map((id) => [id, "Passed"] as const)));
  /** `Go` again and again with the automatic step `Next` behind it, beside `U`. */
  const asking = (...parts: readonly string[]): Promise<JsonValue> => model(`<bpmn:parallelGateway id="Split"/><bpmn:exclusiveGateway id="Again"/>`, user("U"), user("Go"), asyncBefore(`<bpmn:manualTask id="Next"/>`), ...parts,
    flows(["Start", "Split"], ["Split", "U"], ["U", "End"], ["Split", "Again"], ["Again", "Go"], ["Go", "Next"], ["Next", "Again"], ...parts.length > 0 ? often.map((id) => [id, "Passed"] as const) : []));
  const start = async (id: string, program: JsonValue): Promise<void> => {
    assert.equal((await client.start({ workflowId: id, program, config: { scheduling: Scheduling.Durable, historyEventBudget: null }, start: { kind: "start", commandId: "start", instanceId, variables: [] } })).outcome, "committed");
  };
  const ids = Array.from({ length: count }, () => `many-${randomUUID()}`);
  const say = (what: string): void => { context.diagnostic(`READING ${String(count)} of ${String(dates * timers)}: ${what}`); };
  interface Asked { readonly fromMs: number; readonly answerMs: number; readonly nextMs: number }
  const failures: string[] = [];
  const person = (name: string) => {
    const id = `${name}-${randomUUID()}`;
    let round = 0;
    const again = async (work: () => Promise<boolean>, waitMs: number): Promise<void> => {
      for (;;) {
        try { if (await work()) return; } catch (error) { failures.push(String(error).slice(0, 120)); }
        await pause(waitMs);
      }
    };
    /** Completes `Go` once, again under the same name if that fails, and waits until it is open again behind `Next`. */
    const completes = async (sinceMs = Date.now()): Promise<Asked> => {
      round += 1;
      const command = completeTask(`go-${String(round)}`, "Go", round);
      const [fromMs, from] = [Date.now() - sinceMs, performance.now()];
      await again(async () => (await client.command(id, command, inputUpdateId("command", command))).outcome === "committed", 200);
      const answerMs = performance.now() - from;
      await again(async () => (await client.hostView(id)).view?.openWaits.some((wait) => wait.id.elementId === "Go" && wait.id.activation === round + 1) === true, 50);
      return { fromMs, answerMs, nextMs: performance.now() - from };
    };
    return { id, name, completes };
  };
  const persons = [person("alone"), person("reminded")] as const;
  await servedBy(environment.nativeConnection, queue, [], async () => {
    await start(persons[0].id, await asking());
    const quiet: Asked[] = [];
    for (let n = 0; n < 5; n += 1) quiet.push(await persons[0].completes());
    say(`with nothing else a completion is answered after ${sorted(quiet.map(({ answerMs }) => answerMs)).join(", ")} ms, the next step comes after ${sorted(quiet.map(({ nextMs }) => nextMs)).join(", ")} ms`);
    await tens(ids, (id) => start(id, missing));
    await start(persons[1].id, await asking(...reminders));
  });
  await pause(dates * apartMs + 1_000);

  let made = false;
  let began = 0;
  await servedBy(environment.nativeConnection, queue, [], async () => {
    began = Date.now();
    const asked = Promise.all(persons.map(async ({ name, completes }) => {
      const all: Asked[] = [];
      while (!made) {
        all.push(await completes(began));
        await pause(500);
      }
      return { name, all };
    }));
    const seen = new Map<string, { readonly length: number; readonly since: number }>(ids.map((id) => [id, { length: -1, since: Date.now() }]));
    while (seen.size > 0 && Date.now() - began < withinMs) {
      await tens([...seen.keys()], async (id) => {
        const { raw, historyLength } = await environment.client.workflow.getHandle(id).describe();
        const last = seen.get(id)!;
        if (last.length !== historyLength || raw.pendingWorkflowTask != null) seen.set(id, { length: historyLength, since: Date.now() });
        else if (Date.now() - last.since > 6_000) seen.delete(id);
      });
      await pause(2_000);
    }
    made = true;
    say(`${String(seen.size)} not made up for within ${String(withinMs / 1_000)} s`);
    await figures();
    for (const { name, all } of await asked) {
      const [first, ...others] = all;
      if (first === undefined) continue;
      say(`${name}: the first answer after ${String(Math.round(first.answerMs))} ms and its next step after ${String(Math.round(first.nextMs))} ms, behind the rebuild; ${String(others.length)} further ones in the median after ${String(median(others.map(({ answerMs }) => answerMs)))} and ${String(median(others.map(({ nextMs }) => nextMs)))} ms`);
      say(`${name}, begun after s: answer/next ms: ${others.slice(0, 60).map(({ fromMs, answerMs, nextMs }) => `${String(Math.round(fromMs / 1_000))}: ${String(Math.round(answerMs))}/${String(Math.round(nextMs))}`).join("; ")}`);
    }
    say(`failures of the persons' calls: ${JSON.stringify([...new Set(failures)])}, ${String(failures.length)} times`);
    let behind = 0, silent = 0;
    await tens(ids, async (id) => {
      try { if ((await client.hostView(id)).view?.openWaits.some(({ id: { elementId } }) => elementId.startsWith("Often")) !== false) behind += 1; } catch { silent += 1; }
    });
    say(`${String(behind)} still wait for a date, ${String(silent)} do not say`);
    assert.deepEqual([seen.size, behind, silent], [0, 0, 0]);
  });

  /** The first Workflow Task of an instance also stood in the line of the rebuilds. */
  async function figures(): Promise<void> {
    const [firstMs, laterMs, endsMs, ranOut, failed]: [number[], number[], number[], number[], number[]] = [[], [], [], [], []];
    await tens(ids, async (id) => {
      const events = (await chainHistories(environment.client, id)).toReversed().flatMap(({ events: all }) => all).filter((event) => atMs(event) >= began);
      let startedAt: number | null = null;
      let isFirst = true;
      let endedMs = -1;
      for (const event of events) {
        if (event.workflowTaskStartedEventAttributes != null) startedAt = atMs(event);
        if (event.workflowTaskTimedOutEventAttributes != null) ranOut.push(atMs(event) - began);
        if (event.workflowTaskFailedEventAttributes != null) failed.push(atMs(event) - began);
        if (event.workflowTaskCompletedEventAttributes == null) continue;
        endedMs = atMs(event) - began;
        if (startedAt !== null) (isFirst ? firstMs : laterMs).push(atMs(event) - startedAt);
        isFirst = false;
      }
      endsMs.push(endedMs);
    });
    say(`the first Workflow Task of each instance, with its line and its rebuild, took ${String(median(firstMs))} ms in the median and ${String(sorted(firstMs).at(-1))} ms at the most`);
    say(`${String(laterMs.length)} further ones took ${String(median(laterMs))} ms in the median, the longest ${sorted(laterMs).slice(-5).join(", ")} ms`);
    say(`${String(ranOut.length)} ran out after ${sorted(ranOut).slice(0, 10).join(", ")} ms, ${String(failed.length)} failed`);
    say(`made up for after ${String(median(endsMs))} ms in the median and ${String(sorted(endsMs).at(-1))} ms at the latest`);
  }
});
