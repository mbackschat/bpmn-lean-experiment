/**
 * Measures a Signal to 100, 300, 1,000 and 1,001 offers through the whole platform, and how long others wait meanwhile: each second one Message
 * that begins a process and one start by hand. Every reading is a line of its own beside the bar that was written before the first run.
 */
import { test } from "node:test";
import { setTimeout as delay } from "node:timers/promises";

import { decodeSentMessage, decodeSentSignal, definitionVersionStartPath, executionPublicationPath, sentMessagePath, sentSignalPath } from "@bpmn-lean/platform-contracts";

import { withPlatform } from "../restore/restore-support.ts";
import type { Platform } from "../restore/restore-support.ts";
import { definitions, deploy, sentCommandsHost } from "./sent-support.ts";

const steps = Array.from({ length: 8 }, (_, index) => `C${String(index)}`);
const offer = `${definitions("many-signals")}<bpmn:signal id="Changed" name="price list changed"/><bpmn:process id="Offer" isExecutable="true"><bpmn:startEvent id="Start"/>${
  steps.map((id) => `<bpmn:intermediateCatchEvent id="${id}"><bpmn:signalEventDefinition id="${id}S" signalRef="Changed"/></bpmn:intermediateCatchEvent>`).join("")}<bpmn:endEvent id="End"/>${
  ["Start", ...steps].map((from, index) => `<bpmn:sequenceFlow id="F${String(index)}" sourceRef="${from}" targetRef="${steps[index] ?? "End"}"/>`).join("")}</bpmn:process></bpmn:definitions>`;
const ends = (id: string, trigger: string): string => `<bpmn:process id="${id}" isExecutable="true"><bpmn:startEvent id="${id}Start">${trigger}</bpmn:startEvent><bpmn:endEvent id="${id}End"/><bpmn:sequenceFlow id="${id}Flow" sourceRef="${id}Start" targetRef="${id}End"/></bpmn:process>`;
const paid = `${definitions("many-paid")}<bpmn:message id="Paid" name="payment received"/>${ends("Receipt", '<bpmn:messageEventDefinition id="Trigger" messageRef="Paid"/>')}</bpmn:definitions>`;
const byHand = `${definitions("many-hand")}${ends("Hand", "")}</bpmn:definitions>`;
const { database, temporal } = sentCommandsHost("many");

const reading = (what: string, told: string, bar: string, holds: boolean): void => { console.log(`READING ${what}: ${told} | bar: ${bar} | ${holds ? "HOLDS" : "MISSED"}`); };
const seconds = (ms: number): string => `${(ms / 1_000).toFixed(1)} s`;
const spread = (ms: readonly number[]): string => {
  const sorted = ms.toSorted((left, right) => left - right);
  const at = (share: number): string => seconds(sorted[Math.min(sorted.length - 1, Math.floor(share * sorted.length))] ?? NaN);
  return `${String(sorted.length)} waited ${at(0)} at least, ${at(0.5)} at the median, ${at(0.9)} at nine tenths, ${at(1)} at most`;
};
const refused = new Map<string, number>();

type Ended = Readonly<{ ms: number; status: number; body: unknown; asked: number }>;

/** Sends one request, and sends the same again for as long as the answer asks for that, as a program does. */
async function throughTo(platform: Platform, path: string, content: string, kind: string): Promise<Ended> {
  const from = Date.now();
  for (let asked = 1; ; asked += 1) {
    const answer = await platform.ask("PUT", path, { type: "application/json", content }).catch((error: unknown) => ({ status: 0, body: String(error), headers: new Headers({ "retry-after": "5" }) }));
    const wait = answer.headers.get("retry-after");
    const isOpen = (answer.status === 503 || answer.status === 0) && wait !== null;
    if (isOpen) {
      const { error, result } = answer.body as Readonly<{ error?: Readonly<{ code: string }>; result?: Readonly<{ kind: string }> }>;
      const told = `${kind} ${String(answer.status)} ${error?.code ?? result?.kind ?? "no answer"}`;
      refused.set(told, (refused.get(told) ?? 0) + 1);
    }
    if (!isOpen || Date.now() - from > 600_000) return { ms: Date.now() - from, status: answer.status, body: answer.body, asked };
    await delay(Number(wait) * 1_000);
  }
}

const startOf = (processId: string, startId: string) => [definitionVersionStartPath(processId, 1, startId), JSON.stringify({ initialVariables: [], businessKey: startId })] as const;
const instanceOf = (body: unknown): string => (body as Readonly<{ instance: Readonly<{ processInstanceId: string }> }>).instance.processInstanceId;

/** One Message and one start by hand in each second until `isOver`, and what became of every one of them. */
async function others(platform: Platform, name: string, isOver: () => boolean) {
  const [messages, starts]: [Promise<Ended>[], Promise<Ended>[]] = [[], []];
  for (let each = 0; !isOver(); each += 1) {
    const id = `${name} ${String(each)}`;
    messages.push(throughTo(platform, sentMessagePath(id), JSON.stringify({ name: "payment received", receivers: "start" }), "a Message"));
    starts.push(throughTo(platform, ...startOf("Hand", id), "a start by hand"));
    await delay(1_000);
  }
  return [await Promise.all(messages), await Promise.all(starts)] as const;
}

function tellOthers(name: string, messages: readonly Ended[], starts: readonly Ended[], signalMs: number): void {
  const begun = new Set(messages.flatMap(({ status, body }) => {
    if (status !== 200) return [];
    const { result } = decodeSentMessage(body);
    return result.kind === "started" ? [result.instance.processInstanceId] : [];
  }));
  reading(`Messages ${name}`, `${spread(messages.map(({ ms }) => ms))}; ${String(begun.size)} instances begun`, "each begins one instance of its own", begun.size === messages.length);
  const longest = Math.max(...messages.map(({ ms }) => ms));
  // One command behind the other: the Signal, and then a second for each that waited, with one pause of the sender.
  const most = signalMs + messages.length * 1_000 + 10_000;
  reading(`the longest Message ${name}`, seconds(longest), `at most the Signal and 1 s for each that waited: ${seconds(most)}`, longest <= most);
  const made = new Set(starts.flatMap(({ status, body }) => status === 201 || status === 200 ? [instanceOf(body)] : []));
  reading(`starts by hand ${name}`, `${spread(starts.map(({ ms }) => ms))}; ${String(made.size)} instances`, "each makes one instance of its own", made.size === starts.length);
  const sorted = starts.map(({ ms }) => ms).toSorted((left, right) => left - right);
  const [median, last] = [sorted[Math.floor(sorted.length / 2)] ?? NaN, sorted.at(-1) ?? NaN];
  reading(`starts by hand do not wait for the Signal ${name}`, `${seconds(median)} at the median, ${seconds(last)} at most`, "2 s at the median, 35 s at most", median <= 2_000 && last <= 35_000);
}

type Attributes = Readonly<Record<string, unknown>>;
type Client = Readonly<{ workflow: Readonly<{
  list(options: Readonly<{ query: string }>): AsyncIterable<Readonly<{ workflowId: string; runId: string; startTime: Date }>>;
  getHandle(id: string, run: string): Readonly<{ fetchHistory(): Promise<Readonly<{ events?: readonly Readonly<Record<string, unknown>>[] | null }>> }>;
}> }>;

/** Every Run of the engine's intake: how long its history is, and each Task and each attempt of an Activity that was lost in it. */
async function tellIntake(): Promise<void> {
  const { client } = temporal() as unknown as Readonly<{ client: Client }>;
  const runs: Readonly<{ workflowId: string; runId: string; startTime: Date }>[] = [];
  for await (const run of client.workflow.list({ query: 'WorkflowType = "runPopulationIngress"' })) runs.push(run);
  runs.sort((left, right) => left.startTime.getTime() - right.startTime.getTime());
  const lost = new Map<string, number>();
  const note = (what: string, times = 1): void => { lost.set(what, (lost.get(what) ?? 0) + times); };
  const lengths: number[] = [];
  for (const { workflowId, runId } of runs) {
    const { events } = await client.workflow.getHandle(workflowId, runId).fetchHistory();
    lengths.push(events?.length ?? 0);
    for (const event of events ?? []) {
      const of = (name: string): Attributes | null => (event[name] as Attributes | null | undefined) ?? null;
      const [task, failed, activity, started] = [of("workflowTaskTimedOutEventAttributes"), of("workflowTaskFailedEventAttributes"), of("activityTaskTimedOutEventAttributes"), of("activityTaskStartedEventAttributes")];
      if (task !== null) note(`a Workflow Task past its time, kind ${String(task.timeoutType)}`);
      if (failed !== null) note(`a failed Workflow Task, cause ${String(failed.cause)}`);
      if (activity !== null) note("an Activity past its time");
      if (started !== null && Number(started.attempt) > 1) note("an attempt of an Activity made again", Number(started.attempt) - 1);
    }
  }
  reading("the Runs of the intake", `${String(runs.length)}, with ${lengths.map(String).reduce((all, each) => `${all}, ${each}`, "")} Events`.replace("with , ", "with "), "at least one, read whole", runs.length > 0 && lengths.every((length) => length > 0));
  reading("what the intake lost", lost.size === 0 ? "nothing" : JSON.stringify(Object.fromEntries(lost)), "nothing", lost.size === 0);
}

test("a Signal to many offers, and everybody else meanwhile", { timeout: 1_320_000 }, async () => {
  await withPlatform(database, temporal(), async (platform) => {
    await deploy(platform, "offer.bpmn", offer);
    await deploy(platform, "paid.bpmn", paid);
    await deploy(platform, "hand.bpmn", byHand);
    const idleUntil = Date.now() + 10_000;
    tellOthers("without a Signal", ...await others(platform, "idle", () => Date.now() >= idleUntil), 0);
    const offers: string[] = [];
    let started = 0;
    for (const count of [100, 300, 1_000, 1_001]) {
      const from = Date.now();
      const first = started;
      let again = 0;
      await Promise.all(Array.from({ length: 8 }, async () => {
        while (started < count) {
          const own = started;
          started += 1;
          const { status, body, asked } = await throughTo(platform, ...startOf("Offer", `many ${String(own)}`), "the start of an offer");
          again += asked - 1;
          if (status !== 201 && status !== 200) throw new Error(`offer ${String(own)}: ${String(status)} ${JSON.stringify(body)}`);
          offers.push(instanceOf(body));
        }
      }));
      reading(`offers up to ${String(count)}`, `${String(count - first)} starts took ${seconds(Date.now() - from)}, ${String(again)} sent again; ${String(new Set(offers).size)} instances`, "one instance for each", new Set(offers).size === count);
      const states = async (): Promise<string> => JSON.stringify(await Promise.all(offers.slice(0, 20).map(async (processInstanceId) =>
        ((await platform.ask("GET", executionPublicationPath({ processInstanceId, afterRevision: 0 }))).body as Readonly<{ current?: unknown }>).current ?? processInstanceId)));
      const before = count === 1_001 ? await states() : "";
      let isOver = false;
      const meanwhile = others(platform, `beside ${String(count)}`, () => isOver);
      await delay(2_000);
      const signal = await throughTo(platform, sentSignalPath(`to ${String(count)}`), JSON.stringify({ name: "price list changed" }), "the Signal").finally(() => { isOver = true; });
      const { result } = decodeSentSignal(signal.body);
      const told = `${String(signal.status)} ${JSON.stringify(result).slice(0, 300)} after ${seconds(signal.ms)}, asked ${String(signal.asked)} times`;
      if (count === 1_001) reading("a Signal to 1,001 offers", told, "422 tooManyReceivers", signal.status === 422 && result.kind === "tooManyReceivers");
      else {
        reading(`a Signal to ${String(count)} offers`, told, "200, each of them went on, none failed, none left out",
          signal.status === 200 && result.kind === "broadcast" && result.delivered === count && result.failed === 0 && !result.cutShort && result.startsNotAsked === 0);
        const each = signal.ms / count;
        reading(`the time for each of ${String(count)}`, `${each.toFixed(0)} ms`, "60 to 150 ms, or the question, the specification and the guide tell another time than it takes", each >= 60 && each <= 150);
      }
      const endedAt = Date.now();
      tellOthers(`beside the Signal to ${String(count)}`, ...await meanwhile, signal.ms);
      console.log(`READING the last of those who waited was through ${seconds(Date.now() - endedAt)} after the Signal to ${String(count)}`);
      if (count === 1_001) reading("20 offers after the Signal to 1,001", "their state compared", "as before it", await states() === before);
    }
    console.log(`READING answers that asked to send again: ${JSON.stringify(Object.fromEntries(refused))}`);
  }).finally(tellIntake);
});
