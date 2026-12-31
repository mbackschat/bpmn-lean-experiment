/** A server that falls silent: what the page reads ends as a failure and is asked anew, and what a person does is never ended. */
import assert from "node:assert/strict";
import { test } from "node:test";
import type { TestContext } from "node:test";

import { browserFetch, otherWebBuild } from "../src/browser-fetch.ts";
import { IncidentOperationsApiClient } from "../src/incident-operations-api.ts";
import { WorkApiClient } from "../src/work-tasks-api.ts";

const silent = /The server has not answered for 45 seconds\./u;
const origin = "https://platform.test/";

/** A browser at whose requests `answer` decides, and whose time stands still. */
function browser(t: TestContext, answer: (send: (body: BodyInit) => Response) => Response | null) {
  t.mock.timers.enable({ apis: ["setTimeout"] });
  const sent: { method: string; signal: AbortSignal | null }[] = [];
  t.mock.method(globalThis, "fetch", (_input: unknown, init: RequestInit = {}) => new Promise<Response>((resolve, reject) => {
    const signal = init.signal ?? null;
    sent.push({ method: init.method ?? "GET", signal });
    if (signal?.aborted) reject(signal.reason);
    signal?.addEventListener("abort", () => { reject(signal.reason); });
    const response = answer((body) => new Response(body, { headers: { "content-type": "application/json" } }));
    if (response !== null) resolve(response);
  }));
  const pass = async (ms: number) => { t.mock.timers.tick(ms); await new Promise(setImmediate); };
  return { sent, pass };
}

/** How `work` stands: `null` while it is under way, else its failure or its answer. */
function followed(work: Promise<unknown>) {
  const state: { end: unknown } = { end: null };
  work.then((value) => { state.end = value; }, (error: unknown) => { state.end = error; });
  return state;
}

test("a reading that gets no answer ends after 45 seconds, longer than a server takes, and the next one is a new request", async (t) => {
  let isBack = false;
  const { sent, pass } = browser(t, (send) => isBack ? send('{"tasks":[]}') : null);
  const api = new WorkApiClient(origin);
  const first = followed(api.listTasks());
  const incidents = followed(new IncidentOperationsApiClient(origin).listIncidents());
  await pass(44_999);
  assert.deepEqual([first.end, incidents.end], [null, null]);
  await pass(1);
  assert.match(String(first.end), silent);
  assert.match(String(incidents.end), silent);
  isBack = true;
  assert.deepEqual(await api.listTasks(), { tasks: [] });
  assert.equal(sent.length, 3);
});

test("an answer that stops half way ends too, and one that goes on is never cut off", async (t) => {
  let body!: ReadableStreamDefaultController<Uint8Array>;
  const { pass } = browser(t, (send) => send(new ReadableStream<Uint8Array>({ start: (controller) => { body = controller; } })));
  const bytes = new TextEncoder().encode('{"tasks":[]}');
  const slow = followed(new WorkApiClient(origin).listTasks());
  await pass(0);
  for (const byte of bytes) {
    await pass(40_000);
    body.enqueue(Uint8Array.of(byte));
    await pass(0);
  }
  assert.equal(slow.end, null);
  body.close();
  for (let turn = 0; turn < 5; turn += 1) await pass(0);
  assert.deepEqual(slow.end, { tasks: [] });

  const stopped = followed(new WorkApiClient(origin).listTasks());
  await pass(0);
  body.enqueue(bytes.slice(0, 5));
  await pass(45_000);
  for (let turn = 0; turn < 5; turn += 1) await pass(0);
  assert.ok(stopped.end instanceof Error, "nobody waits for the rest");
});

/** The time limits that are still to run. To be asked for after `browser`, whose clock they stand on. */
function runningTimers(t: TestContext): Set<unknown> {
  const running = new Set<unknown>();
  const { setTimeout: set, clearTimeout: clear } = globalThis;
  t.mock.method(globalThis, "setTimeout", (run: () => void, ms: number) => {
    const timer = set(() => { running.delete(timer); run(); }, ms);
    running.add(timer);
    return timer;
  });
  t.mock.method(globalThis, "clearTimeout", (timer: ReturnType<typeof set>) => { running.delete(timer); clear(timer); });
  return running;
}

test("a reading that its owner ends is told by the owner's reason and leaves no time limit behind", async (t) => {
  let body: ReadableStream<Uint8Array> | null = null;
  const { sent, pass } = browser(t, (send) => body === null ? null : send(body));
  const running = runningTimers(t);
  const settle = async () => { for (let turn = 0; turn < 5; turn += 1) await pass(0); };
  const read = async (end: AbortSignal) => await (await browserFetch(origin, { signal: end })).text();

  for (const answer of [null, new ReadableStream<Uint8Array>({ start: (controller) => { controller.enqueue(Uint8Array.of(123)); } })]) {
    body = answer;
    const owner = new AbortController();
    const reading = followed(read(owner.signal));
    await settle();
    owner.abort();
    await settle();
    assert.deepEqual([reading.end === owner.signal.reason, sent.at(-1)?.signal?.aborted, running.size], [true, true, 0]);
  }
  const ended = AbortSignal.abort();
  const late = followed(read(ended));
  await settle();
  assert.deepEqual([late.end === ended.reason, sent.at(-1)?.signal?.aborted, running.size], [true, true, 0]);
});

test("a server that falls silent is told as silent also where the reading has an owner who could have ended it, or names none", async (t) => {
  let body: ReadableStream<Uint8Array> | null = null;
  const { pass } = browser(t, (send) => body === null ? null : send(body));
  const owner = new AbortController();
  const read = async (end: AbortSignal | null) => await (await browserFetch(origin, { signal: end })).text();

  for (const answer of [null, new ReadableStream<Uint8Array>()]) {
    for (const end of [owner.signal, null]) {
      body = answer === null ? null : new ReadableStream<Uint8Array>();
      const reading = followed(read(end));
      for (let turn = 0; turn < 5; turn += 1) await pass(0);
      await pass(45_000);
      for (let turn = 0; turn < 5; turn += 1) await pass(0);
      assert.match(String(reading.end), silent);
    }
  }
  assert.equal(owner.signal.aborted, false);
});

test("a claim, a release and a completion wait for their answer however long it takes, since nobody could tell what became of them", async (t) => {
  const { sent, pass } = browser(t, () => null);
  const api = new WorkApiClient(origin);
  const taskId = { processInstanceId: "order-1", elementId: "Review", activation: 1 };
  const all = [
    api.claim(taskId, { actionId: "claim", expectedGeneration: 0 }), api.release(taskId, { actionId: "release", generation: 1 }),
    api.complete("complete", { taskId, expectedClaimGeneration: 1, submittedValues: [] }),
  ].map(followed);
  for (let turn = 0; turn < 5; turn += 1) await pass(0);
  assert.deepEqual(sent.map(({ method }) => method).toSorted(), ["DELETE", "PUT", "PUT"]);
  await pass(600_000);
  assert.deepEqual(all.map(({ end }) => end), [null, null, null]);
  assert.ok(sent.every(({ signal }) => signal === null));
});

/** The page as the server with the web build `build` served it, or as the development server does, with no build named. */
function openedPage(t: TestContext, build: string | null): void {
  const tag = build === null ? null : { getAttribute: (name: string) => name === "content" ? build : null };
  Object.defineProperty(globalThis, "document", {
    configurable: true,
    value: { querySelector: (selector: string) => selector === 'meta[name="bpmn-web-build"]' ? tag : null },
  });
  t.after(() => { Reflect.deleteProperty(globalThis, "document"); });
}

test("a page tells once that an answer comes from another web build, and an answer or a page that names none tells nothing", async (t) => {
  let build: string | null = "new";
  t.mock.method(globalThis, "fetch", async () => new Response("{}", { headers: { "content-type": "application/json", ...(build === null ? {} : { "Bpmn-Web-Build": build }) } }));
  let told = 0;
  t.after(otherWebBuild.watch(() => { told += 1; }));
  const send = async (method: string) => { await (await browserFetch(origin, { method })).text(); };

  openedPage(t, null);
  await send("GET");
  await send("POST");
  openedPage(t, "old");
  build = null;
  await send("GET");
  await send("POST");
  build = "old";
  await send("GET");
  await send("POST");
  assert.deepEqual([otherWebBuild.seen(), told], [false, 0]);

  build = "new";
  await assert.rejects(new IncidentOperationsApiClient(origin).listFailingInstances(), { name: "IncidentOperationsProtocolError" });
  assert.deepEqual([otherWebBuild.seen(), told], [true, 1], "also where the answer has a shape that this page cannot read");
  await send("POST");
  await send("GET");
  build = "old";
  await send("GET");
  assert.deepEqual([otherWebBuild.seen(), told], [true, 1]);
});
