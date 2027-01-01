/** The load, its models and its judgement tried on one instance each and on invented times, before a hosted run depends on them. */
import assert from "node:assert/strict";
import { test } from "node:test";
import { createMemoryProcessHost } from "@bpmn-lean/temporal-host/memory-host";
import { Scheduling, inputUpdateId, processInstanceWorkflowId, type JsonValue } from "@bpmn-lean/temporal-host/client";
import { Book, Load, bulk, sleep, steadily } from "./throughput-load.ts";
import { windowOf } from "./throughput-statistics.ts";
import { completionOf, confirmed, growing, ordinary, startOf, waiter, type Kind } from "./throughput-model.ts";

const config = { scheduling: Scheduling.Durable, historyEventBudget: null };
for (const kind of ["message", "plain"] as const satisfies readonly Kind[]) {
  test(`one instance of ${kind} goes to its end`, { timeout: 20_000 }, async () => {
    const host = createMemoryProcessHost({ taskQueue: "q" });
    const population = host.createPopulation("q", config);
    const program = await ordinary(kind);
    const deployed = await population.registerDeployment({ deploymentRequestId: "1", label: null, digest: "1", program });
    assert.ok("deploymentId" in deployed, JSON.stringify(deployed));
    let over = false;
    const ids: string[] = [];
    const load = new Load({ processes: host, send: async (command) => {
      const answer = await population.command("publish", command);
      const kind = "resolution" in answer ? String((answer.resolution as { readonly kind?: string }).kind) : JSON.stringify(answer);
      return { kind, code: null, effort: { looks: 0, parts: 0, questions: 0, again: 0, rounds: 0, unanswered: 0, refused: 0, givenUp: 0, together: 0, beside: 0, metSilent: 0 }, turnMs: 0, findMs: 0, deliverMs: 0 };
    }, workflowIdOf: (id) => { const w = processInstanceWorkflowId("q", id); ids.push(w); return w; },
      updateIdOf: (stimulus) => inputUpdateId("command", stimulus) }, { program, population: "q", deploymentId: deployed.deploymentId, config }, kind, "t", () => over);
    const began = Date.now();
    void steadily(load, 60, () => Date.now() - began > 500);
    while (load.book.journeys[0]?.finishedMs == null && Date.now() - began < 15_000) {
      await sleep(50);
      for (const id of ids) {
        const view = (await host.hostView(id).catch(() => null))?.view;
        for (const wait of view?.openWaits ?? []) {
          const at = { commandId: "x", occurrence: wait.id };
          if (["Check", "Reserve"].includes(wait.id.elementId)) await host.arrive(id, { ...at, kind: "effectResult", outcome: { kind: "success", outputs: [] } } as unknown as JsonValue).catch(() => null);
          if (wait.id.elementId === "Pause") await host.arrive(id, { ...at, kind: "timerFire", logicalTimeMs: Number(/\d{10,}/u.exec(JSON.stringify(wait))?.[0]) } as unknown as JsonValue).catch((e: unknown) => { console.log(String(e), JSON.stringify(wait)); });
        }
      }
    }
    over = true;
    assert.deepEqual(load.book.troubles, []);
    assert.equal(load.book.journeys[0]?.lostMs, null);
    assert.notEqual(load.book.journeys[0]?.finishedMs, null);
    assert.equal((await host.hostView(ids[0]!)).view?.status, "completed");
  });
}
test("a model with Message names of its own is accepted beside the first", async () => {
  const population = createMemoryProcessHost({ taskQueue: "q" }).createPopulation("q", config);
  for (const suffix of ["", "-1", "-64"]) {
    const program = await ordinary("message", suffix);
    assert.ok(JSON.stringify(program).includes(`"${confirmed}${suffix}"`));
    const answer = await population.registerDeployment({ deploymentRequestId: `n${suffix}`, label: null, digest: `n${suffix}`, program });
    assert.ok("deploymentId" in answer, JSON.stringify(answer));
  }
});
test("the growing instance takes data until it is full, and the waiter is accepted", async () => {
  const host = createMemoryProcessHost({ taskQueue: "q" });
  const population = host.createPopulation("q", config);
  const program = await growing();
  const d = await population.registerDeployment({ deploymentRequestId: "g", label: null, digest: "g", program });
  assert.ok("deploymentId" in d, JSON.stringify(d));
  const w = await population.registerDeployment({ deploymentRequestId: "w", label: null, digest: "w", program: await waiter(confirmed, "Silent") });
  assert.ok("deploymentId" in w, JSON.stringify(w));
  const id = processInstanceWorkflowId("q", "g1");
  const started = await host.start({ workflowId: id, program, config, population: { population: "q", deploymentId: d.deploymentId }, start: startOf("g1") });
  assert.equal(started.outcome, "committed");
  let [activation, held, size] = [1, 0, 44_000];
  for (let at = 0; size > 1_000 && at < 60; at += 1) {
    const answer = await host.command(id, completionOf("g1", "Fill", activation, bulk(`d${String(at)}x`, size)));
    if (answer.outcome === "committed") { activation += 1; held += size; } else { assert.equal(answer.code, "host.capacity.state"); size = Math.floor(size / 2); }
  }
  assert.ok(held > 200_000, String(held));
  const { outcome } = await host.command(id, completionOf("g1", "Fill", activation, [{ name: "customer", value: { kind: "string", value: "x" } }]));
  assert.equal(outcome, "committed");
});

/** Starts of 60 a minute for five minutes, each finished after what `tookMs` says of its second. */
function invented(tookMs: (second: number) => number): Book {
  const book = new Book();
  for (let second = 0; second < 300; second += 1) {
    const [plannedMs, took] = [second * 1_000, tookMs(second)];
    const isDone = plannedMs + took < 300_000;
    book.journeys.push({ plannedMs, startedMs: plannedMs + 100, finishedMs: isDone ? plannedMs + took : null, lostMs: null });
    if (isDone) book.answers.push({ step: "message by key", fromMs: plannedMs, tookMs: took });
    else book.open.set({}, { step: "message by key", fromMs: plannedMs });
  }
  return book;
}
test("a steady rate holds, and a growing backlog or growing times do not", () => {
  assert.deepEqual(windowOf(invented(() => 8_000), 60_000, 300_000).whyNot, []);
  const growing = windowOf(invented((second) => 8_000 + second * 300), 60_000, 300_000);
  assert.equal(growing.held, false);
  assert.ok(growing.whyNot.some((why) => why.startsWith("message by key from")), JSON.stringify(growing.whyNot));
  assert.ok(growing.whyNot.some((why) => why.startsWith("under way from")), JSON.stringify(growing.whyNot));
  assert.equal(windowOf(invented((second) => second < 200 ? 8_000 : Infinity), 60_000, 300_000).held, false);
});
