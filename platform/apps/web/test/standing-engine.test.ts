/** What an operator reads on the Incidents page when the engine fails at its own work, which all instances share. */
import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";
import { test } from "node:test";

import { EnginePart, EngineStandCause, FailingInstanceReason, type PublicEngineStand, type PublicFailingInstances, type PublicStandingEnginePart } from "@bpmn-lean/platform-contracts";
import { createElement } from "react";
import type { ComponentType } from "react";
import { renderToStaticMarkup } from "react-dom/server";
import { build } from "vite";

type View = PublicFailingInstances | "unknown" | null;

const dependencies = ["react/jsx-runtime", "react", "@bpmn-lean/platform-contracts", "@bpmn-lean/platform-ui-kit"] as const;
const { StandingEngineSection, tellsStandingEngine } = await loadSection();

const part = (over: Partial<PublicStandingEnginePart> = {}): PublicStandingEnginePart =>
  ({ part: "ingress", reason: "failed", count: 1, since: "2026-12-28T00:00:00.000Z", ...over });
type Ingress = PublicFailingInstances["engine"]["ingress"];
const standing = (parts: readonly PublicStandingEnginePart[], more = false, ingress: Ingress = { known: true, stands: [], waiting: null, cutSignals: [], failedSignals: [], unansweredMessages: [], unansweredSince: null }): View =>
  ({ instances: [], unnamed: 0, more: false, engine: { parts, more, ingress } });
const saying = (...stands: readonly PublicEngineStand[]): View => standing([], false, { known: true, stands, waiting: null, cutSignals: [], failedSignals: [], unansweredMessages: [], unansweredSince: null });
const render = (view: View, openInstance?: (processInstanceId: string) => void): string =>
  renderToStaticMarkup(createElement(StandingEngineSection, { view, ...(openInstance === undefined ? {} : { openInstance }) })).replaceAll("<!-- -->", "");
const instance = { processInstanceId: "order-1", definition: { processId: "Order", version: 3, sourceDigest: "a".repeat(64), deploymentId: "d" } } as unknown as NonNullable<Extract<PublicEngineStand, { cause: "instanceSilent" }>["instance"]>;
/** One stand of each cause, without a time where the engine may keep none. */
const standOf = (cause: EngineStandCause): PublicEngineStand => cause === EngineStandCause.InstanceSilent ? { cause, since: "2026-12-28T00:00:00.000Z", asked: "look", instance, others: 0, message: null } : { cause, since: null };

test("a standing ingress is told in plain words, with the reason, since when, and what an operator can and must not do", () => {
  const html = render(standing([part()]));
  for (const text of ["Messages and new starts stand still", "The entrance for Messages, Signals, Timer starts and new deployments", "Every Message, Signal, Timer start and new deployment.",
    "The engine failed at this step at least five times in a row.", "2026-12-28T00:00:00.000Z", "tries again by itself", "The log of the engine Worker tells the cause",
    "first stop all engine Workers of the present one. Then start", "Never run both at once", "Do not end or reset any of this in Temporal", "loses what was not taken yet"]) {
    assert.ok(html.replaceAll(/\s+/gu, " ").includes(text), text);
  }
  assert.doesNotMatch(html, /There are more|of its kind|<button/u);
  assert.equal(tellsStandingEngine(standing([part()])), true);
});

test("each part has its own words for what waits for it, and many of a kind are one line with their number", () => {
  const texts = Object.values(EnginePart).map((kind) => render(standing([part({ part: kind })])));
  assert.equal(new Set(texts).size, texts.length);
  const html = render(standing([part({ part: "keyShard", count: 49, since: null }), part({ part: "keyShard", reason: FailingInstanceReason.OtherRelease })], true));
  assert.match(html, /, 49 of its kind/u);
  assert.match(html, />Not known</u);
  assert.match(html, /its release could not continue what an earlier one began/u);
  assert.match(html, /There are more than these/u);
});

test("an engine that goes on shows nothing, and of a question without an answer the section of the instances tells", () => {
  for (const view of [null, "unknown" as const, standing([])]) {
    assert.equal(render(view), "");
    assert.equal(tellsStandingEngine(view), false);
  }
});

test("an engine that fails at no step and stands all the same says why, since when where it knows it, and what helps", () => {
  const read = (view: View) => render(view).replaceAll(/\s+/gu, " ");
  const step = read(saying({ cause: "stepWaits", since: "2026-12-28T00:00:00.000Z" }));
  assert.match(step, /Messages and new starts stand still.*has taken more than 15 minutes\.<\/strong> It began at <time dateTime="2026-12-28T00:00:00\.000Z">.*first stop all engine Workers/u);
  assert.doesNotMatch(step, /<table|own steps below|not known/u);
  assert.match(step, /names the Workflow that did not answer\. Where it tells only that its time ran out, its input names the number of the record/u);
  const gone = read(saying({ cause: "gone", since: null }));
  assert.match(gone, /Cancel Process included, is not confirmed if it changes/u);
  assert.match(gone, /Check the address, the Namespace and the Task Queue first\..*whether the engine ever took a definition version of this environment.*If it did, make no new engine.*Put back Temporal and the platform(?:'|&#x27;)s database together, each from its backup, the platform(?:'|&#x27;)s from the older one.*Putting back everything.*If it never did.*create-population/u,
    "a new engine is no way back for an environment whose Temporal was emptied");
  const lost = read(saying({ cause: "shardLost", since: null }));
  assert.match(lost, /Reset that one alone, to its last Workflow Task and without leaving out Updates.*Beyond that, do not end or reset/u);
  assert.doesNotMatch(lost, /first stop all engine Workers|It began/u);
  assert.equal(new Set(Object.values(EngineStandCause).map((cause) => read(saying(standOf(cause))))).size, Object.values(EngineStandCause).length);
  assert.equal(tellsStandingEngine(saying({ cause: "gone", since: null })), true);
});

test("an instance that the engine waits for is named with the way to its page, how many more there are, and what a person can do", () => {
  const silent = standOf("instanceSilent") as Extract<PublicEngineStand, { cause: "instanceSilent" }>;
  const read = (stand: PublicEngineStand, opens = true) => render(saying(stand), opens ? () => undefined : undefined).replaceAll(/\s+/gu, " ");
  const one = read(silent);
  for (const text of ["Messages and new starts stand still", "The engine waits for an instance that does not answer:", "<code>Order</code> version 3", "Open Process instance order-1",
    '<time dateTime="2026-12-28T00:00:00.000Z">', "First wait: an instance also answers late after a new start of the engine Workers, or while they have much to do.", "goes on by itself", "at least ten minutes and later if there are many, or sooner if it gave another one up within the last hour",
    "If a Signal asks an instance that only waits to be rebuilt after a restart of the engine Worker, this can take about an hour, and longer if very many wait.", "ten minutes at most for each silent instance and so longer if there are many",
    "Until the instance answers, Cancel Process on its page gets no answer either.", "is refused once the engine gives one up: send it again as a new one once the instance answers.", "a Signal that an instance sent",
    "If this page still names the same instance alone after an hour, the platform’s backup and restore guide says what helps.",
    "If the present release cannot continue the instance, the log of the engine Worker says so.", "which is not supported. Only then go back to the release before", "first stop all engine Workers of the present one"]) assert.ok(one.includes(text), text);
  assert.ok(one.indexOf("First wait") < one.indexOf("go back to the release"), "nobody changes a release before they waited");
  assert.doesNotMatch(one, /at least \d+ more|15 minutes/u);
  assert.match(read({ ...silent, others: 1 }), /and at least 1 more that does not answer/u);
  assert.match(read({ ...silent, others: 1_200 }), /and at least 1,200 more that do not answer/u);
  assert.match(read({ ...silent, instance: null }, false), /An instance that the platform cannot name/u);
  assert.doesNotMatch(one, /waits for this/u, "a Signal waits");
  const process = { processId: "Payment", version: 2 };
  for (const [message, text] of [[{ process, messageId: "Message_Paid" }, "Message <code>Message_Paid</code> of <code>Payment</code> version 2 waits for this."],
    [{ process, messageId: null }, "A Message of <code>Payment</code> version 2 waits for this."], [{ process: null, messageId: null }, "A Message waits for this."]] as const) assert.ok(read({ ...silent, message }).includes(text), text);
  assert.equal(tellsStandingEngine(saying(silent)), true, "the page is not empty");
});

test("an instance that does not confirm what it was handed, or its start, is named with advice that harms nobody, since nobody can tell whether it took it", () => {
  const silent = standOf("instanceSilent") as Extract<PublicEngineStand, { cause: "instanceSilent" }>;
  const message = { process: { processId: "Payment", version: 2 }, messageId: "Message_Paid" };
  const read = (over: Partial<typeof silent>) => render(saying({ ...silent, ...over }), () => undefined).replaceAll(/\s+/gu, " ");
  const paid = "Message <code>Message_Paid</code> of <code>Payment</code> version 2";
  const unnamed = ["The platform has no record of it yet, so it cannot name it.", "<code>startPopulation</code> of the Workflow <code>runPopulationIngress</code>", "its last heartbeat holds the Workflow ID"];
  const untouched = ["do not start another in its place, and do not terminate it", "to whoever maintains the engine"];
  for (const [over, texts] of [
    [{ asked: "delivery", message }, ["The engine handed something to an instance that does not confirm it:", `It is ${paid}.`, "whether it took the Message, so do not send it again", "Cancel Process on its page gets no answer"]],
    [{ asked: "delivery" }, ["The engine handed something to an instance that does not confirm it:", "It is a Signal.", "whether it took the Signal, so do not send it again"]],
    // The platform has no record of an instance that the engine starts before it began, except where the engine lost what it knew.
    [{ asked: "start", message, instance: null }, ["The engine began an instance that does not confirm its start.", `${paid} starts it.`, ...unnamed, ...untouched]],
    [{ asked: "start", instance: null }, ["The engine began an instance that does not confirm its start.", "A Signal, a Timer or a Condition starts it.", ...unnamed, ...untouched]],
    [{ asked: "start", message }, ["The engine began an instance that does not confirm its start:", `${paid} starts it.`, "may name it with a reason", ...untouched]],
  ] as const) {
    const html = read(over);
    const known = "instance" in over ? [] : ["<code>Order</code> version 3", "Open Process instance order-1", "Steps the engine fails to carry out"];
    for (const text of [...known, '<time dateTime="2026-12-28T00:00:00.000Z">', "Look at once: everything behind it waits, and the engine does not give it up by itself.",
      "Wait only if the engine Workers were just started, or if their log says that others are being rebuilt", ...texts]) assert.ok(html.includes(text), text);
    if ("instance" in over) assert.doesNotMatch(html, /Steps the engine fails|cannot name\.|Open Process instance|undefined/u, "nothing sends the reader to a name that no part of the page has");
    assert.doesNotMatch(html, /First wait|gives it up|send it again as a new one|somebody who runs Temporal can terminate|15 minutes|To change the release/u);
    const advice = /<p>(Look at once.*?)<\/p>/u.exec(html)?.[1] ?? assert.fail("no advice");
    assert.ok(advice.split(" ").length <= 120, String(advice.split(" ").length));
  }
  assert.doesNotMatch(read({ asked: "start" }), /Message_Paid|Message starts it/u, "a Timer or a Signal starts it");
});

test("an engine that stands tells by what a completion without an answer is known to count, and of which tasks that is so", () => {
  for (const view of [saying({ cause: "gone", since: null }), standing([part({ part: "registryShard" })])]) {
    assert.match(render(view).replaceAll(/\s+/gu, " "), /Completing a task may get no answer:.*and after that for every task of the same instance\..*after 24 seconds that the end is still open.*list of tasks, opened in another window, is only a hint:.*next one of a loop.*record in History has the same ID as its Command ID, the completion counts\./u);
  }
});

test("an engine that did not answer is not said to go on, unless its failing entrance says why it cannot", () => {
  const silent = { known: false, stands: [], waiting: null, cutSignals: [], failedSignals: [], unansweredMessages: [], unansweredSince: null };
  const html = render(standing([], false, silent));
  assert.match(html, /Whether Messages and new starts go on is not known.*none of its Workers runs.*release cannot continue what an earlier one began.*log of the engine Worker/su);
  assert.doesNotMatch(html, /stand still/u);
  assert.equal(tellsStandingEngine(standing([], false, silent)), false);
  assert.match(render(standing([part({ part: "keyShard" })], false, silent)), /stand still.*is not known/su);
  assert.doesNotMatch(render(standing([part()], false, silent)), /go on is not known/u);
});

async function loadSection(): Promise<Readonly<{ StandingEngineSection: ComponentType<Readonly<{ view: View; openInstance?: (processInstanceId: string) => void }>>; tellsStandingEngine: (view: View) => boolean }>> {
  const built = await build({
    configFile: false,
    logLevel: "silent",
    build: {
      minify: false,
      ssr: fileURLToPath(new URL("../src/standing-engine.tsx", import.meta.url)),
      target: "esnext",
      write: false,
      rollupOptions: { external: (id) => dependencies.includes(id as typeof dependencies[number]) },
    },
  });
  if (Array.isArray(built) || !("output" in built)) throw new Error("Unexpected standing engine build result.");
  const chunk = built.output.find((entry) => entry.type === "chunk");
  if (chunk === undefined) throw new Error("The standing engine test bundle is missing.");
  let runnable = chunk.code;
  for (const dependency of dependencies) {
    for (const quote of ["'", '"']) {
      runnable = runnable.replaceAll(`${quote}${dependency}${quote}`, JSON.stringify(import.meta.resolve(dependency)));
    }
  }
  return await import(`data:text/javascript;base64,${Buffer.from(runnable).toString("base64")}`) as Awaited<ReturnType<typeof loadSection>>;
}
