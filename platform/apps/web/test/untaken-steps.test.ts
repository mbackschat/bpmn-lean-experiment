/** The steps no Worker has taken on the Incidents page: what an operator reads of each handler, and what is said where it is not known. */
import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";
import { test } from "node:test";

import type { PublicUntakenHandler, PublicUntakenSteps } from "@bpmn-lean/platform-contracts";
import { createElement } from "react";
import type { ComponentType } from "react";
import { renderToStaticMarkup } from "react-dom/server";
import { build } from "vite";

const dependencies = ["react/jsx-runtime", "react", "@bpmn-lean/platform-contracts", "@bpmn-lean/platform-ui-kit"] as const;
const UntakenStepsSection = await loadSection();

const place = { processId: "Order", version: 3, calledProcessId: null, elementId: "Ship", among: false };
const line = (over: Partial<PublicUntakenHandler> = {}): PublicUntakenHandler => ({
  handler: { protocol: "urn:p", operation: "ship" }, reason: "notTaken", steps: 1, instances: 1, since: "2026-12-28T00:00:00.000Z",
  places: [place], morePlaces: 0, example: { processInstanceId: "order-1" } as PublicUntakenHandler["example"], ...over,
});
const render = (over: Partial<PublicUntakenSteps>, openInstance?: (id: string) => void): string => renderToStaticMarkup(createElement(UntakenStepsSection, {
  untaken: { handlers: [], moreHandlers: 0, unknownInstances: 0, ...over }, ...(openInstance === undefined ? {} : { openInstance }),
}));

test("a line says in how many of its instances something was done since, so that their steps may be over", () => {
  const single = (steps: number) => render({ handlers: [line({ steps, mayBeOverInstances: 1 })] });
  assert.ok(single(1).includes("This step may no longer be waiting."));
  assert.ok(single(3).includes("These steps may no longer be waiting."));
  const [all, some] = [2, 1].map((mayBeOverInstances) => render({ handlers: [line({ steps: 4, instances: 2, mayBeOverInstances })] }));
  assert.ok(all!.includes("The steps in 2 of these Process instances may no longer be waiting."));
  assert.ok(some!.includes("The steps in 1 of these Process instances may no longer be waiting."));
  assert.doesNotMatch(render({ handlers: [line()] }), /may no longer/u);
});

test("a line tells the handler, the reason, a minimum of steps, since when and where, and offers no operation", () => {
  const html = render({ handlers: [line({ steps: 4, instances: 2, places: [place, { ...place, elementId: "Zip", among: true }], morePlaces: 5 })] });
  for (const text of ["<code>ship</code> of <code>urn:p</code>", "No Worker has taken this step since it became due", "At least 4 steps in at least 2 Process instances",
    "2026-12-28T00:00:00.000Z", "<code>Ship</code> in <code>Order</code> version 3", "Perhaps <code>Zip</code>", "order-1"]) {
    assert.ok(html.includes(text), text);
  }
  assert.match(html, /and (?:<!-- -->)?5(?:<!-- -->)? more/u);
  assert.match(html, /may be missing, stopped or busy/u);
  assert.doesNotMatch(html, /<button|not known|incident|fail/iu);
});

test("a step of a called Process is told with that Process, so that nobody looks for it in the hosting one", () => {
  assert.match(render({ handlers: [line({ places: [{ ...place, calledProcessId: "Delivery" }] })] }).replaceAll("<!-- -->", ""),
    /<li><code>Ship<\/code> in called Process <code>Delivery<\/code>, in an instance of <code>Order<\/code> version 3<\/li>/u);
});

test("one step is a minimum too, a later attempt has its own words, and Scripts wait for no handler", () => {
  const html = render({ handlers: [line({ handler: null, reason: "nextAttemptNotTaken" })], moreHandlers: 2 });
  assert.match(html, /At least 1 step in at least 1 Process instance</u);
  assert.match(html, /No Worker has taken the next attempt of this Script/u);
  assert.match(html, />Scripts</u);
  assert.match(html, /And (?:<!-- -->)?2 more lines/u);
});

test("a Script that waits is told what can be the cause, which no missing Worker is, since one just answered for its instance", () => {
  const [script, handled] = [null, { protocol: "urn:p", operation: "ship" }].map((handler) => render({ handlers: [line({ handler })] }));
  assert.ok(script!.includes("No Worker has taken this Script since it became due. All Workers of the engine are busy with other Scripts, or one has only just started. Another engine Worker evaluates four more at a time."), script);
  assert.doesNotMatch(handled!, /Script/u);
});

test("a Script that Workers take without a process for it is told as that, under words that are true of it too", () => {
  const html = render({ handlers: [line({ handler: null, reason: "notBegun" })] }).replaceAll("&#x27;", "'");
  assert.ok(html.includes("This Script is taken again and again, but gets no process to evaluate it in. The Worker that took it may lack memory, or may not be allowed to start processes. The Worker's log names the reason."), html);
  assert.ok(html.includes("Steps waiting for a Worker or a service"), html);
  assert.doesNotMatch(html, /no Worker has taken/iu);
});

test("a service that does not answer is told as that, with a time that is only the latest, under words that are true of it too", () => {
  const html = render({ handlers: [line({ reason: "unanswered" })] }).replaceAll("&#x27;", "'");
  for (const text of ["This step's service is called again and again, but has not answered in time", "At least since <time", "Steps waiting for a Worker or a service",
    "or the service they call does not answer", "once a Worker begins it and the service it calls, if any, answers"]) assert.ok(html.includes(text), text);
  assert.doesNotMatch(html, /no Worker has taken|<button/iu);
  assert.doesNotMatch(render({ handlers: [line()] }), /At least since/u);
});

test("a step whose calls are lost with their program is told with what to do, and as one that need not be the cause", () => {
  const html = render({ handlers: [line({ reason: "workerLost" })] }).replaceAll("&#x27;", "'");
  const inOrder = ["This step was called at least five times without a result. At the last call that ended", "gave no sign of life any more",
    "Restart that program.", "this step need not be the cause", "in that program's own log", "Use Cancel Process only for an instance that is known to be the cause."];
  assert.deepEqual(inOrder.map((text) => html.indexOf(text)).toSorted((left, right) => left - right), inOrder.map((text) => html.indexOf(text)));
  for (const text of [...inOrder, "At least since <time", "or the Workers that take them are lost"]) assert.ok(html.includes(text), text);
  assert.doesNotMatch(html, /no Worker has taken|<button/iu);
});

test("what is not known is said, and claims neither that a step waits nor that none does", () => {
  const html = render({ unknownInstances: 3 });
  assert.match(html, /is not known for (?:<!-- -->)?3 Process instances/u);
  assert.doesNotMatch(html, /<table|may be missing|no steps/iu);
});

test("the instance that waits longest can be opened", () => {
  assert.match(render({ handlers: [line()] }, () => undefined), /<button[^>]* aria-label="Open Process instance order-1"[^>]*>order-1</u);
});

type Section = Readonly<{ untaken: PublicUntakenSteps; openInstance?: (id: string) => void }>;

async function loadSection(): Promise<ComponentType<Section>> {
  const built = await build({
    configFile: false,
    logLevel: "silent",
    build: {
      minify: false,
      ssr: fileURLToPath(new URL("../src/untaken-steps.tsx", import.meta.url)),
      target: "esnext",
      write: false,
      rollupOptions: { external: (id) => dependencies.includes(id as typeof dependencies[number]) },
    },
  });
  if (Array.isArray(built) || !("output" in built)) throw new Error("Unexpected untaken steps build result.");
  const chunk = built.output.find((entry) => entry.type === "chunk");
  if (chunk === undefined) throw new Error("The untaken steps test bundle is missing.");
  let runnable = chunk.code;
  for (const dependency of dependencies) {
    for (const quote of ["'", '"']) {
      runnable = runnable.replaceAll(`${quote}${dependency}${quote}`, JSON.stringify(import.meta.resolve(dependency)));
    }
  }
  const module = await import(`data:text/javascript;base64,${Buffer.from(runnable).toString("base64")}`) as { UntakenStepsSection: ComponentType<Section> };
  return module.UntakenStepsSection;
}
