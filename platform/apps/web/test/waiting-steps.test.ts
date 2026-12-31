/** The steps that are due and wait for a call to end, as the Incidents page tells them, over a list that a stand-in makes. */
import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";
import { test } from "node:test";

import type { PublicWaitingStep, PublicWaitingSteps } from "@bpmn-lean/platform-contracts";
import { createElement } from "react";
import type { ComponentType } from "react";
import { renderToStaticMarkup } from "react-dom/server";
import { build } from "vite";

const dependencies = ["react/jsx-runtime", "react", "@bpmn-lean/platform-contracts", "@bpmn-lean/platform-ui-kit"] as const;
const WaitingStepsSection = await loadSection();

const hostingInstance = { processInstanceId: "order-1", definition: { processId: "Order", version: 3 } } as PublicWaitingStep["hostingInstance"];
const run = (elementId: string, processInstanceId = "order-1", activation = 1) => ({ processInstanceId, elementId, activation });
/** In the reader's own zone, so that the words are the same wherever the test runs. */
const due = new Date(2020, 11, 31, 9, 12).toISOString();
const step = (over: Partial<PublicWaitingStep> = {}): PublicWaitingStep => ({
  hostingInstance, occurrence: run("remind"), stepName: "Remind warehouse", dueAt: due,
  awaitedSteps: [{ occurrence: run("book"), stepName: "Book carrier" }], moreAwaitedSteps: 0, ...over,
});
const render = (over: Partial<PublicWaitingSteps> = {}, openInstance?: (id: string) => void): string => renderToStaticMarkup(createElement(WaitingStepsSection, {
  waiting: { steps: [step()], moreSteps: 0, ...over }, ...(openInstance === undefined ? {} : { openInstance }),
}));
/** What a person reads. */
const words = (html: string): string => html.replaceAll("<!-- -->", "").replace(/<[^>]*>/gu, "").replaceAll("&#x27;", "'");

test("a waiting step is told with its name, its date, the call it waits for and what a person can do", () => {
  const html = render();
  assert.ok(words(html).includes("“Remind warehouse” was due on 31 December 2020 at 09:12 and waits. This instance has done very much while the service of “Book carrier” has not answered. It goes on once that call has ended. If it takes long, ask whoever runs the service, or end the instance with Cancel Process."), words(html));
  assert.match(html, new RegExp(`<time dateTime="${due}">`, "u"));
  assert.ok(words(html).includes("Process Order version 3, instance order-1"), words(html));
  // Automatic steps and repeats of failed ones wait too, so the words name no Timer, and no part of the host that runs them.
  assert.doesNotMatch(words(html), /timer|temporal|workflow|activity|incident/iu);
});

test("the date of this year is told without the year", () => {
  const thisYear = new Date(new Date().getFullYear(), 0, 2, 3, 4);
  assert.ok(words(render({ steps: [step({ dueAt: thisYear.toISOString() })] })).includes("was due on 2 January at 03:04 and waits."));
});

test("a step without a name is told by its ID, and several calls are told as several", () => {
  const several = step({ stepName: undefined as never, awaitedSteps: [{ occurrence: run("book"), stepName: "Book carrier" }, { occurrence: run("pay") }], moreAwaitedSteps: 0 });
  const text = words(render({ steps: [several] }));
  assert.ok(text.includes("remind was due on 31 December 2020 at 09:12 and waits. This instance has done very much while the services of “Book carrier” and pay have not answered. It goes on once those calls have ended. If it takes long, ask whoever runs the services, or end the instance with Cancel Process."), text);
  assert.match(render({ steps: [several] }), /<code>pay<\/code>/u);
  const crowded = step({ awaitedSteps: ["a", "b", "c"].map((id) => ({ occurrence: run(id) })) as unknown as PublicWaitingStep["awaitedSteps"], moreAwaitedSteps: 2 });
  assert.ok(words(render({ steps: [crowded] })).includes("while the services of a, b, c and 2 more have not answered."));
});

test("one step with several calls that have not ended is not told as one call", () => {
  const text = words(render({ steps: [step({ severalCalls: true })] }));
  assert.ok(text.includes("while the service of “Book carrier” has not answered. It goes on once those calls have ended."), text);
});

test("a step of a called Process names its instance, an entry that may be over says so, and the instance can be opened", () => {
  const called = step({ occurrence: run("remind", "called-9"), mayBeOver: true });
  const html = render({ steps: [called] }, () => undefined);
  assert.ok(words(html).includes("instance order-1 in called instance called-9"), words(html));
  assert.ok(words(html).includes("This step may no longer be waiting."));
  assert.match(html, /<button[^>]*aria-label="Open Process instance order-1"/u);
  assert.doesNotMatch(render(), /<button|may no longer/u);
});

test("what the list leaves out is counted", () => {
  assert.doesNotMatch(words(render()), /not listed/u);
  assert.ok(words(render({ moreSteps: 1 })).includes("And 1 more step waits that is not listed here."));
  assert.ok(words(render({ moreSteps: 12 })).includes("And 12 more steps wait that are not listed here."));
});

type Section = Readonly<{ waiting: PublicWaitingSteps; openInstance?: (processInstanceId: string) => void }>;

async function loadSection(): Promise<ComponentType<Section>> {
  const built = await build({
    configFile: false,
    logLevel: "silent",
    build: {
      minify: false,
      ssr: fileURLToPath(new URL("../src/waiting-steps.tsx", import.meta.url)),
      target: "esnext",
      write: false,
      rollupOptions: { external: (id) => dependencies.includes(id as typeof dependencies[number]) },
    },
  });
  if (Array.isArray(built) || !("output" in built)) throw new Error("Unexpected waiting steps build result.");
  const chunk = built.output.find((entry) => entry.type === "chunk");
  if (chunk === undefined) throw new Error("The waiting steps test bundle is missing.");
  let runnable = chunk.code;
  for (const dependency of dependencies) {
    for (const quote of ["'", '"']) {
      runnable = runnable.replaceAll(`${quote}${dependency}${quote}`, JSON.stringify(import.meta.resolve(dependency)));
    }
  }
  const module = await import(`data:text/javascript;base64,${Buffer.from(runnable).toString("base64")}`) as { WaitingStepsSection: ComponentType<Section> };
  return module.WaitingStepsSection;
}
