/** The instances the engine itself fails to carry on, on the Incidents page: what an operator reads of each, and what is said where it is not known. */
import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";
import { test } from "node:test";

import type { PublicFailingInstance, PublicFailingInstances } from "@bpmn-lean/platform-contracts";
import { createElement } from "react";
import type { ComponentType } from "react";
import { renderToStaticMarkup } from "react-dom/server";
import { build } from "vite";

type View = Omit<PublicFailingInstances, "engine"> | "unknown" | null;
type Section = Readonly<{ view: View; openInstance?: (id: string) => void }>;

const dependencies = ["react/jsx-runtime", "react", "@bpmn-lean/platform-contracts", "@bpmn-lean/platform-ui-kit"] as const;
const { FailingInstancesSection, tellsFailingInstance } = await loadSection();

const line = (over: Partial<PublicFailingInstance> = {}): PublicFailingInstance => ({
  instance: { processInstanceId: "order-1", definition: { processId: "Order", version: 3 } } as PublicFailingInstance["instance"],
  start: false, reason: "failed", since: "2026-12-28T00:00:00.000Z", ...over,
});
const render = (view: View, openInstance?: (id: string) => void): string =>
  renderToStaticMarkup(createElement(FailingInstancesSection, { view, ...(openInstance === undefined ? {} : { openInstance }) })).replaceAll("<!-- -->", "");

test("a line tells the Process, the reason, since when and the instance, and the section what helps", () => {
  const html = render({ instances: [line()], unnamed: 0, more: false }, () => undefined);
  for (const text of ["<code>Order</code> version 3", "The engine failed at this step at least five times in a row.", "2026-12-28T00:00:00.000Z",
    "Open Process instance order-1", "goes on once the engine is repaired, or once its turn comes if it only waits for others", "terminate none before the log names it", "Cancel Process does not reach them", "can only be terminated in Temporal, and its work is then lost. If the release was changed since the instance began, terminate none. Go back to the release before if the log says of it “this release cannot continue it”, or after more than an hour.", "Which step it is cannot be told"]) {
    assert.ok(html.includes(text), text);
  }
  assert.doesNotMatch(html, /There are more|cannot name/u);
});

test("the two other reasons have their own words, and an unknown time is said", () => {
  const html = render({ instances: [line({ reason: "notFinished" }), line({ reason: "otherRelease", since: null })], unnamed: 0, more: true });
  // Temporal tells the end of the first attempt alone.
  assert.match(html, /An engine Worker did not finish this step in time, at least five times in a row\. That is no proof of a fault: .* an hour or longer until others are rebuilt\. The log of the engine Worker names most that fail by a cause of their own, but none over which the Worker itself died\./u);
  assert.match(html, /at least five times in a row\. The first time, its release could not continue what an earlier one began\./u);
  assert.match(html, />Not known</u);
  assert.match(html, /There are more than these/u);
});

test("an instance whose start is not confirmed is named and cannot be opened, for no page shows it", () => {
  const html = render({ instances: [line({ start: true })], unnamed: 0, more: false }, () => undefined);
  assert.match(html, /<code>order-1<\/code>, whose start is not confirmed/u);
  assert.match(html, /a new start would give a second one/u);
  assert.match(html, /Terminating it in Temporal is no way out/u);
  assert.doesNotMatch(html, /<button/u);
});

test("an instance the platform cannot name counts all the same", () => {
  const view = { instances: [], unnamed: 1, more: false };
  assert.match(render(view), /1 Process instance whose Process the platform cannot name/u);
  assert.equal(tellsFailingInstance(view), true);
});

test("no such instance shows nothing, and a question without an answer is no such answer", () => {
  for (const view of [null, { instances: [], unnamed: 0, more: false }]) {
    assert.equal(render(view), "");
    assert.equal(tellsFailingInstance(view), false);
  }
  assert.match(render("unknown"), /is not known, nor whether Messages and new starts stand still: the engine could not be asked/u);
});

async function loadSection(): Promise<Readonly<{ FailingInstancesSection: ComponentType<Section>; tellsFailingInstance: (view: View) => boolean }>> {
  const built = await build({
    configFile: false,
    logLevel: "silent",
    build: {
      minify: false,
      ssr: fileURLToPath(new URL("../src/failing-instances.tsx", import.meta.url)),
      target: "esnext",
      write: false,
      rollupOptions: { external: (id) => dependencies.includes(id as typeof dependencies[number]) },
    },
  });
  if (Array.isArray(built) || !("output" in built)) throw new Error("Unexpected failing instances build result.");
  const chunk = built.output.find((entry) => entry.type === "chunk");
  if (chunk === undefined) throw new Error("The failing instances test bundle is missing.");
  let runnable = chunk.code;
  for (const dependency of dependencies) {
    for (const quote of ["'", '"']) {
      runnable = runnable.replaceAll(`${quote}${dependency}${quote}`, JSON.stringify(import.meta.resolve(dependency)));
    }
  }
  return await import(`data:text/javascript;base64,${Buffer.from(runnable).toString("base64")}`) as Awaited<ReturnType<typeof loadSection>>;
}
