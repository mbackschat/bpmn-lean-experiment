/** The histories that lack steps or may come to, on the Incidents page: what an operator reads, and what is said where it is not known. */
import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";
import { test } from "node:test";

import type { PublicHistoryInstances, PublicHistoryLosses } from "@bpmn-lean/platform-contracts";
import { createElement } from "react";
import type { ComponentType } from "react";
import { renderToStaticMarkup } from "react-dom/server";
import { build } from "vite";

type View = PublicHistoryLosses | "unknown" | null;
type Recovery = NonNullable<PublicHistoryLosses["recovery"]>;

const dependencies = ["react/jsx-runtime", "react", "@bpmn-lean/platform-contracts", "@bpmn-lean/platform-ui-kit"] as const;
const { HistoryLossesSection, asksForAction, mayLoseSteps } = await loadSection();

const day = 86_400_000;
const listed = (count: number): PublicHistoryInstances => ({
  count, first: Array.from({ length: Math.min(count, 50) }, (_, index) => ({ processInstanceId: `order-${index + 1}`, definition: { processId: "Order", version: 3 } })) as unknown as PublicHistoryInstances["first"],
});
const recovery: Recovery = { atRisk: { instances: 0, oldestReadAt: null }, unknown: listed(0), givenUp: listed(0) };
const losses = (over: Partial<Recovery> = {}, rest: Partial<PublicHistoryLosses> = {}): PublicHistoryLosses =>
  ({ withGap: listed(0), recovery: { ...recovery, ...over }, retentionMs: 7 * day, ...rest });
const render = (view: View, openInstance?: (id: string) => void): string =>
  renderToStaticMarkup(createElement(HistoryLossesSection, { view, ...(openInstance === undefined ? {} : { openInstance }) })).replaceAll("<!-- -->", "");

test("the warning tells how many histories may come to lack steps, since when, until when there is time and what to do", (context) => {
  context.mock.timers.enable({ apis: ["Date"], now: Date.parse("2026-12-31T12:00:00.000Z") });
  const warning = losses({ atRisk: { instances: 1_200, oldestReadAt: "2026-12-28T00:00:00.000Z" } });
  const html = render(warning);
  for (const text of ["1,200 Process instances may soon lack steps. ", "more than 3 days and 12 hours ago", 'dateTime="2026-12-28T00:00:00.000Z"',
    'Steps can be lost from <time dateTime="2027-01-04T00:00:00.000Z">', "Temporal keeps older steps of a running instance for 7 days.",
    "Check that a recovery Worker of the platform is running", "named among the steps the engine fails to carry out is counted here too"]) assert.ok(html.includes(text), text);
  assert.match(html, /<time dateTime="2027-01-04T00:00:00\.000Z">[^<]*(?:GMT|UTC|[A-Z]{3,4})[^<]*<\/time>, on\./u, "the deadline names its zone");
  assert.doesNotMatch(html, /can no longer reach|Local mode|Product 2/u);
  context.mock.timers.setTime(Date.parse("2027-01-04T00:00:00.000Z"));
  assert.match(render(warning), /1,200 Process instances may already lack steps\.[\s\S]*Steps can be lost since <time dateTime="2027-01-04T00:00:00\.000Z">[^<]*<\/time>\./u);
});

test("a retention period nobody knows is said to be assumed, and no deadline is told where the last reading is unknown", () => {
  const html = render(losses({ atRisk: { instances: 1, oldestReadAt: null } }, { retentionMs: null }));
  assert.match(html, /1 Process instance may soon lack steps\. The platform last read the whole history more than 12 hours ago\. For how long Temporal keeps older steps of a running instance is not known, so one day is assumed\./u);
  assert.doesNotMatch(html, /can be lost/u);
});

test("an instance the engine does not know is not called lost: the address is checked first, and it is read on by itself", () => {
  const html = render(losses({ unknown: listed(2) }));
  assert.match(html, /The engine does not know 2 Process instances[\s\S]*Temporal lost data[\s\S]*another Temporal server, Namespace or Task Queue[\s\S]*Check that address first\.[\s\S]*reads on by itself, at the latest after five minutes/u);
  assert.doesNotMatch(html, /lack|brings/u);
});

test("a history that is no longer read is told apart from both, with where the reason is", () => {
  const html = render(losses({ givenUp: listed(1) }));
  assert.match(html, /no longer reads the history of 1 Process instance, because it contradicts what is stored or cannot be read\.[\s\S]*nothing brings them back by itself\. The log of the recovery Worker names the reason/u);
  assert.doesNotMatch(html, /does not know|can no longer reach/u);
});

test("each number names its first fifty instances, opens them, and says how many more there are", () => {
  for (const [view, title] of [[losses({ unknown: listed(51) }), "the instances the engine does not know"], [losses({ givenUp: listed(51) }), "the instances that are no longer read"],
    [losses({}, { withGap: listed(51) }), "the instances that lack steps"]] as const) {
    const html = render(view, () => undefined);
    assert.ok(html.includes(`Show ${title}`), title);
    assert.equal(html.match(/Open Process instance order-/gu)?.length, 50);
    assert.match(html, /<code>Order<\/code> version 3/u);
    assert.match(html, />And 1 more\.</u);
  }
  assert.doesNotMatch(render(losses({}, { withGap: listed(50) })), /more\.<|Open Process instance/u);
  assert.match(render(losses({}, { withGap: listed(10_000) })), /The history of 10,000 Process instances or more lacks steps[\s\S]*And at least 9,950 more\./u);
});

test("local mode says that it does not warn", () => {
  assert.match(render(losses({}, { withGap: listed(1), recovery: null })), /can no longer reach[\s\S]*Local mode does not tell in advance/u);
});

test("no loss shows nothing, and a question without an answer is no such answer", () => {
  for (const view of [null, losses(), losses({}, { recovery: null })]) assert.equal(render(view), "");
  assert.match(render("unknown"), /is not known: the platform could not read it/u);
});

test("only what can still be lost has a deadline, and only that and an unknown instance ask for something to be done", () => {
  const atRisk = losses({ atRisk: { instances: 1, oldestReadAt: null } });
  const views: readonly (readonly [View, boolean, boolean])[] = [
    [atRisk, true, true], [losses({ unknown: listed(1) }), false, true], [losses({ givenUp: listed(1) }), false, false],
    [losses({}, { withGap: listed(1) }), false, false], [losses({}, { withGap: listed(1), recovery: null }), false, false], ["unknown", false, false], [null, false, false],
  ];
  for (const [view, urgent, asks] of views) assert.deepEqual([mayLoseSteps(view), asksForAction(view)], [urgent, asks]);
});

async function loadSection(): Promise<Readonly<{
  HistoryLossesSection: ComponentType<Readonly<{ view: View; openInstance?: (id: string) => void }>>;
  asksForAction: (view: View) => boolean;
  mayLoseSteps: (view: View) => boolean;
}>> {
  const built = await build({
    configFile: false,
    logLevel: "silent",
    build: {
      minify: false,
      ssr: fileURLToPath(new URL("../src/history-losses.tsx", import.meta.url)),
      target: "esnext",
      write: false,
      rollupOptions: { external: (id) => dependencies.includes(id as typeof dependencies[number]) },
    },
  });
  if (Array.isArray(built) || !("output" in built)) throw new Error("Unexpected history losses build result.");
  const chunk = built.output.find((entry) => entry.type === "chunk");
  if (chunk === undefined) throw new Error("The history losses test bundle is missing.");
  let runnable = chunk.code;
  for (const dependency of dependencies) {
    for (const quote of ["'", '"']) {
      runnable = runnable.replaceAll(`${quote}${dependency}${quote}`, JSON.stringify(import.meta.resolve(dependency)));
    }
  }
  return await import(`data:text/javascript;base64,${Buffer.from(runnable).toString("base64")}`) as Awaited<ReturnType<typeof loadSection>>;
}
