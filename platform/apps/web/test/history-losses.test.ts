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
const unknown = (count: number): Recovery["unknown"] => ({ ...listed(count), since: count === 0 ? null : "2026-12-27T00:00:00.000Z" });
const recovery: Recovery = { atRisk: { instances: 0, oldestReadAt: null }, unknown: unknown(0), givenUp: listed(0) };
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

test("an unknown instance is told with its likely causes, since when, what to check first, and what holds if that is right", () => {
  const html = render(losses({ unknown: unknown(2) }));
  assert.match(html, /The engine does not know 2 Process instances whose end the platform has not read, the first since <time dateTime="2026-12-27T00:00:00\.000Z">/u);
  assert.match(html, /ended while the platform did not read it, and Temporal deleted it after its retention period, or somebody\s+deleted it there, or Temporal lost data, or the platform reaches another Temporal server or Namespace than before/u);
  assert.match(html, /Check that address first: while it is wrong, steps can be lost\.[\s\S]*reads on by itself,\s+at the latest after five minutes\. Until then, their history and the step metrics[\s\S]*If the\s+address is right, nothing brings the end of these instances back/u);
  assert.doesNotMatch(html, /Task Queue|lack steps/u);
});

test("a history that is no longer read is told apart from both, with what it means and that no command helps", () => {
  const html = render(losses({ givenUp: listed(1) }));
  assert.match(html, /no longer reads the history of 1 Process instance, because it contradicts what is stored or cannot be read\.[\s\S]*step metrics of their definition versions are not available\. The instances themselves are not affected\. There is no\s+command to read them again\. The log of the recovery Worker names the reason/u);
  assert.doesNotMatch(html, /does not know|can no longer reach/u);
});

test("each number names its first fifty instances, opens them, and says how many more there are", () => {
  for (const [view, title] of [[losses({ unknown: unknown(51) }), "the instances the engine does not know"], [losses({ givenUp: listed(51) }), "the instances that are no longer read"],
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
    [atRisk, true, true], [losses({ unknown: unknown(1) }), false, true], [losses({ givenUp: listed(1) }), false, false],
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
