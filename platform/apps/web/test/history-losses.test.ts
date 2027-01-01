/** The histories that lack steps or may come to, on the Incidents page: what an operator reads, and what is said where it is not known. */
import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";
import { test } from "node:test";

import type { ActionHistoryIndexLoss, PublicHistoryInstances, PublicHistoryLosses } from "@bpmn-lean/platform-contracts";
import { createElement } from "react";
import type { ComponentType } from "react";
import { renderToStaticMarkup } from "react-dom/server";
import { build } from "vite";

type View = PublicHistoryLosses | "unknown" | null;
type Recovery = NonNullable<PublicHistoryLosses["recovery"]>;

const dependencies = ["react/jsx-runtime", "react", "@bpmn-lean/platform-contracts", "@bpmn-lean/platform-ui-kit"] as const;
const { HistoryLossesSection, mayLoseSteps } = await loadSection();

const day = 86_400_000;
const listed = (count: number): PublicHistoryInstances => ({
  count, first: Array.from({ length: Math.min(count, 50) }, (_, index) => ({ processInstanceId: `order-${index + 1}`, definition: { processId: "Order", version: 3 } })) as unknown as PublicHistoryInstances["first"],
});
const recovery: Recovery = { atRisk: { instances: 0, oldestReadAt: null }, givenUp: listed(0), actionHistory: { checkedAt: null, isLate: false } };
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

test("a history that is no longer read is told apart from one that lacks steps, with what it means and that no command helps", () => {
  const html = render(losses({ givenUp: listed(1) }));
  assert.match(html, /no longer reads the whole history of 1 Process instance, because it contradicts what is stored or cannot be read\.\s+Their history and the step metrics of their definition versions may not be available\. The instances themselves are not affected\. There is no\s+command to read them again\. The log of the recovery Worker names the reason/u);
  assert.doesNotMatch(html, /can no longer reach/u);
});

test("each number names its first fifty instances, opens them, and says how many more there are", () => {
  for (const [view, title] of [[losses({ givenUp: listed(51) }), "the instances that are no longer read whole"],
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

test("an instance whose record cannot be read is counted and told as missing, and the others stay", () => {
  const damaged = (count: number, unnamed: number): PublicHistoryInstances => ({ count, first: listed(Math.min(count, 50) - unnamed).first, unnamed });
  const missing = /1 Process instance is missing here, because the platform cannot read its record\. Tell whoever runs the platform: the log of the platform server names what is missing\./u;
  for (const view of [losses({ givenUp: damaged(3, 1) }), losses({}, { withGap: damaged(3, 1) })]) {
    const html = render(view, () => undefined);
    assert.match(html, missing);
    assert.match(html, /3 Process instances/u);
    assert.equal(html.match(/Open Process instance order-/gu)?.length, 2);
    assert.doesNotMatch(html, /more\.</u, "the missing one is told once");
  }
  const alone = render(losses({}, { withGap: damaged(1, 1) }));
  assert.match(alone, /The history of 1 Process instance lacks steps/u);
  assert.match(alone, missing);
  assert.doesNotMatch(alone, /Show the instances|<table/u, "no list without an entry");
  assert.match(render(losses({}, { withGap: damaged(60, 50) })), /And 10 more\.<[\s\S]*50 Process instances are missing here/u);
});

test("local mode says that it does not warn", () => {
  assert.match(render(losses({}, { withGap: listed(1), recovery: null })), /can no longer reach[\s\S]*Local mode does not tell in advance/u);
});

test("the daily check of the action history tells what it found, and nothing where it found nothing in time", () => {
  const check = { checkedAt: "2027-01-02T03:12:00.000Z", isLate: false, isCompared: true, entries: 1_200, damaged: 2, missing: 1, unmarked: 0, indexLosses: [] as readonly ActionHistoryIndexLoss[], uncountedTables: [] as readonly string[] };
  const text = (over: Partial<typeof check>) => render(losses({ actionHistory: { ...check, ...over } })).replaceAll(/<[^>]*>/gu, "").replaceAll(/\s+/gu, " ");
  assert.match(text({}), /The last check of the action history, at .*, found 2 damaged entries and 1 missing among 1,200\. The history marks them in their place and shows all others/u);
  assert.match(text({ damaged: 1, missing: 0 }), /found 1 damaged entry among 1,200\./u);
  assert.match(text({ damaged: 0, missing: 3 }), /found 3 missing entries among 1,200\./u);
  assert.match(text({ damaged: 1_300, missing: 0, unmarked: 300 }), /in their place and shows all others\. It marks and counts 300 of them only where a page reaches them, because there are more than 1,000\. Every action goes on\./u);
  assert.match(text({ isCompared: false }), /could not compare the two records that the platform keeps of each action: how far one of them goes is lost or cannot be read/u);
  assert.match(text({ isLate: true, damaged: 0, missing: 0 }), /was last checked at .*, which should happen every day\. Check that a recovery Worker of the platform is running/u);
  assert.equal(text({ damaged: 0, missing: 0 }), "");
  const sink = "bpmn_platform.audit_work_events";
  const ofIndexes = text({ damaged: 0, missing: 0, indexLosses: [
    { index: "bpmn_platform.audit_work_actor_ordinal_idx", table: sink, entries: 4_960 }, { index: "bpmn_platform.audit_work_host_ordinal_idx", table: sink, entries: null },
    { index: "bpmn_platform.work_audit_outbox_host_ordinal_idx", table: "bpmn_platform.work_audit_outbox", entries: 1 },
  ] });
  assert.ok(ofIndexes.includes("counted the entries through each index. bpmn_platform.audit_work_actor_ordinal_idx lacks 4,960 entries. bpmn_platform.audit_work_host_ordinal_idx cannot be used or read. bpmn_platform.work_audit_outbox_host_ordinal_idx lacks 1 entry. A history that shows a selection, as of one person or one instance, can lack entries without a mark."), ofIndexes);
  assert.ok(ofIndexes.includes("stand still: REINDEX TABLE bpmn_platform.audit_work_events; REINDEX TABLE bpmn_platform.work_audit_outbox;"), ofIndexes);
  assert.ok(ofIndexes.includes("Have the disk of the database checked"), ofIndexes);
  const uncounted = text({ damaged: 0, missing: 0, uncountedTables: [sink, "bpmn_platform.work_audit_outbox"] });
  assert.match(uncounted, /could not count the entries through each index of bpmn_platform\.audit_work_events and bpmn_platform\.work_audit_outbox, because the database cannot read an entry there\. Until a check after the repair/u);
  assert.ok(uncounted.includes("Have the disk of the database checked"), uncounted);
  const before = (isLate: boolean) => render(losses({ actionHistory: { checkedAt: null, isLate } })).replaceAll(/\s+/gu, " ");
  assert.equal(before(false), "");
  assert.match(before(true), /A check of the action history began more than two days ago, and none has ended yet, which should happen every day\. Check that a recovery Worker/u);
});

test("no loss shows nothing, and a question without an answer is no such answer", () => {
  for (const view of [null, losses(), losses({}, { recovery: null })]) assert.equal(render(view), "");
  assert.match(render("unknown"), /is not known: the platform could not read it/u);
});

test("only what can still be lost has a deadline", () => {
  const atRisk = losses({ atRisk: { instances: 1, oldestReadAt: null } });
  assert.equal(mayLoseSteps(atRisk), true);
  for (const view of [losses({ givenUp: listed(1) }), losses({}, { withGap: listed(1) }), losses({}, { withGap: listed(1), recovery: null }), "unknown", null] as const) assert.equal(mayLoseSteps(view), false);
});

async function loadSection(): Promise<Readonly<{
  HistoryLossesSection: ComponentType<Readonly<{ view: View; openInstance?: (id: string) => void }>>;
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
