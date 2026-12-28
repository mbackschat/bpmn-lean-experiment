/** The histories that lack steps or may come to, on the Incidents page: what an operator reads, and what is said where it is not known. */
import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";
import { test } from "node:test";

import type { PublicHistoryLosses } from "@bpmn-lean/platform-contracts";
import { createElement } from "react";
import type { ComponentType } from "react";
import { renderToStaticMarkup } from "react-dom/server";
import { build } from "vite";

type View = PublicHistoryLosses | "unknown" | null;

const dependencies = ["react/jsx-runtime", "react", "@bpmn-lean/platform-contracts"] as const;
const { HistoryLossesSection, tellsHistoryLoss } = await loadSection();

const day = 86_400_000;
const losses = (over: Partial<PublicHistoryLosses> = {}): PublicHistoryLosses =>
  ({ withGap: 0, atRisk: { instances: 0, oldestReadAt: null }, retentionMs: 7 * day, ...over });
const render = (view: View): string => renderToStaticMarkup(createElement(HistoryLossesSection, { view })).replaceAll("<!-- -->", "");

test("the warning tells how many histories may come to lack steps, since when, for how long there is time and what to do", () => {
  const html = render(losses({ atRisk: { instances: 1_200, oldestReadAt: "2026-12-28T00:00:00.000Z" } }));
  for (const text of ["1,200 Process instances may soon lack steps", "more than 84 hours ago", "2026-12-28T00:00:00.000Z", "Temporal keeps steps for 7 days",
    "Check that a recovery Worker of Product 2 is running"]) assert.ok(html.includes(text), text);
  assert.doesNotMatch(html, /can no longer reach|Local mode/u);
});

test("a retention period nobody knows is said to be assumed, and an unknown time is left out", () => {
  const html = render(losses({ retentionMs: null, atRisk: { instances: 1, oldestReadAt: null } }));
  assert.match(html, /1 Process instance may soon lack steps\. Product 2 last read the whole history more than 12 hours ago\. For how long Temporal keeps steps is not known, so one day is assumed\./u);
});

test("the histories with a gap are counted beside it, and the highest number says that there may be more", () => {
  const html = render(losses({ withGap: 10_000 }));
  assert.match(html, /10,000 Process instances or more lack steps that Product 2 can no longer reach\. Nothing brings them back/u);
  assert.doesNotMatch(html, /may soon/u);
});

test("local mode says that it does not warn", () => {
  assert.match(render(losses({ withGap: 1, atRisk: null })), /Local mode does not tell in advance/u);
});

test("no loss shows nothing, and a question without an answer is no such answer", () => {
  for (const view of [null, losses(), losses({ atRisk: null })]) {
    assert.equal(render(view), "");
    assert.equal(tellsHistoryLoss(view), false);
  }
  assert.match(render("unknown"), /is not known: Product 2 could not read it/u);
});

async function loadSection(): Promise<Readonly<{ HistoryLossesSection: ComponentType<Readonly<{ view: View }>>; tellsHistoryLoss: (view: View) => boolean }>> {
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
