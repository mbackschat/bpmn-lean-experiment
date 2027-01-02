/** Which engine the platform works with, on the Incidents page: what an operator reads where Temporal shows it, another one, none or nothing. */
import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";
import { test } from "node:test";

import type { PublicEnginePopulation } from "@bpmn-lean/platform-contracts";
import { createElement } from "react";
import type { ComponentType } from "react";
import { renderToStaticMarkup } from "react-dom/server";
import { build } from "vite";

import { privateFactPaths } from "@bpmn-lean/platform-contracts/testing";

type View = PublicEnginePopulation | "unknown" | null;

const dependencies = ["react/jsx-runtime", "react", "@bpmn-lean/platform-contracts", "@bpmn-lean/platform-ui-kit"] as const;
const { EnginePopulationSection, tellsForeignEngine } = await loadSection();

const known = {
  recordedAt: "2026-12-01T00:00:00.000Z", sameSince: "2026-12-02T00:00:00.000Z", seenAt: "2026-12-04T00:00:00.000Z", olderSince: null,
};
const same = { look: "same", hasRegisteredVersion: true, known } as const;
const fresh = { ...same, hasRegisteredVersion: false } as const;
const away = { ...known, sameSince: null };
const render = (view: View): string => renderToStaticMarkup(createElement(EnginePopulationSection, { view })).replaceAll("<!-- -->", "");

test("the engine that is found is told with the time since when it is known and where to compare it, without an alarm", () => {
  const html = render(fresh);
  for (const text of ["The platform found the engine that it has known since", 'dateTime="2026-12-01T00:00:00.000Z"', "for good with the engine that takes the first deployed version",
    "<code>engineRecorded</code>"]) assert.ok(html.includes(text), text);
  assert.doesNotMatch(html, /role="alert"|older state|Product 2/u);
  assert.match(render(same), /The platform found the engine that it has known since/u);
  assert.doesNotMatch(render(same), /engineRecorded|first deployed version/u, "after the first deployment there is nothing left to compare");
});

const bothStores = String.raw`Put back Temporal and the platform's database together, each from its backup, the platform's from the older one\.[\s\S]*Putting back everything`.replaceAll("'", "(?:'|&#x27;)");

test("another engine, none and an ended one each say to check the address first, and only a known engine that is gone names the backup", () => {
  assert.match(render({ ...same, look: "other", known: away }), /role="alert"[\s\S]*but another one\. Check the address, the Namespace and the Task Queue\.[\s\S]*<code>engineOther<\/code>[\s\S]*The platform has known its engine since/u);
  assert.match(render({ ...same, look: "absent", known: away }), new RegExp(String.raw`role="alert"[\s\S]*first\. If they are right, the server was emptied or replaced: stop here and make no new engine\. ${bothStores}`, "u"));
  assert.match(render({ ...same, look: "ended", known: away }), new RegExp(String.raw`role="alert"[\s\S]*has ended in Temporal[\s\S]*check that\s+first\. If it is right, make no new engine\. ${bothStores}`, "u"));
  assert.match(render({ ...fresh, look: "ended", known: null }), /Nothing was deployed yet, so nothing is lost: choose another Task Queue/u);
  for (const look of ["absent", "ended"] as const) {
    const html = render({ ...same, look, known: null });
    assert.match(html, new RegExp(`role="alert"[\\s\\S]*${bothStores}`, "u"), "versions were deployed, so an engine was there though none is known");
    assert.doesNotMatch(html, /create-population/u);
  }
  const none = render({ ...fresh, look: "absent", known: null });
  assert.match(none, /Temporal has no engine at the configured address yet\.[\s\S]*create-population/u);
  assert.doesNotMatch(none, /role="alert"|backup/u);
});

test("an older Temporal is told with what was seen last, and what gives no answer is neither right nor wrong", () => {
  const older = render({ ...same, known: { ...known, olderSince: "2026-12-05T00:00:00.000Z" } });
  assert.match(older, /role="alert"[\s\S]*older state of the engine[\s\S]*2026-12-04T00:00:00\.000Z[\s\S]*2026-12-05T00:00:00\.000Z[\s\S]*restored from a backup[\s\S]*put back on purpose, go on: this notice ends/u);
  assert.match(render({ ...same, look: "unanswered", known: null }), /Which engine it has is not known/u);
  for (const html of [render({ ...same, look: "unanswered" }), render("unknown")]) {
    assert.match(html, /role="status"[\s\S]*Reload the page to ask again/u);
    assert.doesNotMatch(html, /role="alert"/u);
  }
  assert.equal(render(null), "");
});

test("where nothing is wrong the section names nothing of Temporal's own", () => {
  for (const view of [same, fresh, { ...fresh, look: "absent", known: null }, { ...same, look: "unanswered" }, { ...same, look: "unanswered", known: null }, "unknown"] as const) {
    assert.deepEqual(privateFactPaths(render(view)), [], JSON.stringify(view));
  }
});

test("the page tells it first, and does not call itself empty, only where Temporal shows something else than what is known", () => {
  const views: ReadonlyArray<readonly [View, boolean]> = [
    [same, false], [{ ...same, known: { ...known, olderSince: known.seenAt } }, true], [{ ...same, look: "other", known: away }, true], [{ ...same, look: "absent", known: null }, true],
    [{ ...same, look: "ended", known: null }, true], [{ ...same, look: "unanswered" }, false], ["unknown", false], [null, false],
  ];
  for (const [view, foreign] of views) assert.equal(tellsForeignEngine(view), foreign, JSON.stringify(view));
});

async function loadSection(): Promise<Readonly<{
  EnginePopulationSection: ComponentType<Readonly<{ view: View }>>;
  tellsForeignEngine: (view: View) => boolean;
}>> {
  const built = await build({
    configFile: false,
    logLevel: "silent",
    build: {
      minify: false,
      ssr: fileURLToPath(new URL("../src/engine-population.tsx", import.meta.url)),
      target: "esnext",
      write: false,
      rollupOptions: { external: (id) => dependencies.includes(id as typeof dependencies[number]) },
    },
  });
  if (Array.isArray(built) || !("output" in built)) throw new Error("Unexpected engine population build result.");
  const chunk = built.output.find((entry) => entry.type === "chunk");
  if (chunk === undefined) throw new Error("The engine population test bundle is missing.");
  let runnable = chunk.code;
  for (const dependency of dependencies) {
    for (const quote of ["'", '"']) {
      runnable = runnable.replaceAll(`${quote}${dependency}${quote}`, JSON.stringify(import.meta.resolve(dependency)));
    }
  }
  return await import(`data:text/javascript;base64,${Buffer.from(runnable).toString("base64")}`) as Awaited<ReturnType<typeof loadSection>>;
}
