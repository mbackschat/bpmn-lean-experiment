/** What an operator reads on the Incidents page when the engine fails at its own work, which all instances share. */
import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";
import { test } from "node:test";

import { EnginePart, FailingInstanceReason, type PublicFailingInstances, type PublicStandingEnginePart } from "@bpmn-lean/platform-contracts";
import { createElement } from "react";
import type { ComponentType } from "react";
import { renderToStaticMarkup } from "react-dom/server";
import { build } from "vite";

type View = PublicFailingInstances | "unknown" | null;

const dependencies = ["react/jsx-runtime", "react", "@bpmn-lean/platform-contracts", "@bpmn-lean/platform-ui-kit"] as const;
const { StandingEngineSection, tellsStandingEngine } = await loadSection();

const part = (over: Partial<PublicStandingEnginePart> = {}): PublicStandingEnginePart =>
  ({ part: "ingress", reason: "failed", count: 1, since: "2026-12-28T00:00:00.000Z", ...over });
const standing = (parts: readonly PublicStandingEnginePart[], more = false): View => ({ instances: [], unnamed: 0, more: false, engine: { parts, more } });
const render = (view: View): string => renderToStaticMarkup(createElement(StandingEngineSection, { view })).replaceAll("<!-- -->", "");

test("a standing ingress is told in plain words, with the reason, since when, and what an operator can and must not do", () => {
  const html = render(standing([part()]));
  for (const text of ["Messages and new starts stand still", "The entrance for Messages, Signals, Timer starts and new deployments", "None of these is taken.",
    "The engine failed at this step at least five times in a row.", "2026-12-28T00:00:00.000Z", "tries again by itself", "The log of the engine Worker tells the cause",
    "run the engine Workers of the earlier release again", "Do not end any of this in Temporal", "Nobody has tried yet whether a Reset in Temporal helps"]) {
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

test("an engine that goes on shows nothing, and a question without an answer is no such answer", () => {
  for (const view of [null, standing([])]) {
    assert.equal(render(view), "");
    assert.equal(tellsStandingEngine(view), false);
  }
  assert.match(render("unknown"), /Whether they stand still is not known: the engine could not be asked/u);
  assert.equal(tellsStandingEngine("unknown"), false);
});

async function loadSection(): Promise<Readonly<{ StandingEngineSection: ComponentType<Readonly<{ view: View }>>; tellsStandingEngine: (view: View) => boolean }>> {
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
