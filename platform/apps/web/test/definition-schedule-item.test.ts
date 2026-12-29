import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";
import { test } from "node:test";

import { DefinitionScheduleStatus } from "@bpmn-lean/platform-contracts";
import type { DefinitionSchedule } from "@bpmn-lean/platform-contracts";
import { createElement } from "react";
import type { ComponentType } from "react";
import { renderToStaticMarkup } from "react-dom/server";
import { build } from "vite";

import type { DefinitionScheduleItemProps } from "../src/definition-schedule-item.tsx";

const dependencies = ["react/jsx-runtime", "@bpmn-lean/platform-contracts", "@bpmn-lean/platform-ui-kit"] as const;
const built = await build({
  configFile: false, logLevel: "silent",
  build: {
    minify: false, write: false, target: "esnext",
    ssr: fileURLToPath(new URL("../src/definition-schedule-item.tsx", import.meta.url)),
    rollupOptions: { external: (id) => dependencies.includes(id as typeof dependencies[number]) },
  },
});
if (Array.isArray(built) || !("output" in built)) throw new Error("Unexpected schedule item test bundle.");
const chunk = built.output.find((entry) => entry.type === "chunk");
if (chunk === undefined) throw new Error("Schedule item test bundle is missing.");
let runnable = chunk.code;
for (const dependency of dependencies) {
  runnable = runnable.replaceAll(`'${dependency}'`, JSON.stringify(import.meta.resolve(dependency)));
  runnable = runnable.replaceAll(`"${dependency}"`, JSON.stringify(import.meta.resolve(dependency)));
}
const module = await import(`data:text/javascript;base64,${Buffer.from(runnable).toString("base64")}`) as Readonly<{
  DefinitionScheduleItem: ComponentType<DefinitionScheduleItemProps>;
}>;

const noop = () => undefined;
const render = (status: DefinitionSchedule["status"]) => renderToStaticMarkup(createElement(module.DefinitionScheduleItem, {
  schedule: { scheduleId: "s", dueAt: "2026-08-11T12:00:01.250Z", timerStart: { startEventId: "TimerStart" }, status, instance: null } as unknown as DefinitionSchedule,
  busy: false, working: false, onRefresh: noop, onCancel: noop,
}));

test("a schedule whose outcome nobody can tell any more says so, claims nothing else, and can be removed", () => {
  const html = render(DefinitionScheduleStatus.OutcomeUnknown);
  assert.match(html, /<strong>Outcome no longer known<\/strong>/u);
  assert.match(html, /no longer holds anything that tells whether it started an instance/u);
  assert.match(html, />Remove from the list</u);
  assert.doesNotMatch(html, /outcomeUnknown|missed|cancelled|did not start|>Cancel</iu);
});

test("only a scheduled one offers the cancellation, and a finished one neither that nor the removal", () => {
  assert.match(render(DefinitionScheduleStatus.Scheduled), />Cancel</u);
  assert.doesNotMatch(render(DefinitionScheduleStatus.Scheduled), /Remove from the list/u);
  assert.doesNotMatch(render(DefinitionScheduleStatus.Missed), />Cancel<|Remove from the list/u);
});
