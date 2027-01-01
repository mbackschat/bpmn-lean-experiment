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

const dependencies = ["react/jsx-runtime", "react", "@bpmn-lean/platform-contracts", "@bpmn-lean/platform-ui-kit"] as const;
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
const render = (status: DefinitionSchedule["status"], more: object = {}, place: DefinitionScheduleItemProps["place"] = "counts", mayChange = true) => renderToStaticMarkup(createElement(module.DefinitionScheduleItem, {
  schedule: { scheduleId: "s", dueAt: "2026-08-11T12:00:01.250Z", timerStart: { startEventId: "TimerStart" }, status, instance: null, ...more } as unknown as DefinitionSchedule,
  place, mayChange, busy: false, working: false, onRefresh: noop, onCancel: noop,
}));

test("a schedule whose outcome nobody can tell any more says so, claims nothing else, and can be removed", () => {
  const html = render(DefinitionScheduleStatus.OutcomeUnknown);
  assert.match(html, /<strong>Outcome no longer known<\/strong>/u);
  assert.match(html, /no longer holds anything that tells whether it started an instance/u);
  assert.match(html, />Remove from the list</u);
  assert.doesNotMatch(html, /outcomeUnknown|missed|cancelled|did not start|>Cancel</iu);
});

test("one whose ID is taken says by whom, what to do instead and what Cancel does, and once cancelled why it still stands here", () => {
  const planned = render(DefinitionScheduleStatus.IdTaken, { cancelling: false });
  assert.match(planned, /<strong>ID already in use<\/strong>.*by another installation on the same engine or by an earlier one of your own, as from before an update.*do not count on its date.*Cancel keeps it from being planned once the ID is free.*>Refresh<.*>Cancel</su);
  const cancelled = render(DefinitionScheduleStatus.IdTaken, { cancelling: true });
  assert.match(cancelled, /<strong>Cancelled, but its ID is in use<\/strong>.*Its cancellation is stored, so it is not planned later either\. It stays in this list at least until the ID is free/su);
  assert.doesNotMatch(cancelled, />Cancel</u);
  for (const html of [planned, cancelled]) assert.doesNotMatch(html, /idTaken|Temporal|Namespace|Task Queue/u);
});

test("one that the engine has not taken says why, whom to tell and when it counts, and one that is not confirmed what nobody can say", () => {
  const unserved = render(DefinitionScheduleStatus.Unserved, { cancelling: false });
  assert.match(unserved, /<strong>Not taken by the engine<\/strong>.*lacks something that this version of the process needs\. So it starts nothing\. Tell whoever runs the\s+platform.*Do not count on the date until\s+this entry says scheduled.*>Refresh<.*>Cancel</su);
  const unconfirmed = render(DefinitionScheduleStatus.Unconfirmed, { cancelling: false });
  assert.match(unconfirmed, /<strong>Not confirmed<\/strong>.*nobody can say whether the process starts at this date.*Tell whoever runs the platform.*list of Process instances.*>Cancel</su);
  const cancelled = render(DefinitionScheduleStatus.Unconfirmed, { cancelling: true });
  assert.match(cancelled, /<strong>Cancelled, but not confirmed<\/strong>.*whether the cancellation took effect or the process still starts at this date.*Its cancellation is stored/su);
  assert.doesNotMatch(cancelled, />Cancel</u);
  for (const html of [unserved, unconfirmed, cancelled]) assert.doesNotMatch(html, /unserved|unconfirmed<|Temporal|Namespace|Task Queue/u);
});

test("a cancelled one says whether its date has another plan that counts, and otherwise that it can be planned again", () => {
  const toCome = { dueAt: "2100-01-01T00:00:00.000Z" };
  const earlier = render(DefinitionScheduleStatus.Cancelled, toCome, "earlier");
  assert.match(earlier, /<li class="[^"]+">.*An earlier plan for this date, which was cancelled\. The entry above for the same date counts\./su);
  const freed = render(DefinitionScheduleStatus.Cancelled, toCome, "freed");
  assert.match(freed, /<li>.*No start is planned for this date now\. You can plan it again above\. If the timer of the process is active, it still starts an instance then\./su);
  assert.doesNotMatch(render(DefinitionScheduleStatus.Cancelled, {}, "freed"), /plan it again/u, "its date has passed");
  for (const html of [earlier, freed]) assert.doesNotMatch(html, />Cancel</u);
  assert.doesNotMatch(render(DefinitionScheduleStatus.Scheduled, toCome), /planned for this date|final/u);
});

test("whoever may not plan is offered neither a cancellation nor a removal, and no sentence tells them to use one", () => {
  const { Cancelled, IdTaken, OutcomeUnknown, Scheduled, Unconfirmed, Unserved } = DefinitionScheduleStatus;
  const read = (status: DefinitionSchedule["status"], more: object = { cancelling: false }) => render(status, more, status === Cancelled ? "freed" : "counts", false);
  for (const html of [read(Scheduled, {}), read(OutcomeUnknown, {}), read(IdTaken), read(Unserved), read(Unconfirmed), read(Cancelled, { dueAt: "2100-01-01T00:00:00.000Z" })]) {
    assert.match(html, />Refresh</u);
    assert.doesNotMatch(html, />Cancel<|Remove from the list|Cancel keeps|Cancel stores|plan it again/u);
  }
  assert.match(read(IdTaken), /start the process by hand, or ask a member of the operations group to plan another date\./u);
});

test("only a scheduled one offers the cancellation, and a finished one neither that nor the removal", () => {
  assert.match(render(DefinitionScheduleStatus.Scheduled), />Cancel</u);
  assert.doesNotMatch(render(DefinitionScheduleStatus.Scheduled), /Remove from the list/u);
  assert.doesNotMatch(render(DefinitionScheduleStatus.Missed), />Cancel<|Remove from the list/u);
});

test("a missed one says where to look before somebody starts the process by hand, and no other state says it of a missed date", () => {
  const advice = /Before you start the process by hand, look in the list of Process instances: if the timer of the process is active, it can still start an\s+instance for this date\./u;
  assert.match(render(DefinitionScheduleStatus.Missed), advice);
  for (const status of [DefinitionScheduleStatus.Scheduled, DefinitionScheduleStatus.Cancelled, DefinitionScheduleStatus.OutcomeUnknown]) {
    assert.doesNotMatch(render(status), advice, status);
  }
});

test("one whose date has passed without an answer says so and whom to tell, and one still to come does not", () => {
  const overdue = /Its date has passed, and the engine has not said yet whether an instance started\..*Refresh.*still so after some minutes, tell whoever runs the platform/u;
  assert.match(render(DefinitionScheduleStatus.Scheduled), overdue);
  assert.doesNotMatch(render(DefinitionScheduleStatus.Scheduled, { dueAt: "2100-01-01T00:00:00.000Z" }), /has passed/u);
  assert.doesNotMatch(render(DefinitionScheduleStatus.Missed), /has not said yet/u);
});

test("a refused one says why in the words of a direct start, or what became of its date, and what can be done", () => {
  const refused = (refusal: string, refusalReason?: string) => render(DefinitionScheduleStatus.Refused, { refusal, refusalReason });
  assert.match(refused("host.capacity.pendingTimers", "tooManyTimers"), /<code>host\.capacity\.pendingTimers<\/code>.*would wait for more Timers at once than the engine can keep\. A start at a date brings no values/u);
  assert.match(refused("timer-start-superseded"), /A newer version of the process was deployed before this date.* Plan a date of that version\./u);
  assert.match(refused("timer-start-occurrence-consumed"), /An instance was already started for this date/u);
  const unknown = refused("some-code");
  assert.match(unknown, /Tell whoever maintains the process model, with the code some-code\./u);
  assert.doesNotMatch(unknown, /brings no values/u);
});
