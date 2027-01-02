/** The deletion of ended instances on the Incidents page: what it says of the setting and the count, and what a person is asked before more goes. */
import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";
import { test } from "node:test";

import type { HistoryDeletionWish, PublicHistoryDeletionChange, PublicHistoryDeletionCount } from "@bpmn-lean/platform-contracts";
import { createElement } from "react";
import { renderToStaticMarkup } from "react-dom/server";
import { build } from "vite";

import { countTexts, countedText, deletionQuestion, typedDays } from "../src/history-deletion-texts.ts";
import type { HistoryDeletionSetting } from "../src/history-deletion-texts.ts";
import { IncidentOperationsApiError } from "../src/incident-operations-api.ts";
import { useHistoryDeletionChanges } from "../src/use-history-deletion.ts";
import type { HistoryDeletionChanges, HistoryDeletionView } from "../src/use-history-deletion.ts";
import { pageOf, visibleBrowser } from "./hook-page.ts";

const { HistoryDeletionSection } = await loadSection();

const now = Date.parse("2027-01-02T10:00:00.000Z");
const at = new Date(now).toISOString();
const off: PublicHistoryDeletionChange = { revision: 1, actorId: "anna", changedAt: at, isOn: false, defaultDays: null, deletesFrom: null };
const on: PublicHistoryDeletionChange = { ...off, revision: 2, isOn: true, defaultDays: 90, deletesFrom: "2027-01-03T10:00:00.000Z" };
const nothing: PublicHistoryDeletionCount = { countedAt: at, revision: 0, due: 0, dueSoon: 0, withoutDays: 0, notUnderstood: { instances: 0, versions: [] }, notRead: { instances: 0, versions: [] }, notWhole: 0 };
const some: PublicHistoryDeletionCount = { ...nothing, due: 8_400, dueSoon: 3_100, withoutDays: 12, notUnderstood: { instances: 120, versions: [{ processId: "Order", version: 4 }] }, notRead: { instances: 7, versions: [{ processId: "Bill", version: 1 }, { processId: "Bill", version: 2 }] }, notWhole: 1 };
const idle: HistoryDeletionChanges = { busy: false, notice: null, asked: null, want: () => undefined, answer: () => undefined };
const setting = (over: Partial<HistoryDeletionSetting> = {}): HistoryDeletionSetting => ({ canBeTurnedOn: false, changes: [], counted: some, ...over });
const render = (view: HistoryDeletionView, changes: HistoryDeletionChanges = idle): string => renderToStaticMarkup(createElement(HistoryDeletionSection, { view, changes })).replaceAll("<!-- -->", "");
const shown = (over: Partial<HistoryDeletionSetting> = {}, changes = idle): string => render({ deletion: setting(over) }, changes);

test("the page tells how many ended instances would go, which ones stay and why, and when they were counted", (context) => {
  context.mock.timers.enable({ apis: ["Date"], now });
  const html = shown();
  for (const text of [
    "Deletion is off. The platform keeps every ended instance", "8,400 ended instances are past their days. Deletion is off, so they stay. In CIB Seven’s Tomcat and WildFly packages a nightly run would have deleted them",
    "3,100 more will be past their days within 30 days.", "12 ended instances stay because their model names no days and no default is set.", "120 ended instances stay because the days of their version were not understood: Order version 4. Deploy the model anew",
    "7 ended instances stay because the platform has not read the file of their version for its days, or cannot read it: Bill version 1 and Bill version 2. A recovery Worker reads such files by itself, at the latest within about a day. If a version stays here, open its page, which says whether its files can be read. If a version has no page, it is lost, and the backup guide says how to bring it back.", "1 ended instance stays because its history is not read whole, so the platform does not know when it ended. Those that ended a moment ago are among them. If this number stays, a history is damaged, or was not read to its end.", "Counted at ", "counted anew about every ten minutes",
    "Ended instances whose model names no days stay, because no default is set.",
  ]) assert.ok(html.includes(text), text);
  assert.deepEqual(countTexts(nothing, false), ["No ended instance is past its days."]);
  assert.match(countTexts({ ...nothing, due: 10_000 }, true)[0]!, /^10,000 or more ended instances are past their days\.$/u);
});

test("an old count, and one for another setting, say so, and before the first one nothing is made up", () => {
  assert.match(countedText(nothing, 0, now + 1_900_000), /Check that a recovery Worker of the platform is running/u);
  assert.match(countedText(nothing, 1, now), /The setting has changed since/u);
  assert.doesNotMatch(countedText(nothing, 0, now), /changed since|Check that/u);
  assert.match(shown({ counted: null }), /Nobody has counted the ended instances yet\..*After an update .* can take an hour\. If this stays, the log of a recovery Worker says why\./u);
});

test("as long as no release deletes there is no button to turn deletion on, and the page says why", () => {
  assert.match(shown(), /Deletion cannot be turned on yet/u);
  assert.doesNotMatch(shown(), /Turn deletion on/u);
  assert.match(shown({ canBeTurnedOn: true }), /<button[^>]*>Turn deletion on…<\/button>/u);
  assert.match(shown({ canBeTurnedOn: true, changes: [on, off] }), /<button[^>]*>Turn deletion off<\/button>/u);
});

test("the page tells from when on deletion runs, and who changed the setting", (context) => {
  context.mock.timers.enable({ apis: ["Date"], now });
  const html = shown({ changes: [on, off] });
  for (const text of ["Deletion is on and begins at ", "Until then nothing is deleted.", "the default of 90 days counts", "anna set deletion on, with a default of 90 days.", "anna set deletion off, without a default."]) assert.ok(html.includes(text), text);
  context.mock.timers.setTime(now + 86_400_000);
  assert.match(shown({ changes: [on, off] }), /Deletion is on\. The platform deletes each ended instance once/u);
});

test("local mode shows nothing of it, and what could not be read is not told as off", () => {
  assert.deepEqual([render(null), render({ deletion: null })], ["", ""]);
  assert.match(render("unknown"), /not known: the platform could not read it/u);
  assert.doesNotMatch(render("unknown"), /Deletion is off/u);
});

test("the question says what people lose for good, how many that are by the last count, and how long there is to turn back", () => {
  const { consequences } = deletionQuestion({ isOn: true, defaultDays: null }, setting());
  assert.match(consequences.join(" "), /In 24 hours .*model names no days stay.*8,400 ended instances would go then, and 3,100 more within 30 days.*gone for good.*find, open, export or count.*who did what.*Only a backup.*For 400 days a start .* is refused.*a second instance.*turn deletion off at once/su);
  assert.match(deletionQuestion({ isOn: true, defaultDays: 0 }, setting({ counted: null })).consequences.join(" "), /goes as soon as it has ended.*not counted yet/su);
  assert.match(deletionQuestion({ isOn: true, defaultDays: 1 }, setting({ counted: { ...some, due: 10_000 } })).consequences.join(" "), /goes 1 day after its end.*10,000 or more ended instances.*far more/su);
});

test("the question does not pass off the number of another default as that of the wished one", () => {
  const asked = (defaultDays: number | null, revision: number, changes: readonly PublicHistoryDeletionChange[]) => deletionQuestion({ isOn: true, defaultDays }, { changes, counted: { ...some, revision } }).consequences.join(" ");
  const other = /counted (.+?), so with yours it can be far more\. To see the numbers for yours first/u;
  assert.equal(other.exec(asked(3, 2, [on, off]))?.[1], "for a default of 90 days");
  assert.equal(other.exec(asked(3, 0, []))?.[1], "without a default");
  assert.equal(other.exec(asked(3, 1, [{ ...on, revision: 30 }]))?.[1], "for an earlier default");
  for (const fewer of [asked(365, 2, [on, off]), asked(null, 2, [on, off])]) assert.match(fewer, /for a default of 90 days, so with yours it can be fewer\./u);
  assert.match(asked(null, 1, [{ ...on, revision: 30 }]), /for an earlier default, so with yours it can be fewer\./u);
  for (const same of [asked(90, 2, [on, off]), asked(null, 0, []), asked(null, 1, [on, off])]) assert.doesNotMatch(same, other);
});

test("a default is a whole number of days that a model can name, or nothing", () => {
  assert.deepEqual(["", " ", "0", " 90 ", "2147483647"].map(typedDays), [null, null, 0, 90, 2_147_483_647]);
  assert.deepEqual(["-1", "1.5", "P90D", "2147483648", "99999999999", "1e3"].map(typedDays), Array.from({ length: 6 }, () => undefined));
});

/** A page with the hook whose changes `change` answers. */
function opened(t: Parameters<typeof visibleBrowser>[0], change: (revision: number, wish: HistoryDeletionWish) => Promise<PublicHistoryDeletionChange>) {
  visibleBrowser(t);
  const state = { sent: [] as unknown[], readings: 0 };
  const api = { changeHistoryDeletion: async (revision: number, wish: HistoryDeletionWish) => { state.sent.push([revision, wish]); return await change(revision, wish); } };
  const page = pageOf(() => useHistoryDeletionChanges(api, async () => { state.readings += 1; }));
  t.after(() => { page.leave(); });
  return { state, page };
}

test("turning deletion on is sent only after the question, as the change that follows the one that was seen", async (t) => {
  const { state, page } = opened(t, async () => on);
  page.result.want(setting({ changes: [off] }), { isOn: true, defaultDays: null });
  await page.settle();
  assert.deepEqual([page.result.asked, state.sent], [{ revision: 2, wish: { isOn: true, defaultDays: null } }, []]);
  page.result.answer(false);
  await page.settle();
  assert.deepEqual([page.result.asked, state.sent], [null, []]);
  page.result.want(setting({ changes: [off] }), { isOn: true, defaultDays: null });
  await page.settle();
  page.result.answer(true);
  await page.settle();
  assert.deepEqual([state.sent, state.readings, page.result.notice], [[[2, { isOn: true, defaultDays: null }]], 1, { text: "The setting is changed.", isFailure: false }]);
});

test("turning it off is sent at once, and each failure says whether something was changed", async (t) => {
  for (const [cause, expected] of [
    [new IncidentOperationsApiError(409, "conflict", "no"), /^Nothing was changed, because somebody else changed the setting meanwhile/u],
    [new IncidentOperationsApiError(409, "deletionNotAvailable", "no"), /^Nothing was changed, because this release cannot delete/u],
    [new IncidentOperationsApiError(403, "forbidden", "You may not."), /^Nothing was changed\. You may not\./u],
    [new IncidentOperationsApiError(500, "internalFailure", "no"), /^It is not known whether/u], [new TypeError("connection lost"), /^It is not known whether/u],
  ] as const) {
    const { state, page } = opened(t, async () => { throw cause; });
    page.result.want(setting({ changes: [on, off] }), { isOn: false, defaultDays: 90 });
    await page.settle();
    assert.deepEqual([state.sent, state.readings, page.result.busy], [[[3, { isOn: false, defaultDays: 90 }]], 1, false]);
    assert.match(page.result.notice?.text ?? "", expected);
  }
});

async function loadSection(): Promise<Pick<typeof import("../src/history-deletion.tsx"), "HistoryDeletionSection">> {
  const dependencies = ["react/jsx-runtime", "react", "@bpmn-lean/platform-contracts", "@bpmn-lean/platform-ui-kit"] as const;
  const built = await build({
    configFile: false, logLevel: "silent",
    build: {
      minify: false, ssr: fileURLToPath(new URL("../src/history-deletion.tsx", import.meta.url)), target: "esnext", write: false,
      rollupOptions: { external: (id) => dependencies.includes(id as typeof dependencies[number]) },
    },
  });
  if (Array.isArray(built) || !("output" in built)) throw new Error("Unexpected build result of the deletion section.");
  const chunk = built.output.find((entry) => entry.type === "chunk");
  if (chunk === undefined) throw new Error("The test bundle of the deletion section is missing.");
  let runnable = chunk.code;
  for (const dependency of dependencies) for (const quote of ["'", '"']) runnable = runnable.replaceAll(`${quote}${dependency}${quote}`, JSON.stringify(import.meta.resolve(dependency)));
  return await import(`data:text/javascript;base64,${Buffer.from(runnable).toString("base64")}`) as Awaited<ReturnType<typeof loadSection>>;
}
