/** The instances Temporal does not know, on the Incidents page: what an operator reads before and after a release, and what the page sends. */
import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";
import { test } from "node:test";

import type { InstanceReleaseRefusal, PublicUnknownInstance, PublicUnknownInstances } from "@bpmn-lean/platform-contracts";
import { createElement } from "react";
import type { ComponentType } from "react";
import { renderToStaticMarkup } from "react-dom/server";
import { build } from "vite";

import { IncidentOperationsApiError } from "../src/incident-operations-api.ts";
import { releaseOf, submitInstanceRelease } from "../src/unknown-instance-release.ts";
import type { InstanceReleaseNotice } from "../src/unknown-instance-release.ts";
import type { InstanceReleases, UnknownInstancesView } from "../src/unknown-instances.tsx";
import { pageOf } from "./hook-page.ts";
import { clickButton } from "./shared-button.ts";

const pressed = new Map<string, Parameters<typeof clickButton>[0]>();
const dependencies = ["react/jsx-runtime", "react", "@bpmn-lean/platform-contracts", "@bpmn-lean/platform-ui-kit"] as const;
const { ReleaseWarning, UnknownInstancesSection, useReleaseChoice } = await loadSection();

const [past, future] = ["2026-12-28T10:00:00.000Z", "2999-01-01T00:00:00.000Z"];
const entry = (id: string, over: Partial<PublicUnknownInstance> = {}): PublicUnknownInstance => ({
  instance: { processInstanceId: id, definition: { processId: "Order", version: 3 } } as PublicUnknownInstance["instance"], cause: "expected", unknownSince: past, lastReadAt: past, releasableFrom: past, ...over,
});
const none: PublicUnknownInstances = { population: "same", olderSince: null, withoutEnd: 0, unknown: 0, tooEarly: 0, instances: [], unreadable: 0, releases: [], unreadableReleases: 0, runningAgain: { count: 0, first: [] } };
const some: PublicUnknownInstances = { ...none, withoutEnd: 214, unknown: 3, tooEarly: 1, instances: [entry("early", { cause: "tooEarly" }), entry("late"), entry("recent", { releasableFrom: future })] };
const releaseId = "0d9f6b54-6f0e-4a5b-9a53-0c1d2e3f4a5b";
const section = (view: UnknownInstancesView, choice: InstanceReleases["choice"], notice: InstanceReleaseNotice | null = null, busy = false) => createElement(UnknownInstancesSection, {
  view, releases: { notice, busy, choice, release: () => undefined, resubmit: () => undefined }, openInstance: () => undefined,
});
const render = (view: unknown, notice: InstanceReleaseNotice | null = null, busy = false): string => renderToStaticMarkup(createElement(() =>
  section(view as UnknownInstancesView, useReleaseChoice(view as UnknownInstancesView), notice, busy))).replaceAll("<!-- -->", "").replaceAll(/\s+/gu, " ");
const plain = (html: string): string => html.replaceAll(/<[^>]+>/gu, "");
/** A mouse click at this moment; `detail` 2 is the second of a pair. */
const click = (detail = 1) => ({ detail, timeStamp: performance.now(), nativeEvent: { pointerType: "mouse" } });

test("the list tells how many are unknown, what may have happened to each, and releases those that are missing for an hour", () => {
  const html = render(some);
  const text = plain(html);
  for (const told of ["Temporal did not know 3 of the 214 Process instances whose end the platform has not read when it was last asked for them.",
    "Check first that the platform reaches the right Temporal server and Namespace.", "1 of them is missing too early: find out first what happened to it.",
    "more time passed than Temporal keeps an ended instance, so it probably ended or was deleted while the platform was not reading. How it ended is not known.",
    "Somebody may have deleted it, or Temporal was put back from an older backup. Its work was probably not finished.", "Release 2 Process instances", "Can be released from"]) assert.ok(text.includes(told), told);
  assert.equal(html.match(/aria-label="Leave out Process instance/gu)?.length, 2);
  assert.equal(html.match(/aria-label="Open Process instance/gu)?.length, 3);
  assert.doesNotMatch(text, /Product 2| more\. They/u);
});

test("a double click on Leave out does not take the instance in again before a release", async () => {
  const view: PublicUnknownInstances = { ...none, withoutEnd: 2, unknown: 2, instances: [entry("ended"), entry("other")] };
  const page = pageOf(() => useReleaseChoice(view));
  await page.settle();
  const shown = () => {
    pressed.clear();
    return plain(renderToStaticMarkup(section(view, page.result)).replaceAll("<!-- -->", ""));
  };
  const press = (label: string, detail: number) => {
    shown();
    clickButton(pressed.get(label)!, click(detail));
    page.draw();
  };
  press("Leave out Process instance ended", 1);
  // The button that takes it in again stands where the pressed one was.
  press("Take in Process instance ended", 2);
  assert.match(shown(), /Release 1 Process instance(?!s)/u);
  press("Take in Process instance ended", 1);
  assert.match(shown(), /Release 2 Process instances/u, "a single click counts");
  page.leave();
});

test("an instance whose hour ends while the page is open joins no release before somebody takes it in, also after the list was read again", async (t) => {
  const due = Date.UTC(2031, 0, 1);
  t.mock.timers.enable({ apis: ["setTimeout", "Date"], now: due - 1 });
  const [early, late] = [entry("early", { releasableFrom: new Date(due).toISOString() }), entry("late")];
  const list = (...instances: readonly PublicUnknownInstance[]): PublicUnknownInstances => ({ ...none, withoutEnd: 3, unknown: 3, instances });
  let view: UnknownInstancesView = list(early, late);
  const page = pageOf(() => useReleaseChoice(view));
  /** The button of the release, and what stands at "early", as the section shows them at this moment. */
  const shown = () => {
    pressed.clear();
    const html = renderToStaticMarkup(section(view, page.result));
    const offers = ["Take in", "Leave out"].filter((offer) => pressed.has(`${offer} Process instance early`));
    return [/>(Release[^<]*)<\/button>/u.exec(html.replaceAll("<!-- -->", ""))?.[1], offers[0] ?? (html.includes("Can be released from") ? "waits" : "gone")];
  };
  const press = (label: string) => {
    shown();
    clickButton(pressed.get(label)!, click());
    page.draw();
  };
  const again = (next: UnknownInstancesView) => {
    view = next;
    page.draw();
  };
  const passes = async (ms: number) => {
    t.mock.timers.tick(ms);
    await page.settle();
  };
  await page.settle();
  const one = "Release 1 Process instance";
  assert.deepEqual(shown(), [one, "waits"], "a millisecond before");
  await passes(1);
  assert.deepEqual(shown(), [one, "Take in"], "at its date");
  again(list(early, late));
  assert.deepEqual(shown(), [one, "Take in"], "in a second reading");
  again("unknown");
  again(list(late));
  again(list(early, late));
  assert.deepEqual(shown(), [one, "Take in"], "after a reading that failed and one without it");
  press("Take in Process instance early");
  assert.deepEqual(shown(), ["Release 2 Process instances", "Leave out"]);
  again("unknown");
  again(list(early, late, entry("new")));
  assert.deepEqual(shown(), ["Release 2 Process instances", "Leave out"], "what somebody took in stays so, and one that only this reading brought is not chosen");
  press("Leave out Process instance late");
  again(list(early, late));
  assert.deepEqual(shown(), [one, "Leave out"]);
  again(list(entry("early", { releasableFrom: new Date(due + 60_000).toISOString() }), late));
  assert.deepEqual(shown(), ["Release", "waits"], "Temporal knew it meanwhile, and it is missing anew");
  await passes(60_000);
  assert.deepEqual(shown(), ["Release", "Take in"], "it was taken in for another loss");
  page.leave();
});

test("those left out because their date passed are told by their number and taken in with one click, and none that somebody left out", async (t) => {
  const due = Date.UTC(2031, 0, 1);
  t.mock.timers.enable({ apis: ["setTimeout", "Date"], now: due - 1 });
  const waiting = (id: string, atMs = due) => entry(id, { releasableFrom: new Date(atMs).toISOString() });
  let view: PublicUnknownInstances = { ...none, withoutEnd: 5, unknown: 5, instances: [entry("by hand"), waiting("a"), waiting("b"), waiting("c"), waiting("later", due + 60_000)] };
  const page = pageOf(() => useReleaseChoice(view));
  const text = () => {
    pressed.clear();
    return plain(renderToStaticMarkup(section(view, page.result)).replaceAll("<!-- -->", ""));
  };
  const press = (label: string) => {
    text();
    clickButton(pressed.get(label)!, click());
    page.draw();
  };
  await page.settle();
  assert.doesNotMatch(text(), /left out/u, "nothing to say before the date");
  press("Leave out Process instance by hand");
  assert.doesNotMatch(text(), /left out/u, "somebody who left one out knows it");
  t.mock.timers.tick(1);
  await page.settle();
  assert.match(text(), /3 Process instances are left out: when this page first showed the list, they were not in it or could not be released yet, and now they can\.\s*Take in these 3 Process instances/u);
  press("Take in Process instance b");
  press("Take in Process instance c");
  press("Leave out Process instance c");
  assert.match(text(), /1 Process instance is left out: when this page first showed the list, it was not in it or could not be released yet, and now it can\.\s*Take in this Process instance/u);
  press("Take in this Process instance");
  assert.match(text(), /Release 2 Process instances/u, "a and b, without the two that somebody left out and without the one whose date is to come");
  assert.doesNotMatch(text(), /left out/u);
  view = { ...view, instances: [waiting("by hand", due + 30_000), waiting("a"), waiting("b"), waiting("c"), waiting("later", due + 60_000)] };
  page.draw();
  t.mock.timers.tick(60_000);
  await page.settle();
  assert.match(text(), /1 Process instance is left out[\s\S]*Release 2 Process instances/u, "only the one whose date passed now");
  press("Take in this Process instance");
  assert.match(text(), /Release 3 Process instances/u, "what somebody left out stays so for good");
  page.leave();
});

test("an instance that a later reading brings joins no release before somebody takes it in, after a refusal as after a release", async () => {
  const list = (...ids: readonly string[]): PublicUnknownInstances => ({ ...none, withoutEnd: 300, unknown: 300, instances: ids.map((id) => entry(id)) });
  let view: UnknownInstancesView = null;
  const page = pageOf(() => useReleaseChoice(view));
  const read = async (next: UnknownInstancesView) => {
    view = next;
    page.draw();
    await page.settle();
    pressed.clear();
    return plain(renderToStaticMarkup(section(view, page.result)).replaceAll("<!-- -->", ""));
  };
  await read(null);
  await read(none);
  assert.match(await read(list("a", "b")), /Release 2 Process instances/u, "the first list with instances is offered whole");
  const refused = await read(list("b", "moved up"));
  assert.match(refused, /1 Process instance is left out[\s\S]*Release 1 Process instance/u);
  assert.ok(pressed.has("Take in Process instance moved up") && pressed.has("Leave out Process instance b"));
  await read("unknown");
  assert.match(await read(list("c", "d")), /2 Process instances are left out[\s\S]*Take in these 2 Process instances/u, "the next ones after a release");
  clickButton(pressed.get("Take in these 2 Process instances")!, click());
  assert.match(await read(list("c", "d")), /Release 2 Process instances/u);
  page.leave();
});

test("an instance nobody read tells no cause, and those beyond the list are counted", () => {
  const text = plain(render({ ...some, unknown: 250, instances: [entry("unread", { cause: "tooEarly", lastReadAt: null })] }));
  assert.match(text, /When it was last read is not known\. It may have ended, somebody may have deleted it, or Temporal was put back from an older backup\. Its work may not be finished\./u);
  assert.match(text, /And 249 more\. They follow here once these are released\./u);
  assert.match(plain(render({ ...some, withoutEnd: 10_000, unknown: 10_000 })), /did not know 10,000 or more of the 10,000 or more Process instances[\s\S]*And at least 9,997 more\./u);
});

test("one that cannot be read is counted and leaves the others to be released", () => {
  const text = plain(render({ ...some, unknown: 4, unreadable: 1 }));
  assert.match(text, /1 of them cannot be shown or released here, because what the platform stored of it cannot be read\. The log of the platform server names it\./u);
  assert.match(text, /Release 2 Process instances/u);
  assert.doesNotMatch(text, / more\. They/u);
});

test("without the engine of this environment nothing can be released, and the page refers to the section about the engine", () => {
  for (const population of ["other", "absent", "ended", "unanswered"]) {
    const html = render({ ...some, population, instances: [] });
    assert.match(html, /None of them can be released as long as Temporal does not show the engine of this environment\. The section about that engine tells what to check\./u);
    assert.doesNotMatch(html, /Release 2|<table|Leave out/u);
  }
});

test("an operator reads before the release what it changes, that it is final, and what to find out first", () => {
  const warning = (asked: readonly PublicUnknownInstance[], older: boolean) => plain(renderToStaticMarkup(createElement(ReleaseWarning, { asked, older }))).replaceAll(/\s+/gu, " ");
  const expected = warning([entry("late")], false);
  for (const told of ["no longer show them as running", "Their open tasks and incidents disappear from the lists.", "What was read whole of their history stays, marked as incomplete.", "Nothing is sent to Temporal.",
    "This cannot be undone.", "its tasks will be shown to nobody", "Your name and the time are recorded."]) assert.ok(expected.includes(told), told);
  assert.doesNotMatch(expected, /too early|put back on purpose/u);
  assert.match(warning([entry("late"), entry("early", { cause: "tooEarly" })], true), /Was Temporal put back on purpose, and does no other copy of it still run\?[\s\S]*1 of them is missing too early: find out first/u);
  assert.deepEqual(releaseOf([entry("a"), entry("b")], false), { processInstanceIds: ["a", "b"] });
  assert.deepEqual(releaseOf([entry("a")], true), { processInstanceIds: ["a"], temporalPutBack: true });
});

const release = { releaseId, actorId: "A. Example", recordedAt: past, instances: 37, temporalPutBack: true };

test("past releases and released instances that run again are told, and nothing without either", () => {
  for (const view of [null, none]) assert.equal(render(view), "");
  assert.match(render("unknown"), /is not known: the platform could not find out/u);
  const html = render({ ...none, releases: [release], runningAgain: { count: 2, first: [entry("a").instance, entry("b").instance] } });
  assert.match(plain(html), /2 Process instances that were released ran in Temporal after all when the platform last asked\. Their tasks and incidents are not shown here\. End them in Temporal, or ask who is working on them\./u);
  assert.match(plain(html), /37 Process instances released at [^<]+ by A\. Example\. It was confirmed that Temporal had been put back on purpose\./u);
  assert.match(html, /Show the last releases/u);
  const damaged = plain(render({ ...none, runningAgain: { count: 1, first: [], unnamed: 1 } }));
  assert.match(damaged, /1 Process instance that was released ran in Temporal after all[\s\S]*1 Process instance is missing here, because the platform cannot read its record\./u);
});

test("a past release whose record cannot be read is told as one that took place", () => {
  const one = plain(render({ ...none, unreadableReleases: 1 }));
  assert.match(one, /1 of the last releases is missing here, because the platform cannot read its record\. It took place all the same, and its Process instances stay released\. Tell whoever runs the platform/u);
  const two = plain(render({ ...none, releases: [release], unreadableReleases: 2 }));
  assert.match(two, /37 Process instances released at[\s\S]*2 of the last releases are missing here, because the platform cannot read their records\. They took place all the same, and their Process instances stay released\./u);
});

test("each answer to a release has its own sentence, and only one that never came asks to send the same release again", async () => {
  const request = { processInstanceIds: ["a", "b"] };
  const told = async (answer: object | Error, repeated = false) => await submitInstanceRelease({ releaseInstances: async (id, sent) => {
    assert.deepEqual([id, sent], [releaseId, request]);
    if (answer instanceof Error) throw answer;
    return answer as Awaited<ReturnType<Parameters<typeof submitInstanceRelease>[0]["releaseInstances"]>>;
  } }, releaseId, request, repeated);
  const refused = async (refusal: InstanceReleaseRefusal) => await told({ refused: refusal });
  const done = await told({ releaseId, recordedAt: past, released: 2 });
  assert.match(done.message, /^2 Process instances released at .+\.$/u);
  assert.deepEqual([done.tone, done.resubmit], ["success", false]);
  const changed = (...whys: readonly ("known" | "ended" | "released" | "tooRecent" | "unrecorded" | "unreadable")[]) => refused({ reason: "unknownInstancesChanged", changed: whys.map((why, index) => ({ processInstanceId: String(index), why })) });
  const again = "The list has been read again: please check it.";
  for (const [notice, message] of [
    [await changed("known", "known"), `Nothing was released. Temporal knows 2 of these instances again. ${again}`],
    [await changed("ended", "released"), `Nothing was released. The end of 1 of these instances is known by now. Somebody released 1 of these instances already. ${again}`],
    [await changed("tooRecent"), `Nothing was released. 1 of these instances is not missing for an hour yet. ${again}`],
    [await changed("unrecorded"), `Nothing was released. The platform has no record of 1 of these instances. ${again}`],
    [await changed("unreadable"), `Nothing was released. What the platform stored of the Process instance 0 cannot be read, so it cannot be released. ${again}`],
    [await changed("unreadable", "known", "unreadable"), `Nothing was released. What the platform stored of the Process instances 0 and 2 cannot be read, so they cannot be released. Temporal knows 1 of these instances again. ${again}`],
    [await changed(...Array.from({ length: 5 }, () => "unreadable" as const)), `Nothing was released. What the platform stored of the Process instances 0, 1, 2, and 2 more cannot be read, so they cannot be released. ${again}`],
    [await refused({ reason: "populationNotConfirmed", population: "other" }), "Nothing was released. Temporal does not show the engine of this environment at the moment. The section about that engine tells what to check."],
    [await told(new IncidentOperationsApiError(503, "engineUnanswered", "")), "Nothing was released. Temporal did not answer for every instance. Try again in a moment."],
    [await told(new IncidentOperationsApiError(403, "forbidden", "")), "Nothing was released. You may not release instances. Ask someone who may operate them."],
    [await told(new IncidentOperationsApiError(413, "payloadTooLarge", "")), "Nothing was released. The server refused the request. Reload the page before you try again."],
  ] as const) assert.deepEqual(notice, { message, tone: "error", resubmit: false });
  assert.match((await refused({ reason: "temporalStateOlder", olderSince: past })).message, /^Nothing was released\. Since .+ Temporal shows an older state of the engine\..+ confirm then that Temporal was put back on purpose\.$/u);
  for (const [answer, repeated] of [[new TypeError("failed to fetch"), false], [new IncidentOperationsApiError(500, "internalFailure", ""), false], [new IncidentOperationsApiError(503, "engineUnanswered", ""), true]] as const) {
    const open = await told(answer, repeated);
    assert.match(open.message, /^It is not known whether the instances were released\./u);
    assert.equal(open.resubmit, true);
    assert.match(render(some, open), />Ask again<\/button>/u);
    assert.match(render(some, open), /disabled=""[^>]*>Release 2 Process instances/u, "no other release before the open one is known");
  }
});

async function loadSection(): Promise<Readonly<{
  UnknownInstancesSection: ComponentType<Readonly<{ view: UnknownInstancesView; releases: InstanceReleases; openInstance: () => void }>>;
  useReleaseChoice: (view: UnknownInstancesView) => InstanceReleases["choice"];
  ReleaseWarning: ComponentType<Readonly<{ asked: readonly PublicUnknownInstance[]; older: boolean }>>;
}>> {
  const built = await build({
    configFile: false,
    logLevel: "silent",
    build: {
      minify: false,
      ssr: fileURLToPath(new URL("../src/unknown-instances.tsx", import.meta.url)),
      target: "esnext",
      write: false,
      rollupOptions: { external: (id) => dependencies.includes(id as typeof dependencies[number]) },
    },
  });
  if (Array.isArray(built) || !("output" in built)) throw new Error("Unexpected unknown instances build result.");
  const chunk = built.output.find((output) => output.type === "chunk");
  if (chunk === undefined) throw new Error("The unknown instances test bundle is missing.");
  let runnable = chunk.code;
  // The buttons are the real ones, and `pressed` has what each named one was given.
  Object.assign(globalThis, { pressedInTest: pressed });
  const [kit, react] = [import.meta.resolve("@bpmn-lean/platform-ui-kit"), import.meta.resolve("react")].map((url) => JSON.stringify(url));
  const watchedKit = `data:text/javascript,${encodeURIComponent(`
    import { createElement } from ${react};
    import { Button as Real } from ${kit};
    export * from ${kit};
    export function Button(props) {
      globalThis.pressedInTest.set(props["aria-label"] ?? [props.children].flat().join(""), props);
      return createElement(Real, props);
    }
  `)}`;
  for (const dependency of dependencies) {
    const url = dependency === "@bpmn-lean/platform-ui-kit" ? watchedKit : import.meta.resolve(dependency);
    for (const quote of ["'", '"']) runnable = runnable.replaceAll(`${quote}${dependency}${quote}`, JSON.stringify(url));
  }
  return await import(`data:text/javascript;base64,${Buffer.from(runnable).toString("base64")}`) as Awaited<ReturnType<typeof loadSection>>;
}
