/** The steps that are due and wait, as the Incidents page tells them, over a list that a stand-in makes. */
import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";
import { test } from "node:test";

import type { PublicWaitingInstance, PublicWaitingSteps } from "@bpmn-lean/platform-contracts";
import { createElement } from "react";
import type { ComponentType } from "react";
import { renderToStaticMarkup } from "react-dom/server";
import { build } from "vite";

import { zonedDate } from "../src/timer-start-texts.ts";

const dependencies = ["react/jsx-runtime", "react", "@bpmn-lean/platform-contracts", "@bpmn-lean/platform-ui-kit"] as const;
const WaitingStepsSection = await loadSection();

const hosting = (processInstanceId: string) => ({ processInstanceId, definition: { processId: "Order", version: 3 } }) as PublicWaitingInstance["hostingInstance"];
const run = (elementId: string, processInstanceId = "order-1") => ({ processInstanceId, elementId, activation: 1 });
/** In the reader's own zone, so that the words are the same wherever the test runs. */
const due = new Date(2020, 11, 31, 9, 12).toISOString();
type Calls = Extract<PublicWaitingInstance, { cause: "calls" }>;
const entry = (over: Partial<Calls> = {}): Calls => ({
  cause: "calls", hostingInstance: hosting("order-1"), occurrence: run("remind"), stepName: "Remind warehouse", dueAt: due, moreSteps: 0,
  awaitedSteps: [{ occurrence: run("book"), stepName: "Book carrier" }], moreAwaitedCalls: 0, ...over,
});
const signals = (moreSteps = 0): PublicWaitingInstance => ({ cause: "earlierSignals", hostingInstance: hosting("order-1"), occurrence: run("remind"), stepName: "Remind warehouse", dueAt: due, moreSteps });
const dates = (stepName?: string): Extract<PublicWaitingInstance, { cause: "earlierDates" }> => ({
  cause: "earlierDates", hostingInstance: hosting("order-1"), occurrence: run("close"), stepName: "Close the case", dueAt: due, moreSteps: 0,
  follows: { occurrence: run("remind"), ...(stepName === undefined ? {} : { stepName }) },
});
const render = (over: Partial<PublicWaitingSteps> = {}, openInstance?: (id: string) => void): string => renderToStaticMarkup(createElement(WaitingStepsSection, {
  waiting: { instances: [entry()], moreInstances: 0, notKnown: [], moreNotKnown: 0, ...over }, ...(openInstance === undefined ? {} : { openInstance }),
}));
const one = (over: Partial<Calls>): string => words(render({ instances: [entry(over)] }));
/** What a person reads. */
const words = (html: string): string => html.replaceAll("<!-- -->", "").replace(/<[^>]*>/gu, "").replaceAll("&#x27;", "'");

test("a waiting step is told with its name, its date, what it waits for and what a person can do", () => {
  const html = render();
  assert.ok(words(html).includes(`“Remind warehouse” was due on ${zonedDate(due)} and waits. This instance has done very much while “Book carrier” has not finished. It goes on once that has finished. If it takes long, look whether its Worker or service runs, or end the instance with Cancel Process.`), words(html));
  assert.match(html, new RegExp(`<time dateTime="${due}">`, "u"));
  assert.ok(words(html).includes("Process Order version 3, instance order-1"), words(html));
  // Scripts, automatic steps and repeats of failed ones can be among them, and a step can wait that no Worker has taken yet, so the
  // words name no Timer and no service that was asked, and no part of the host that runs them.
  assert.doesNotMatch(words(html), /timer|temporal|workflow|activity|incident|answer/iu);
});

test("a step that waits for the instance's earlier Signals is told so, with what to look at where that takes long", () => {
  const text = words(render({ instances: [signals()] }));
  assert.ok(text.includes(`“Remind warehouse” was due on ${zonedDate(due)} and waits. It goes on by itself once the Signals that this instance sent earlier are delivered. That usually takes a moment, but after a new start of the engine Workers it can take half an hour or more. If that takes long, look whether an engine Worker runs and whether this page says “Messages and new starts stand still”.`), text);
  assert.ok(text.includes("Process Order version 3, instance order-1"), text);
  // A cancellation gets no answer while that part of the engine stands, so it is no way out here, and no call is waited for.
  assert.doesNotMatch(text, /Cancel Process|has done very much|finished|timer|temporal|workflow|activity|incident|answer/iu);
  assert.ok(words(render({ instances: [signals(3)] })).includes(`${zonedDate(due)} and waits, as do 3 other steps of this instance.`));
});

test("a step that waits for earlier dates names the step that it follows, by its ID where the file has no name, and what ends a loop of them", () => {
  const text = words(render({ instances: [dates("Remind")] }));
  assert.ok(text.includes(`“Close the case” was due on ${zonedDate(due)} and waits. It waits for earlier dates: it follows “Remind”. If those dates never end, as in a loop that repeats a date already passed, end the instance with Cancel Process.`), text);
  assert.doesNotMatch(text, /soon|Signal|has done very much|timer|temporal|workflow|activity|incident|answer/iu);
  assert.match(render({ instances: [dates()] }), /it follows <code>remind<\/code>\./u);
});

test("a step that waits for a free place is told so, with the step after whose end it is looked at again and the date of that", () => {
  const endsAt = new Date(2020, 11, 31, 9, 40).toISOString();
  const html = render({ instances: [{ ...dates("Remind"), cause: "freePlace", followsDueAt: endsAt }] });
  assert.ok(words(html).includes(`“Close the case” was due on ${zonedDate(due)} and waits. It waits for a free place, since this instance has nearly as many Timers and automatic steps open as it may have (64). It is looked at again when “Remind”, due on ${zonedDate(endsAt)}, has ended.`), words(html));
  assert.match(html, new RegExp(`<time dateTime="${endsAt}">`, "u"));
  assert.doesNotMatch(words(html), /earlier dates|Cancel Process|temporal|workflow|activity|incident|answer/iu);
});

test("the step that is followed is told with its instance where that is another one than the waiting step's", () => {
  const followed = (own: string, follows: string): string => words(render({ instances: [{ ...dates(), occurrence: run("close", own), follows: { occurrence: run("remind", follows), stepName: "Remind" } }] }));
  assert.ok(followed("order-1", "called-7").includes("it follows “Remind” in called instance called-7."), followed("order-1", "called-7"));
  assert.ok(followed("called-7", "order-1").includes("it follows “Remind” in instance order-1."), followed("called-7", "order-1"));
  assert.ok(followed("called-7", "called-7").includes("it follows “Remind”. "), followed("called-7", "called-7"));
});

test("the heading holds for every cause", () => {
  for (const instances of [[entry()], [signals()], [dates()]]) assert.match(render({ instances }), /<h3>Steps that are due and wait<\/h3>/u);
});

test("the other waiting steps of the instance are counted in its entry", () => {
  assert.ok(one({ moreSteps: 1 }).includes(`${zonedDate(due)} and waits, as does 1 other step of this instance.`));
  assert.ok(one({ moreSteps: 70 }).includes(`${zonedDate(due)} and waits, as do 70 other steps of this instance.`));
});

test("several steps that have not finished are told as several, a few by name and the other runs counted", () => {
  const two = { awaitedSteps: [{ occurrence: run("book"), stepName: "Book carrier" }, { occurrence: run("pay") }] as Calls["awaitedSteps"] };
  const text = one(two);
  assert.ok(text.includes("while “Book carrier” and pay have not finished. It goes on once they have finished. If it takes long, look whether their Workers or services run, or end the instance with Cancel Process."), text);
  assert.match(render({ instances: [entry(two)] }), /<code>pay<\/code>/u);
  assert.ok(one({ moreAwaitedCalls: 99 }).includes("while “Book carrier” and 99 other runs of steps have not finished. It goes on once they have finished."));
  const three = ["a", "b", "c"].map((id) => ({ occurrence: run(id) })) as unknown as Calls["awaitedSteps"];
  assert.ok(one({ awaitedSteps: three, moreAwaitedCalls: 1 }).includes("while a, b, c and 1 other run of a step have not finished."));
  assert.ok(one({ awaitedSteps: three }).includes("while a, b and c have not finished."));
});

test("a step without a name is told by its ID, one of a called Process names its instance, and the instance can be opened", () => {
  const called = entry({ stepName: undefined as never, occurrence: run("remind", "called-9") });
  const html = render({ instances: [called] }, () => undefined);
  assert.ok(words(html).includes("remind was due on"), words(html));
  assert.ok(words(html).includes("instance order-1 in called instance called-9"), words(html));
  assert.match(html, /<button[^>]*aria-label="Open Process instance order-1"/u);
  assert.doesNotMatch(render(), /<button|may no longer/u);
  assert.ok(one({ mayBeOver: true }).includes("This step may no longer be waiting."));
  assert.ok(one({ mayBeOver: true, moreSteps: 2 }).includes("These steps may no longer be waiting."));
});

test("an instance whose waiting steps cannot be told is named as such", () => {
  const text = words(render({ instances: [], notKnown: [hosting("order-7")] }, () => undefined));
  assert.ok(text.includes("Which steps of this instance wait is not known."), text);
  assert.match(render({ instances: [], notKnown: [hosting("order-7")] }, () => undefined), /<button[^>]*aria-label="Open Process instance order-7"/u);
});

test("what the list leaves out is counted", () => {
  assert.doesNotMatch(words(render()), /more instance|not listed/u);
  assert.ok(words(render({ moreInstances: 1 })).includes("And 1 more instance has waiting steps and is not listed here."));
  assert.ok(words(render({ moreInstances: 12 })).includes("And 12 more instances have waiting steps and are not listed here."));
  assert.ok(words(render({ moreNotKnown: 1 })).includes("Of 1 more instance it is not known either which steps wait."));
  assert.ok(words(render({ moreNotKnown: 5 })).includes("Of 5 more instances it is not known either which steps wait."));
});

type Section = Readonly<{ waiting: PublicWaitingSteps; openInstance?: (processInstanceId: string) => void }>;

async function loadSection(): Promise<ComponentType<Section>> {
  const built = await build({
    configFile: false,
    logLevel: "silent",
    build: {
      minify: false,
      ssr: fileURLToPath(new URL("../src/waiting-steps.tsx", import.meta.url)),
      target: "esnext",
      write: false,
      rollupOptions: { external: (id) => dependencies.includes(id as typeof dependencies[number]) },
    },
  });
  if (Array.isArray(built) || !("output" in built)) throw new Error("Unexpected waiting steps build result.");
  const chunk = built.output.find((entry) => entry.type === "chunk");
  if (chunk === undefined) throw new Error("The waiting steps test bundle is missing.");
  let runnable = chunk.code;
  for (const dependency of dependencies) {
    for (const quote of ["'", '"']) {
      runnable = runnable.replaceAll(`${quote}${dependency}${quote}`, JSON.stringify(import.meta.resolve(dependency)));
    }
  }
  const module = await import(`data:text/javascript;base64,${Buffer.from(runnable).toString("base64")}`) as { WaitingStepsSection: ComponentType<Section> };
  return module.WaitingStepsSection;
}
