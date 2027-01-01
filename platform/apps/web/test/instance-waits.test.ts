/** The open waits of one Process instance with their dates and why a due step waits, over a committed state and a reading that stand-ins make. */
import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";
import { test } from "node:test";

import type { PublicCommittedExecution, PublicInstanceWaitingSteps, WaitingStep, WaitingStepsReading } from "@bpmn-lean/platform-contracts";
import { createElement, Fragment } from "react";
import type { ReactNode } from "react";
import { renderToStaticMarkup } from "react-dom/server";
import { build } from "vite";

import { zonedDate } from "../src/timer-start-texts.ts";
import { pageOf, visibleBrowser } from "./hook-page.ts";

const dependencies = ["react/jsx-runtime", "react", "@bpmn-lean/platform-contracts", "@bpmn-lean/platform-ui-kit"] as const;
const { waitNotes, useInstanceWaits } = await loadNotes();

/** In the reader's own zone, so that the words are the same wherever the test runs. */
const at = (minute: number): string => new Date(2020, 11, 31, 9, minute).toISOString();
const occurrence = (elementId: string) => ({ processInstanceId: "order-1", elementId, activation: 1 });
const open = (elementId: string, detail: object) => ({ id: occurrence(elementId), definition: null, input: null, detail });
const timer = (elementId: string) => open(elementId, { kind: "timer", deadlineMs: Date.parse(at(12)), recurrence: null });
const effect = (elementId: string) => open(elementId, { kind: "effect" });
const state = (...openWaits: readonly object[]) => ({ state: { instanceId: "order-1", status: "running", openWaits } }) as unknown as PublicCommittedExecution;
const step = (elementId: string, why: object): WaitingStep => ({ occurrence: occurrence(elementId), dueAt: at(12), ...why }) as WaitingStep;
const calls = { cause: "calls" } as const;
const signals = { cause: "earlierSignals" } as const;
const follows = (elementId: string) => ({ cause: "earlierDates", follows: occurrence(elementId) }) as const;
const read = (steps: readonly WaitingStep[], awaited: readonly string[] = [], moreSteps = 0): PublicInstanceWaitingSteps => ({
  readAt: at(30), waitingSteps: { steps: steps as WaitingStepsReading["steps"], moreSteps, awaitedCalls: awaited.map(occurrence), moreAwaitedCalls: 0 },
});
/** The open waits as the Diagram tab lists them, with what is noted on each and below the list. */
const render = (current: PublicCommittedExecution, view: PublicInstanceWaitingSteps | "unknown" | null): string => {
  const notes = waitNotes(current, view);
  return renderToStaticMarkup(createElement(Fragment, null,
    createElement("ul", null, current.state.openWaits.map((wait) => createElement("li", { key: wait.id.elementId }, createElement("code", null, wait.id.elementId), notes.of(wait)))),
    notes.rest));
};
/** What a person reads. */
const words = (html: string): string => html.replaceAll("<!-- -->", "").replace(/<[^>]*>/gu, "").replaceAll("&#x27;", "'");
/** What stands in the row of the open wait of `elementId`. */
const row = (html: string, elementId: string): string => words(html.split("<li>").find((part) => part.startsWith(`<code>${elementId}</code>`))?.split("</li>")[0] ?? "");

test("an open Timer wait shows its date, and without a waiting reading nothing more", () => {
  const html = render(state(timer("Remind"), effect("Book")), null);
  assert.ok(row(html, "Remind").endsWith(`, due ${zonedDate(at(12))}`), row(html, "Remind"));
  assert.match(html, new RegExp(`<time dateTime="${at(12)}">`, "u"));
  assert.doesNotMatch(row(html, "Book"), /due/u);
  assert.doesNotMatch(words(html), /waiting|was read|steps wait/u);
});

test("a step that waits says on its open wait why, in the words of the Incidents page", () => {
  const html = render(state(timer("Remind"), timer("Close"), timer("Tell"), effect("Book")),
    read([step("Remind", calls), step("Close", follows("Remind")), step("Tell", signals)], ["Book"]));
  assert.ok(row(html, "Remind").includes("Due and waiting. This instance has done very much while Book has not finished. It goes on once that has finished."), row(html, "Remind"));
  assert.ok(row(html, "Close").includes("Due and waiting. It waits for earlier dates: it follows Remind."), row(html, "Close"));
  assert.ok(row(html, "Tell").includes("Due and waiting. It goes on by itself once the Signals that this instance sent earlier are delivered. That usually takes a moment, but after a new start of the engine Workers it can take half an hour or more. If that takes long, look whether an engine Worker runs and whether the Incidents page says “Messages and new starts stand still”."), row(html, "Tell"));
  assert.doesNotMatch(row(html, "Book"), /waiting/u);
  assert.ok(words(html).includes(`What waits, and why, was read on ${zonedDate(at(30))}; it may have changed since.`), words(html));
});

test("a followed step of another instance than the waiting one is told with its instance", () => {
  const called = { ...open("Charge", { kind: "timer", deadlineMs: Date.parse(at(12)), recurrence: null }), id: { processInstanceId: "called-7", elementId: "Charge", activation: 1 } };
  const followed = { processInstanceId: "called-7", elementId: "Charge", activation: 1 };
  const html = render(state(timer("Close"), called), read([step("Close", { cause: "earlierDates", follows: followed })]));
  assert.ok(row(html, "Close").includes("it follows Charge in called instance called-7."), row(html, "Close"));
});

test("what the shown state no longer bears out is not said", () => {
  // The step that was followed has run, and so has one of two calls.
  const gone = render(state(timer("Close"), timer("Remind")), read([step("Remind", calls), step("Close", follows("Earlier"))], ["Book"]));
  assert.doesNotMatch(words(gone), /Due and waiting|has done very much|follows/u);
  const place = (elementId: string) => render(state(timer("Close"), timer("Remind")), read([step("Close", { ...follows(elementId), cause: "freePlace", followsDueAt: at(40) })]));
  assert.ok(row(place("Remind"), "Close").includes("It waits for a free place"), row(place("Remind"), "Close"));
  assert.doesNotMatch(words(place("Earlier")), /Due and waiting|free place/u);
  const one = render(state(timer("Remind"), effect("Pay")), read([step("Remind", calls)], ["Book", "Pay"]));
  assert.ok(row(one, "Remind").includes("while Pay has not finished."), row(one, "Remind"));
  // A step that the reading names and the state does not list as open is on no row, and is counted as of then.
  const other = render(state(timer("Tell")), read([step("Gone", signals), step("Tell", signals)], [], 3));
  assert.doesNotMatch(words(other), /Gone/u);
  assert.ok(words(other).includes("it may have changed since.At that time 4 steps that are not marked above were due and waited."), words(other));
  assert.ok(words(render(state(timer("Tell")), read([step("Gone", signals)]))).includes("At that time 1 step that is not marked above was due and waited."));
});

test("of an instance that goes on no more, and of a step that the state shows as due later, nothing is said to wait", () => {
  const reading = read([step("Remind", signals)]);
  assert.match(words(render(state(timer("Remind")), reading)), /Due and waiting/u);
  for (const over of [{ ...state(timer("Remind")), stopped: "stoppedByEngine" }, { ...state(timer("Remind")), released: true }]) {
    const html = render(over as unknown as PublicCommittedExecution, reading);
    assert.doesNotMatch(words(html), /waiting|was read/u);
    assert.ok(row(html, "Remind").includes(`due ${zonedDate(at(12))}`), row(html, "Remind"));
  }
  const later = open("Remind", { kind: "timer", deadlineMs: Date.parse(at(45)), recurrence: null });
  assert.doesNotMatch(words(render(state(later), reading)), /Due and waiting/u);
  // A job says when it is due, and a step that the state gives no date takes that of the reading once it waits.
  assert.ok(row(render(state(open("Book", { kind: "job", phase: "before", flow: null, dueMs: Date.parse(at(12)) })), null), "Book").includes(`due ${zonedDate(at(12))}`));
  assert.ok(row(render(state(effect("Remind")), reading), "Remind").includes(`due ${zonedDate(at(12))}Due and waiting.`));
});

test("where it cannot be told, the page says so, and only beside open waits", () => {
  const waiting = state(timer("Remind"));
  assert.ok(words(render(waiting, "unknown")).includes("Whether steps that are due are held up could not be asked."));
  assert.ok(words(render(waiting, { readAt: null, waitingSteps: null })).includes("Whether steps that are due are held up was not read yet."));
  assert.ok(words(render(waiting, { readAt: at(30), waitingSteps: "notKnown" })).includes("Which steps that are due are held up is not known."));
  for (const view of ["unknown", { readAt: null, waitingSteps: null }] as const) assert.doesNotMatch(words(render(state(), view)), /held up/u);
});

test("where nothing waits and a date has passed, the page says when the engine was asked", () => {
  const nothing: PublicInstanceWaitingSteps = { readAt: at(11), waitingSteps: null };
  const sentence = `A step whose date has passed may have run since this page was read. When the engine was last asked, on ${zonedDate(at(11))}, it told of no step that waits.`;
  assert.ok(words(render(state(timer("Remind")), nothing)).includes(sentence), words(render(state(timer("Remind")), nothing)));
  // A date that is still to come, or less than a minute past, says nothing of the reading.
  for (const due of [Date.now() + 3_600_000, Date.now() - 30_000]) {
    assert.doesNotMatch(words(render(state(open("Remind", { kind: "timer", deadlineMs: due, recurrence: null })), nothing)), /was last asked/u);
  }
  assert.doesNotMatch(words(render(state(effect("Book")), nothing)), /was last asked/u);
});

test("a wait is marked only where the reading and the state give its step the same date", () => {
  // A job or a Timer that is tried again keeps its identity and gets a new date.
  for (const waiting of [timer("Remind"), open("Remind", { kind: "job", phase: "before", flow: null, dueMs: Date.parse(at(12)) })]) {
    const html = render(state(waiting), read([{ ...step("Remind", signals), dueAt: at(17) }]));
    assert.doesNotMatch(words(html), /Due and waiting/u);
    assert.ok(row(html, "Remind").endsWith(`due ${zonedDate(at(12))}`), row(html, "Remind"));
    assert.ok(words(html).includes("At that time 1 step that is not marked above was due and waited."), words(html));
  }
});

test("a date that no clock names gives no date", () => {
  for (const deadlineMs of [Number.MAX_SAFE_INTEGER, Date.parse("+010000-01-01T00:00:00.000Z"), -Number.MAX_SAFE_INTEGER]) {
    const html = render(state(open("Remind", { kind: "timer", deadlineMs, recurrence: null })), read([step("Remind", signals)]));
    assert.doesNotMatch(row(html, "Remind"), /due/u);
  }
});

test("the waiting steps are asked anew for a new revision alone, and never while a question is under way", async (t) => {
  visibleBrowser(t);
  const asked: Array<(answer: PublicInstanceWaitingSteps) => void> = [];
  const api = { getInstanceWaitingSteps: () => new Promise<PublicInstanceWaitingSteps>((resolve) => { asked.push(resolve); }) };
  let revision = 1;
  // A page that reads its state by itself gets a new object with each answer.
  const page = pageOf(() => useInstanceWaits(api, "order-1", { revision } as PublicCommittedExecution, true));
  t.after(page.leave);
  await page.settle();
  for (let again = 0; again < 3; again += 1) page.draw();
  await page.settle();
  assert.equal(asked.length, 1);
  revision = 2;
  page.draw();
  await page.settle();
  assert.equal(asked.length, 1, "one question is under way");
  asked[0]!({ readAt: at(30), waitingSteps: null });
  await page.settle();
  assert.deepEqual(page.result, { readAt: at(30), waitingSteps: null });
  revision = 3;
  page.draw();
  await page.settle();
  assert.equal(asked.length, 2);
});

type Notes = Readonly<{
  waitNotes(current: PublicCommittedExecution, view: PublicInstanceWaitingSteps | "unknown" | null): Readonly<{ of(wait: PublicCommittedExecution["state"]["openWaits"][number]): ReactNode; rest: ReactNode }>;
  useInstanceWaits(api: Readonly<{ getInstanceWaitingSteps(id: string): Promise<PublicInstanceWaitingSteps> }>, id: string, current: PublicCommittedExecution, isOn: boolean): PublicInstanceWaitingSteps | "unknown" | null;
}>;

async function loadNotes(): Promise<Notes> {
  const built = await build({
    configFile: false,
    logLevel: "silent",
    build: {
      minify: false,
      ssr: fileURLToPath(new URL("../src/instance-waits.tsx", import.meta.url)),
      target: "esnext",
      write: false,
      rollupOptions: { external: (id) => dependencies.includes(id as typeof dependencies[number]) },
    },
  });
  if (Array.isArray(built) || !("output" in built)) throw new Error("Unexpected instance waits build result.");
  const chunk = built.output.find((entry) => entry.type === "chunk");
  if (chunk === undefined) throw new Error("The instance waits test bundle is missing.");
  let runnable = chunk.code;
  for (const dependency of dependencies) {
    for (const quote of ["'", '"']) {
      runnable = runnable.replaceAll(`${quote}${dependency}${quote}`, JSON.stringify(import.meta.resolve(dependency)));
    }
  }
  return await import(`data:text/javascript;base64,${Buffer.from(runnable).toString("base64")}`) as Notes;
}
