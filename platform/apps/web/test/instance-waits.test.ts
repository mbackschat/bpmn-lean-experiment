/** The open waits of one Process instance with their dates and why a due step waits, over a committed state and a reading that stand-ins make. */
import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";
import { test } from "node:test";

import type { PublicCommittedExecution, PublicInstanceWaitingSteps, WaitingStep, WaitingStepsReading } from "@bpmn-lean/platform-contracts";
import { createElement, Fragment } from "react";
import type { ReactNode } from "react";
import { renderToStaticMarkup } from "react-dom/server";
import { build } from "vite";

const dependencies = ["react/jsx-runtime", "react", "@bpmn-lean/platform-contracts", "@bpmn-lean/platform-ui-kit"] as const;
const waitNotes = await loadNotes();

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
  assert.ok(row(html, "Remind").endsWith(", due 31 December 2020 at 09:12"), row(html, "Remind"));
  assert.match(html, new RegExp(`<time dateTime="${at(12)}">`, "u"));
  assert.doesNotMatch(row(html, "Book"), /due/u);
  assert.doesNotMatch(words(html), /waiting|was read|steps wait/u);
});

test("a step that waits says on its open wait why, in the words of the Incidents page", () => {
  const html = render(state(timer("Remind"), timer("Close"), timer("Tell"), effect("Book")),
    read([step("Remind", calls), step("Close", follows("Remind")), step("Tell", signals)], ["Book"]));
  assert.ok(row(html, "Remind").includes("Due and waiting. This instance has done very much while Book has not finished. It goes on once that has finished."), row(html, "Remind"));
  assert.ok(row(html, "Close").includes("Due and waiting. It waits for earlier dates: it follows Remind."), row(html, "Close"));
  assert.ok(row(html, "Tell").includes("Due and waiting. It goes on by itself once the Signals that this instance sent earlier are delivered. If that takes long, look whether an engine Worker runs and whether the Incidents page says “Messages and new starts stand still”."), row(html, "Tell"));
  assert.doesNotMatch(row(html, "Book"), /waiting/u);
  assert.ok(words(html).includes("What waits, and why, was read on 31 December 2020 at 09:30; it may have changed since."), words(html));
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
  const one = render(state(timer("Remind"), effect("Pay")), read([step("Remind", calls)], ["Book", "Pay"]));
  assert.ok(row(one, "Remind").includes("while Pay has not finished."), row(one, "Remind"));
  // A step that the reading names and the state does not list as open is on no row, and is counted as of then.
  const other = render(state(timer("Tell")), read([step("Gone", signals), step("Tell", signals)], [], 3));
  assert.doesNotMatch(words(other), /Gone/u);
  assert.ok(words(other).includes("4 more steps waited then that are not marked above."), words(other));
  assert.ok(words(render(state(timer("Tell")), read([step("Gone", signals)]))).includes("1 more step waited then that is not marked above."));
});

test("of an instance that goes on no more, and of a step that the state shows as due later, nothing is said to wait", () => {
  const reading = read([step("Remind", signals)]);
  assert.match(words(render(state(timer("Remind")), reading)), /Due and waiting/u);
  for (const over of [{ ...state(timer("Remind")), stopped: "stoppedByEngine" }, { ...state(timer("Remind")), released: true }]) {
    const html = render(over as unknown as PublicCommittedExecution, reading);
    assert.doesNotMatch(words(html), /waiting|was read/u);
    assert.match(row(html, "Remind"), /due 31 December/u);
  }
  const later = open("Remind", { kind: "timer", deadlineMs: Date.parse(at(45)), recurrence: null });
  assert.doesNotMatch(words(render(state(later), reading)), /Due and waiting/u);
  // A job says when it is due, and a step that the state gives no date takes that of the reading once it waits.
  assert.match(row(render(state(open("Book", { kind: "job", phase: "before", flow: null, dueMs: Date.parse(at(12)) })), null), "Book"), /due 31 December 2020 at 09:12/u);
  assert.match(row(render(state(effect("Remind")), reading), "Remind"), /due 31 December 2020 at 09:12Due and waiting\./u);
});

test("where it cannot be told, the page says so, and only beside open waits", () => {
  const waiting = state(timer("Remind"));
  assert.ok(words(render(waiting, "unknown")).includes("Whether steps wait could not be asked."));
  assert.ok(words(render(waiting, { readAt: null, waitingSteps: null })).includes("Whether steps wait was not read yet."));
  assert.ok(words(render(waiting, { readAt: at(30), waitingSteps: "notKnown" })).includes("Which steps of this instance wait is not known."));
  assert.doesNotMatch(words(render(waiting, { readAt: at(30), waitingSteps: null })), /wait is|was read/u);
  for (const view of ["unknown", { readAt: null, waitingSteps: null }] as const) assert.doesNotMatch(words(render(state(), view)), /steps wait/u);
});

type Notes = (current: PublicCommittedExecution, view: PublicInstanceWaitingSteps | "unknown" | null) => Readonly<{ of(wait: PublicCommittedExecution["state"]["openWaits"][number]): ReactNode; rest: ReactNode }>;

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
  const module = await import(`data:text/javascript;base64,${Buffer.from(runnable).toString("base64")}`) as { waitNotes: Notes };
  return module.waitNotes;
}
