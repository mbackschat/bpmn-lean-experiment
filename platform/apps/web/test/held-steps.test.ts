/** The held steps on the Incidents page: what an operator reads of each, and what is told after one more attempt was asked for. */
import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";
import { test } from "node:test";

import type { IncidentActionResult, PublicHeldStep, PublicIncidentSnapshot, PublicListedHeldStep } from "@bpmn-lean/platform-contracts";
import { createElement, isValidElement } from "react";
import type { ComponentType, ReactElement, ReactNode } from "react";
import { renderToStaticMarkup } from "react-dom/server";
import { build } from "vite";

import { heldStepReasonText, heldStepReceivedText, releaseNotices } from "../src/held-step-release.ts";
import type { HeldStepReleaseNotice } from "../src/held-step-release.ts";
import type { HeldStepReleases } from "../src/held-steps.tsx";
import { IncidentActionOperation, auditedIncidentActionLabel, auditedSubjectLabel } from "../src/incident-action-operation.ts";
import { IncidentOperationsApiError } from "../src/incident-operations-api.ts";
import { pageOf } from "./hook-page.ts";
import { clickButton, clickConfirm } from "./shared-button.ts";

const dependencies = ["react/jsx-runtime", "react", "@bpmn-lean/platform-contracts", "@bpmn-lean/platform-ui-kit"] as const;
const HeldSteps = await loadSection();

function heldStep(number: number, processInstanceId = "order-1"): PublicHeldStep {
  return {
    hostingInstance: { processInstanceId: "order-1", definition: { processId: "Order", version: 1 } },
    heldStep: {
      id: { life: "life-1", number, occurrence: { processInstanceId, elementId: "Charge", activation: 1 } },
      heldAt: "2026-12-28T00:00:00.000Z", reason: "answerTooLarge", received: "answer",
    },
  } as unknown as PublicHeldStep;
}

const held = heldStep(1);
const interaction = { kind: "releaseHeldStep", heldStepId: held.heldStep.id } as const;
const answered = (rest: object) => ({ actionId: "allow", interaction, ...rest }) as IncidentActionResult;
const listOf = (heldSteps: readonly PublicHeldStep[], rest: object = {}) =>
  ({ incidents: [], ...(heldSteps.length === 0 ? {} : { heldSteps }), ...rest }) as unknown as PublicIncidentSnapshot;

test("a held step shows its Process, step, time, reason and what had arrived, with one button that says what it does", () => {
  const html = render([held, heldStep(2, "called-1")]);
  for (const text of ["Order", "order-1", "Charge", heldStepReasonText.answerTooLarge, heldStepReceivedText.answer, "2026-12-28T00:00:00.000Z"]) {
    assert.ok(html.includes(text), text);
  }
  assert.match(html, /in called instance <code>called-1<\/code>/u);
  const id = /<p[^>]* id="([^"]+)"[^>]*>\s*One more attempt calls the handler of the step again, and anything the handler writes outside this Process can be written again\.\s*The call has the same idempotency key: a handler that keeps its answers under that key brings the same answer until the kept one is repaired too\.\s*<\/p>/u
    .exec(html)?.[1];
  assert.ok(id !== undefined);
  assert.equal(html.match(new RegExp(`<button[^>]* aria-describedby="${id}"[^>]*>Allow one more attempt</button>`, "gu"))?.length, 2);
  assert.doesNotMatch(html, /incident|Retry/iu);
  assert.equal(render([]), "");
});

test("a step held before a Script that names too much says that a Script is the reason, and what counts as naming everything", () => {
  const html = render([{ ...heldStep(1), heldStep: { ...heldStep(1).heldStep, reason: "tooMuchForScript" } } as PublicListedHeldStep]);
  assert.match(html, /leads to a Script that names more text than the engine hands to a script \(64 KiB\)\. Shorten the texts, or let the script name fewer variables\..*this, globalThis, eval, Function, constructor or \\u counts as naming every variable, also in a comment/u);
});

test("a held Script says why it stopped and that another attempt runs it again, and nothing of a handler or of a corrected value", () => {
  const script = (number: number, reason = "scriptThrew") => ({ ...heldStep(number), heldStep: { ...heldStep(number).heldStep, reason, script: true } }) as PublicListedHeldStep;
  const html = render([script(1), script(2, "limitReached")]);
  assert.ok(html.includes(heldStepReasonText.scriptThrew) && html.includes(heldStepReasonText.limitReached));
  assert.doesNotMatch(html, /handler|idempotency/u);
  const id = /<p[^>]* id="([^"]+)"[^>]*>Of a step that is a script: One more attempt runs the same script again\. The script is given the values that its step began with, so changing a variable now does not help\. If it ends the same way, cancel the Process instance under Operations, Process instances, correct the model and deploy it, then every process of another file that calls it, and start again\.<\/p>/u
    .exec(html)?.[1];
  assert.ok(id !== undefined);
  assert.equal(html.split(`aria-describedby="${id}"`).length, 3);
  const unnamed = render([script(1, "scriptVarUnnamed")]);
  assert.match(unnamed, /too long together to give a script all of them, so it got only those of the variables whose names are written out in it\. Write out the name of every variable that the script reads\./u);
  const both = render([held, script(2)]);
  assert.match(both, /calls the handler of the step again/u);
  assert.equal(both.split(`aria-describedby="${id}"`).length, 2);

  assert.match(asked(script(1)), /This allows one attempt, not a series\. One more attempt runs the same script again\./u);
  assert.doesNotMatch(asked(script(1)), /handler/u);
});

test("a held Timer or asynchronous step warns of no handler, since none was called, and an answer or a failure does", () => {
  const step = (number: number, received: string, role?: string) => {
    const { heldStep: { id, ...rest }, ...held } = heldStep(number);
    return { ...held, heldStep: { ...rest, id: { ...id, occurrence: { ...id.occurrence, ...(role === undefined ? {} : { role }) } }, reason: "stepFailed", received } } as PublicListedHeldStep;
  };
  const note = /<p[^>]* id="([^"]+)"[^>]*>Of a step where nothing had arrived: One more attempt only tries to go on from the Timer or the asynchronous step that had come due\. It calls no handler again, so nothing outside this Process is written twice\.<\/p>/u;
  const html = render([step(1, "none"), step(2, "none", "job")]);
  const id = note.exec(html)?.[1];
  assert.ok(id !== undefined);
  assert.equal(html.split(`aria-describedby="${id}"`).length, 3);
  assert.doesNotMatch(html, /idempotency|can be written again/u);
  assert.match(asked(step(1, "none")), /This allows one attempt, not a series\. One more attempt only tries to go on/u);
  assert.doesNotMatch(asked(step(1, "none")), /calls the handler/u);
  for (const received of ["answer", "failure", "unknown"]) {
    assert.doesNotMatch(render([step(1, received)]), note);
    assert.match(asked(step(1, received)), /It calls the handler of the step again/u, received);
  }
});

/** What the question of the one held step says after its button was pressed. */
function asked(held: PublicListedHeldStep): string {
  const page = pageOf(() => (HeldSteps as (props: Section) => ReactElement | null)({
    entries: [held], releases: { notice: null, busy: false, allowed: () => false, release: () => undefined, resubmit: () => undefined } }));
  const { columns, rows } = partsOf(page.result).find((props) => props.columns !== undefined)!;
  clickButton(columns!.at(-1)!.cell(rows![0]!).props, click());
  page.draw();
  const dialog = partsOf(page.result).find((props) => props.isOpen === true) as { children?: ReactNode };
  const question = renderToStaticMarkup(createElement("div", null, dialog.children));
  page.leave();
  return question;
}

test("a held step says that it may be over only where something was done in its instance since", () => {
  const line = "This step may no longer be held.";
  const html = render([held, { ...heldStep(2), mayBeOver: true }]);
  assert.equal(html.split(line).length, 2);
  assert.ok(html.indexOf(line) > html.lastIndexOf("Charge</code>"));
});

test("a question about a step that leaves the list is closed and told, and never comes back by itself", () => {
  const nothing = () => undefined;
  const released: PublicHeldStep[] = [];
  let entries: readonly PublicListedHeldStep[] = [held];
  const page = pageOf(() => (HeldSteps as (props: Section) => ReactElement | null)({
    entries, releases: { notice: null, busy: false, allowed: () => false, release: (step) => { released.push(step); }, resubmit: nothing },
  }));
  const show = (next: readonly PublicListedHeldStep[]) => { entries = next; page.draw(); };
  const ask = (index: number) => {
    const { columns, rows } = part("columns");
    clickButton(columns!.at(-1)!.cell(rows![index]!).props, click());
    page.draw();
  };
  const part = (name: keyof Part) => partsOf(page.result).find((props) => props[name] !== undefined)!;
  const isAsked = () => partsOf(page.result).some(({ isOpen }) => isOpen === true);
  const line = "The question about step Charge was closed, because the list does not show this hold any more. No further attempt was asked for.";
  const text = () => page.result === null ? "" : renderToStaticMarkup(page.result);

  ask(0);
  show([held, heldStep(2)]);
  assert.ok(isAsked(), "the same hold in a new list is still the one that was asked for");
  show([]);
  assert.ok(!isAsked());
  assert.ok(text().includes(line), "the section stays to say it, also where no other step is held");
  show([heldStep(2)]);
  assert.ok(!isAsked(), "another step brings no question about the first");
  show([held, heldStep(2)]);
  assert.ok(!isAsked(), "nor does the first one, held in the list again");
  ask(1);
  assert.ok(isAsked());
  assert.ok(!text().includes(line), "a new question ends what was said of the old one");
  clickConfirm(part("onConfirm"), click(2));
  page.draw();
  assert.ok(isAsked() && released.length === 0, "the second click of the pair that opened the question releases nothing");
  clickConfirm(part("onConfirm"), click());
  page.draw();
  assert.deepEqual([released.map(({ heldStep: { id } }) => id.number), isAsked()], [[2], false]);
  show([held]);
  assert.ok(!text().includes(line), "a question that was answered is not told as closed");
  page.leave();
});

test("a hold whose permission was given offers no second one, and an uncertain release closes every other", () => {
  const allowed = render([held, heldStep(2)], { allowed: ({ heldStep: { id } }) => id.number === 1 });
  assert.match(allowed, /One more attempt is allowed/u);
  assert.equal(allowed.match(/<button/gu)?.length, 1);

  const notice = { message: "It is not known yet.", tone: "status", resubmit: true } as const;
  const uncertain = render([held], { notice });
  assert.match(uncertain, /<button(?![^>]* disabled=)[^>]*>Submit the same permission again</u);
  assert.match(uncertain, /<button[^>]* disabled=""[^>]*>Allow one more attempt</u);
  assert.match(render([], { notice: { ...notice, resubmit: false } }), /It is not known yet\./u, "the end is told although no step is held any more");
});

test("after an unknown outcome the list tells what it shows, which may be older than the action", async () => {
  const unknown = answered({ state: "outcomeUnknown" });
  const told = async (list: PublicIncidentSnapshot | null) => (await notices(async () => unknown, async () => list)).at(-1)!;
  const still = await told(listOf([held]));
  assert.match(still.message, /is unknown\..*The list still shows this hold and may be older than this action\. If it stays there, you can allow one more attempt\.$/u);
  for (const list of [listOf([]), listOf([heldStep(2)])]) {
    assert.match((await told(list)).message, /not held in that way any more: the attempt was allowed, or the step went on or ended\./u);
  }
  const unread = (instances?: readonly object[]) => listOf([], { unread: { causes: [{}], ...(instances === undefined ? {} : { instances }) } });
  const another = { hostingInstance: { processInstanceId: "another" } };
  const incomplete = [
    listOf([], { lostRecords: 1 }), listOf([], { unread: { causes: [{ cause: "notReadYet" }] } }),
    ...[{ omittedInstances: 1 }, { unnamed: 1 }].map((more) => listOf([], { unread: { causes: [{}], instances: [another], ...more } })),
  ];
  for (const list of [unread(), unread([{ hostingInstance: held.hostingInstance }]), ...incomplete]) {
    assert.match((await told(list)).message, /whether the step is still held is not known\.$/u);
  }
  for (const list of [unread([another]), listOf([], { unread: { causes: [{ cause: "taskCompleted" }] } })]) {
    assert.match((await told(list)).message, /not held in that way any more/u);
  }
  // The list shows the holds of the instances known longest, and counts the others.
  for (const list of [listOf([], { omittedHeldSteps: 1 }), listOf([heldStep(2)], { omittedHeldSteps: 40 })]) {
    assert.match((await told(list)).message, / The list does not show every held step, and not this one, so whether it is still held is not known\.$/u);
  }
  assert.match((await told(listOf([held], { omittedHeldSteps: 1 }))).message, /The list still shows this hold/u);
  assert.match((await told(null)).message, /could not be read again/u);
  assert.equal(still.resubmit, false, "an ended release is not submitted again");
});

test("a release of a hold that is over never says that nothing was allowed, or that the step is held as an older list shows it", async () => {
  const over = answered({ state: "rejected", engineResult: { kind: "heldStepOver" } });
  // Another operator's release used the hold, and the stored list, not read since, still shows it at the second click.
  for (const [list, rest] of [[listOf([held]), / The list still shows it and is older than this answer\. If the step is held again, it appears in the list as a new entry\.$/u],
    [listOf([]), / If the step is held again, it appears in the list as a new entry\.$/u],
    [listOf([], { omittedHeldSteps: 1 }), / If the step is held again, that is a new entry, which may not appear at once, since the list does not show every held step\.$/u], [null, / The held steps could not be read again\.$/u]] as const) {
    const { message, tone, resubmit } = (await notices(async () => over, async () => list)).at(-1)!;
    assert.deepEqual([tone, resubmit], ["error", false]);
    assert.match(message, /^Step Charge is not held in that way any more: an attempt was allowed, or the step went on or ended\./u);
    assert.match(message, rest);
    assert.doesNotMatch(message, /nothing was allowed|still held|you can allow/u);
  }
});

test("each end of a release is told for what it is, and only a given permission as a success", async () => {
  const refused = new IncidentOperationsApiError(409, "conflict", "The action conflicts.");
  const ends: readonly (readonly [answer: () => Promise<IncidentActionResult>, tone: HeldStepReleaseNotice["tone"], message: RegExp])[] = [
    [async () => answered({ state: "committed" }), "success", /^One more attempt of step Charge is allowed\./u],
    [async () => answered({ state: "rejected", engineResult: { kind: "heldStepOver" } }), "error", /not held in that way any more/u],
    [async () => answered({ state: "rejected", engineResult: { kind: "processClosed", status: "completed" } }), "error", /root Process is completed, so no attempt can follow\.$/u],
    [async () => answered({ state: "rejected", engineResult: { kind: "processStopped" } }), "error", /^The root Process has stopped, so no attempt can follow\.$/u],
    [async () => answered({ state: "rejected", engineResult: { kind: "semantic", outcome: "rejected" } }), "error", /^The engine refused one more attempt of step Charge\.$/u],
    [async () => { throw refused; }, "error", /sent nothing to the Process\. The action conflicts\./u],
  ];
  for (const [answer, tone, message] of ends) {
    const [pending, ended, ...more] = await notices(answer, async () => listOf([]));
    assert.deepEqual([pending?.tone, pending?.resubmit, ended?.tone, ended?.resubmit, more], ["status", false, tone, false, []], String(message));
    assert.match(ended!.message, message);
  }
});

test("a release whose end stays uncertain is submitted again under its own action ID, and reads no list before it ended", async () => {
  const sent: string[] = [];
  const answers = [() => { throw new TypeError("network unavailable"); }, () => answered({ state: "indeterminate" }), () => answered({ state: "committed" })];
  const operation = new IncidentActionOperation({ submitAction: async (actionId, request) => {
    sent.push(`${actionId} ${JSON.stringify(request)}`);
    return answers.shift()!();
  } });
  operation.begin("allow", interaction);
  let reads = 0;
  const course = async () => await collected(releaseNotices(operation, held, async () => { reads += 1; return listOf([]); }));
  for (const text of [/network unavailable\. Submit it again: the same permission is never given twice\.$/u, /not known yet.* goes on sending it by itself.* may go first\. Cancel Process on the page of the instance does not wait for it\. Submit it again to ask how it stands; the same permission is never given twice\.$/u]) {
    const last = (await course()).at(-1)!;
    assert.deepEqual([last.tone, last.resubmit, reads], ["status", true, 0]);
    assert.match(last.message, text);
  }
  assert.equal((await course()).at(-1)?.tone, "success");
  assert.deepEqual([sent.length, new Set(sent).size, reads], [3, 1, 1]);
});

test("the action history names a release by its step and hold", () => {
  const event = { actionKind: "releaseHeldStep", heldStepId: held.heldStep.id } as const;
  assert.equal(auditedSubjectLabel(event), "order-1 / Charge / activation 1 / hold 1");
  assert.equal(auditedIncidentActionLabel(event.actionKind), "Allow one more attempt");
});

async function notices(submitAction: () => Promise<IncidentActionResult>, readList: () => Promise<PublicIncidentSnapshot | null>) {
  const operation = new IncidentActionOperation({ submitAction });
  operation.begin("allow", interaction);
  return await collected(releaseNotices(operation, held, readList));
}

async function collected(course: AsyncIterable<HeldStepReleaseNotice>): Promise<readonly HeldStepReleaseNotice[]> {
  const all: HeldStepReleaseNotice[] = [];
  for await (const notice of course) all.push(notice);
  return all;
}

/** A mouse click at this moment; `detail` 2 is the second of a pair. */
const click = (detail = 1): Click => ({ detail, timeStamp: performance.now(), nativeEvent: { pointerType: "mouse" } });
type Click = Readonly<{ detail: number; timeStamp: number; nativeEvent: object }>;

type Part = Readonly<{
  children?: ReactNode; isOpen?: boolean; onConfirm?: () => void;
  columns?: readonly Readonly<{ cell: (row: PublicListedHeldStep) => ReactElement<Part> }>[]; rows?: readonly PublicListedHeldStep[];
}>;

function partsOf(node: ReactNode): readonly Part[] {
  if (Array.isArray(node)) return node.flatMap(partsOf);
  return isValidElement<Part>(node) ? [node.props, ...partsOf(node.props.children)] : [];
}

type Section = Readonly<{ entries: readonly PublicListedHeldStep[]; releases: HeldStepReleases }>;

function render(entries: readonly PublicListedHeldStep[], releases: Partial<HeldStepReleases> = {}): string {
  const nothing = () => undefined;
  return renderToStaticMarkup(createElement(HeldSteps, {
    entries, releases: { notice: null, busy: false, allowed: () => false, release: nothing, resubmit: nothing, ...releases },
  }));
}

async function loadSection(): Promise<ComponentType<Section>> {
  const built = await build({
    configFile: false,
    logLevel: "silent",
    build: {
      minify: false,
      ssr: fileURLToPath(new URL("../src/held-steps.tsx", import.meta.url)),
      target: "esnext",
      write: false,
      rollupOptions: { external: (id) => dependencies.includes(id as typeof dependencies[number]) },
    },
  });
  if (Array.isArray(built) || !("output" in built)) throw new Error("Unexpected held steps build result.");
  const chunk = built.output.find((entry) => entry.type === "chunk");
  if (chunk === undefined) throw new Error("The held steps test bundle is missing.");
  let runnable = chunk.code;
  for (const dependency of dependencies) {
    for (const quote of ["'", '"']) {
      runnable = runnable.replaceAll(`${quote}${dependency}${quote}`, JSON.stringify(import.meta.resolve(dependency)));
    }
  }
  const module = await import(`data:text/javascript;base64,${Buffer.from(runnable).toString("base64")}`) as { HeldSteps: ComponentType<Section> };
  return module.HeldSteps;
}
