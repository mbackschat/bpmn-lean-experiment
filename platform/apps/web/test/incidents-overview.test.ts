/** The Incidents page as a whole: when it says that there is nothing, and what stands first on it. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { createElement } from "react";
import { renderToStaticMarkup } from "react-dom/server";

import { loadIncidentsPage } from "./incidents-page.ts";

const { IncidentsOverview } = await loadIncidentsPage();

const instance = { processInstanceId: "order-1", definition: { processId: "Order", version: 3 } };
const [nobody, one] = [{ count: 0, first: [] }, { count: 1, first: [instance] }];
const recovery = { atRisk: { instances: 0, oldestReadAt: null }, givenUp: nobody, actionHistory: { checkedAt: null, isLate: false } };
const whole = { withGap: nobody, recovery, retentionMs: 86_400_000 };
const atRisk = { ...whole, recovery: { ...recovery, atRisk: { instances: 1, oldestReadAt: null } } };
const incident = {
  incident: { id: { generation: 1, effectId: { processInstanceId: "order-1", elementId: "Charge", activation: 1 } }, effect: { descriptor: { protocol: "activity", operation: "charge" } } },
  hostingInstance: instance, availableInteractions: [],
};
const engine = { parts: [], more: false, ingress: { known: true, stands: [], waiting: null, cutSignals: [], failedSignals: [], unansweredMessages: [], unansweredSince: null } };
const failing = { instances: [{ instance, start: false, reason: "failed", since: null }], unnamed: 0, more: false, engine };

const render = (over: object): string => renderToStaticMarkup(createElement(IncidentsOverview, {
  find: undefined, onFind: () => undefined, result: null, incidents: [], unsupported: [], held: [], untaken: null, waiting: null, unread: null, aged: null, lostRecords: null, lostTaskRecords: null, omitted: {}, notReadSinceMs: null, oldSinceMs: null, failing: { ...failing, instances: [] }, losses: whole, stopped: null, engine: null, search: null, unknown: null, instanceReleases: { notice: null, busy: false, release: () => undefined, resubmit: () => undefined }, deletion: null, deletionChanges: { busy: false, notice: null, asked: null, want: () => undefined, answer: () => undefined }, loading: false, shown: true, error: null, announcement: null,
  heading: { current: null }, releases: { notice: null, busy: false, allowed: () => false, release: () => undefined, resubmit: () => undefined },
  onSelect: () => undefined, rowRef: () => ({ current: null }), ...over,
})).replaceAll("<!-- -->", "");
const says = (losses: unknown): boolean => render({ losses }).includes("No current incidents.");

test("old losses are no incident, and what an operator can still act on is not passed over", () => {
  for (const quiet of [null, "unknown", whole, { ...whole, withGap: one }, { ...whole, withGap: one, recovery: null }, { ...whole, recovery: { ...recovery, givenUp: one } }]) {
    assert.equal(says(quiet), true, JSON.stringify(quiet));
  }
  assert.equal(says(atRisk), false);
  assert.match(render({ losses: { ...whole, withGap: one } }), /No current incidents\.[\s\S]*Incomplete histories/u);
});

test("an engine that soon takes no waiting instance is told first, and stopped instances and cut Signals behind what goes wrong now", () => {
  const ingress = { ...engine.ingress, waiting: { instances: { held: 7_000, limit: 8_192 }, addresses: { held: 1, limit: 65_536 } }, cutSignals: [{ at: new Date().toISOString(), instance: null, reached: 1_000 }],
    failedSignals: [{ elementId: "Paid", reason: "dataMissing", count: 1, first: new Date().toISOString(), last: new Date().toISOString(), process: null, receiver: { kind: "start", processId: "Shipping" }, sender: null }] };
  const scarce = { ...failing, instances: [], engine: { ...engine, ingress } };
  const stopped = { count: 1, named: [{ instance, stopped: "stoppedByEngine", stopReason: null, noticedAt: "2026-12-30T10:00:00.000Z" }], nextCursor: null, everyInstance: true };
  assert.doesNotMatch(render({ failing: scarce }), /No current incidents\./u);
  for (const quiet of [stopped, "unknown", null]) assert.match(render({ stopped: quiet }), /No current incidents\./u);
  const signals = (cutSignals: readonly object[], failedSignals: readonly object[]) => ({ ...scarce, engine: { ...engine, ingress: { ...ingress, waiting: null, cutSignals, failedSignals } } });
  const past = "2026-01-01T00:00:00.000Z";
  for (const told of [signals(ingress.cutSignals, []), signals([], ingress.failedSignals)]) assert.doesNotMatch(render({ failing: told }), /No current incidents\./u);
  assert.match(render({ failing: signals([{ ...ingress.cutSignals[0], at: past }], [{ ...ingress.failedSignals[0], first: past, last: past }]) }), /No current incidents\./u);
  const refused = [{ instance: null, process: null, messageId: "Paid", refused: 1, first: past, last: past, answered: null }];
  const unanswered = render({ failing: { ...scarce, engine: { ...engine, ingress: { ...engine.ingress, unansweredMessages: refused, unansweredSince: past } } }, incidents: [incident] });
  assert.ok(0 < unanswered.indexOf("Messages refused because") && unanswered.indexOf("Messages refused because") < unanswered.indexOf("Charge"));
  assert.doesNotMatch(render({ failing: { ...scarce, engine: { ...engine, ingress: { ...engine.ingress, unansweredMessages: refused, unansweredSince: past } } } }), /No current incidents\./u);
  const none = { ...scarce, engine: { ...engine, ingress: { ...engine.ingress, unansweredMessages: [], unansweredSince: past } } };
  assert.match(render({ failing: none }), /No current incidents\./u);
  for (const incidents of [[], [incident]]) {
    // The fact alone: a Message that was refused before may have been sent again since, and once more would deliver it twice.
    assert.match(render({ failing: none, incidents }), /<p[^>]*>Since <time[^>]*>[^<]*<\/time> the engine refused no Message because an instance did not answer\. Earlier refusals are not listed\.<\/p><\/section>$/u);
  }
  for (const over of [{ unansweredSince: null }, { unansweredMessages: [{ ...refused[0], answered: past }] }]) {
    assert.doesNotMatch(render({ failing: { ...none, engine: { ...engine, ingress: { ...none.engine.ingress, ...over } } } }), /the engine refused no Message/u);
  }
  const html = render({ failing: { ...scarce, instances: failing.instances }, stopped, incidents: [incident] });
  const places = ["The engine soon takes no further waiting instance", "Charge", "Steps the engine fails to carry out", "Stopped Process instances", "Signals that did not reach everybody", "Signals that failed at their receiver"].map((text) => html.indexOf(text));
  assert.ok(places[0]! > 0);
  assert.deepEqual(places, places.toSorted((left, right) => left - right));
});

test("instances without a record keep the page from calling itself empty and stand before the incidents", () => {
  const nothing = { looking: false, searchedAt: "2026-12-28T00:00:00.000Z", versions: [], deployments: [], moreVersions: false, undecided: 0, takenUp: 4, foreign: 1 };
  for (const quiet of [null, "unknown", nothing]) assert.match(render({ search: quiet }), /No current incidents\./u);
  for (const search of [{ ...nothing, looking: true }, { ...nothing, undecided: 1 }]) {
    const html = render({ search, incidents: [incident] });
    assert.doesNotMatch(render({ search }), /No current incidents\./u);
    assert.ok(html.indexOf("Instances without a record") < html.indexOf("Charge"));
  }
  const html = render({ search: nothing, incidents: [incident] });
  assert.ok(html.indexOf("Instances without a record") > html.indexOf("Charge"));
});

test("lost records are told before the incidents with what can be done, and keep the page from calling itself empty", () => {
  const html = render({ lostRecords: 2, incidents: [incident] });
  const line = html.indexOf("The platform lost its record of 2 Process instances and cannot tell which. Their incidents, held steps, untaken steps and waiting steps may be missing here.");
  assert.ok(0 < line && line < html.indexOf("Charge"));
  assert.match(html, /backup and restore guide describes how their records can be brought back, and how this notice ends afterwards/u);
  assert.doesNotMatch(render({ lostRecords: 1 }), /No current incidents\./u);
});

test("lost records of the open tasks alone are told where operators look, and the incidents are whole without them", () => {
  const line = "The platform lost its record of 1 Process instance and cannot tell which. Its tasks may be missing on the Work page.";
  const html = render({ lostTaskRecords: 1 });
  assert.ok(html.includes(line) && html.includes("No current incidents."));
  const both = render({ lostRecords: 2, lostTaskRecords: 1 });
  assert.ok(both.indexOf("may be missing here.") < both.indexOf(line));
  assert.equal(both.split("backup and restore guide").length, 2, "what can be done is said once");
});

test("unknown instances and released ones that run again stand before the incidents, and past releases behind them", () => {
  const none = { population: "same", olderSince: null, withoutEnd: 0, unknown: 0, tooEarly: 0, instances: [], unreadable: 0, releases: [], unreadableReleases: 0, runningAgain: nobody };
  const release = { releaseId: "0d9f6b54-6f0e-4a5b-9a53-0c1d2e3f4a5b", actorId: "operator", recordedAt: "2026-12-28T10:00:00.000Z", instances: 1, temporalPutBack: false };
  for (const quiet of [null, "unknown", none, { ...none, releases: [release] }]) assert.match(render({ unknown: quiet }), /No current incidents\./u);
  for (const unknown of [{ ...none, population: "other", withoutEnd: 1, unknown: 1 }, { ...none, runningAgain: one }]) {
    assert.doesNotMatch(render({ unknown }), /No current incidents\./u);
    const html = render({ unknown, incidents: [incident] });
    assert.ok(0 < html.indexOf("Instances Temporal does not know") && html.indexOf("Instances Temporal does not know") < html.indexOf("Charge"));
  }
  const html = render({ unknown: { ...none, releases: [release] }, incidents: [incident] });
  assert.ok(html.indexOf("Instances Temporal does not know") > html.indexOf("Charge"));
});

test("instances whose reading is to come keep the page from calling itself empty, and are no alarm", () => {
  const unread = { causes: [{ cause: "notReadYet", processInstances: 2, sinceEpochMs: 1 }] };
  const html = render({ unread, incidents: [incident] });
  const line = "Updating 2 Process instances. Some entries may have changed.";
  assert.ok(0 < html.indexOf(line) && html.indexOf("Charge") < html.indexOf(line));
  assert.ok(render({ unread }).includes("Checking 2 Process instances for incidents, held steps, untaken steps and waiting steps."));
  assert.doesNotMatch(render({ unread }), /No current incidents\.|incomplete|not been read|role="alert"/u);
  const completed = { causes: [...unread.causes, { cause: "taskCompleted", processInstances: 1, sinceEpochMs: 1 }] };
  assert.ok(render({ unread: completed, incidents: [incident] }).includes(line), "a completed task is no reason for a line beside entries");
  assert.ok(render({ unread: completed }).includes("Checking 3 Process instances for"), "but no page is empty while an answer is to come");
  assert.doesNotMatch(render({ unread: completed }), /No current incidents\.|incomplete/u);
});

test("the list of incidents names the failed step without saying what kind it is", () => {
  const html = render({ incidents: [incident] });
  assert.ok(html.includes(">Step<") && html.includes("Charge"));
  assert.doesNotMatch(html, /Service Task/u);
});

test("an incident says that it may be over only where something was done in its instance since", () => {
  const line = "This incident may no longer be open.";
  assert.ok(render({ incidents: [{ ...incident, mayBeOver: true }] }).includes(line));
  assert.doesNotMatch(render({ incidents: [incident] }), /may no longer/u);
});

test("the list tells why a Script stopped, and of one that cannot be repeated what is left", () => {
  const script = { ...incident, incident: { ...incident.incident, script: true, scriptFailure: "scriptMemory" } };
  const why = "The script needed more memory than a script may use.";
  assert.doesNotMatch(render({ incidents: [incident] }), /Reason/u);
  const listed = render({ incidents: [incident, script] });
  assert.ok(listed.includes("The handler of the step failed") && listed.includes(why));
  const unknown = render({ incidents: [{ ...incident, incident: { ...incident.incident, script: true } }] });
  assert.ok(unknown.includes("The script failed, and the reason is not known"));
  assert.doesNotMatch(unknown, /handler/u);
  const entry = { processInstanceId: "order-1", elementId: "Sum", reason: "occurrenceRole" };
  const notice = (rest: object) => render({ unsupported: [{ hostingInstance: instance, entry: { ...entry, ...rest } }] });
  assert.match(notice({}), /It belongs to a Multi-Instance Activity as a whole/u);
  const told = notice({ scriptFailure: "scriptMemory" });
  assert.ok(told.includes(why));
  assert.match(told, /changing a variable now does not help\. To go on, cancel the Process instance under Operations, Process instances, correct the model and deploy it, then every process of another file that calls it, and start again\./u);
  assert.doesNotMatch(told, /Multi-Instance|Retry/u);
});

test("a step in a called instance is told with that instance, and with the process and its version where another file brought it", () => {
  const effectId = { processInstanceId: "called-1", elementId: "Charge", activation: 1 };
  const calledProcess = { processId: "Payment", version: 4, sourceSha256: "a".repeat(64) };
  const [plain, full] = ["in called instance <code>called-1</code>", "in called instance <code>called-1</code> of process <code>Payment</code>, version 4"];
  const listed = (more: object) => render({ incidents: [{ ...incident, incident: { ...incident.incident, id: { generation: 1, effectId }, ...more } }] });
  const notice = (more: object) => render({ unsupported: [{ hostingInstance: instance, entry: { processInstanceId: "called-1", elementId: "Wait", reason: "timer", ...more } }] });
  for (const shown of [listed, notice]) {
    assert.ok(shown({ calledProcess }).includes(full));
    const own = shown({});
    assert.ok(own.includes(plain) && !own.includes("of process"));
  }
  assert.doesNotMatch(render({ incidents: [incident] }), /in called instance/u);
});

test("a step stands by its name and its ID, and a key is named below its instance where it is why the search found it", () => {
  const texts = { stepName: "Charge the <card>", businessKeys: { thisProcess: { processId: "Order", businessKey: "4711" } } };
  const between = { stepName: "Book", businessKeys: { between: [{ processId: "Payment", businessKey: "PAY-22" }] } };
  const html = render({
    incidents: [{ ...incident, ...texts }],
    held: [{ hostingInstance: instance, heldStep: { id: { life: "life-1", number: 1, occurrence: { processInstanceId: "called-1", elementId: "Ship", activation: 1 } }, heldAt: "2026-12-28T00:00:00.000Z", reason: "answerTooLarge", received: "answer" }, ...between }],
    unsupported: [{ hostingInstance: instance, entry: { processInstanceId: "called-1", elementId: "Sum", reason: "timer" }, ...between, stepName: "Add up" }],
  });
  assert.match(html, />Charge the &lt;card&gt;<\/span><code>Charge<\/code>/u);
  assert.match(html, /<code>order-1<\/code><span[^>]*>This process · Order · 4711<\/span>/u);
  assert.match(html, />Book<\/span><code>Ship<\/code> in called instance/u);
  assert.match(html, />Add up<\/span><code>Sum<\/code> in called instance/u);
  assert.equal(html.split("Process in between · Payment · PAY-22").length, 3);
  assert.doesNotMatch(render({ incidents: [incident] }), /This process|<span[^>]*><\/span><code>Charge/u);
});

test("a list that could not be read again says since when, and shows what it had", () => {
  const html = render({ incidents: [incident], notReadSinceMs: Date.UTC(2026, 11, 28, 12) });
  assert.match(html, /role="status">This list could not be read again since <time dateTime="2026-12-28T12:00:00\.000Z">[^<]*<\/time>\. It is shown as it was then\.</iu);
  assert.ok(html.indexOf("could not be read again") < html.indexOf("Charge"));
});

test("the losses with a deadline stand before the incidents, and those without one behind what goes wrong now", () => {
  const order = (losses: unknown): readonly number[] => {
    const html = render({ losses, incidents: [incident], failing });
    return ["Incomplete histories", "Charge", "Steps the engine fails to carry out"].map((text) => html.indexOf(text));
  };
  const [urgent, incidents, failed] = order(atRisk);
  assert.ok(0 < urgent! && urgent! < incidents! && incidents! < failed!);
  const [old, first, second] = order({ ...whole, withGap: one });
  assert.ok(0 < first! && first! < second! && second! < old!);
});

test("another engine than the known one is told before everything it makes doubtful, and the known one last", () => {
  const known = { recordedAt: "2026-12-28T00:00:00.000Z", sameSince: null, seenAt: "2026-12-28T00:00:00.000Z", olderSince: null };
  const order = (look: string, sameSince: string | null): readonly number[] => {
    const html = render({ engine: { look, hasRegisteredVersion: true, known: { ...known, sameSince } }, losses: atRisk, incidents: [incident], failing });
    return ["The engine of this environment", "Incomplete histories", "Steps the engine fails to carry out"].map((text) => html.indexOf(text));
  };
  const [foreign, losses] = order("other", null);
  assert.ok(0 < foreign! && foreign! < losses!);
  const [same, , failed] = order("same", known.seenAt);
  assert.ok(0 < failed! && failed! < same!);
  assert.equal(render({ engine: { look: "absent", hasRegisteredVersion: false, known: null } }).includes("No current incidents."), false);
  assert.equal(render({ engine: { look: "unanswered", hasRegisteredVersion: false, known: null } }).includes("No current incidents."), true);
});

test("reading the page again adds only the note that takes no room", () => {
  const note = /<p class="[^"]*_note_[^"]*" role="status">Loading current incidents…<\/p>/u;
  for (const incidents of [[incident], []]) {
    const again = render({ incidents, failing, loading: true, shown: true });
    assert.match(again, note);
    assert.equal(again.replace(note, ""), render({ incidents, failing, loading: false, shown: true }));
  }
  assert.doesNotMatch(render({ loading: true, shown: false }), note);
  const old = render({ incidents: [incident], loading: true, oldSinceMs: Date.UTC(2026, 11, 28, 12) });
  assert.match(old, /_note_[^"]*" role="status">This list is from <time dateTime="2026-12-28T12:00:00\.000Z">[^<]*<\/time>\. It is being read again…<\/p>/iu);
  assert.doesNotMatch(old, note, "one note at a time");
});

test("a list says how old it is and how much of it is shown, and an old empty one is not called empty now", () => {
  const aged = { processInstances: 3, ofProcessInstances: 512, oldestEpochMs: 1_798_372_800_000, nothingReadSinceEpochMs: null };
  const listed = render({ incidents: [incident], aged, omitted: { incidents: 41, heldSteps: undefined } });
  assert.match(listed, /3 of 512 open Process instances were read some time ago, the oldest at <time/u);
  assert.match(listed, /1 of 42 incidents are shown\./u);
  assert.doesNotMatch(listed, /held steps are shown|role="(?:status|alert)"|checked by itself/u);
  assert.match(render({ incidents: [incident], askedSinceEpochMs: 1_798_372_800_000 }), /<table.*<p>Every Process instance behind this list was checked by itself at <time [^>]*>[^<]*<\/time> or later\./su);
  const silent = render({ aged: { ...aged, nothingReadSinceEpochMs: 1_798_372_820_000 } });
  assert.match(silent, /role="status">Nothing has been read from the engine since <time/u);
  assert.match(silent, /There were no incidents then\./u);
  assert.doesNotMatch(silent, /No current incidents/u);
});

test("a list that has become old on the page says so in one line, and an empty one is not called empty now", () => {
  const old = render({ oldSinceEpochMs: Date.UTC(2026, 11, 31, 9) });
  assert.match(old, /The oldest reading behind this list is from <time dateTime="2026-12-31T09:00:00\.000Z">[^<]*<\/time>\. What the list shows may have changed since\./u);
  assert.match(old, /There were no incidents then\./u);
  assert.doesNotMatch(old, /No current incidents|Nothing has been read from the engine/u, "the page knows of no silence");
  for (const told of [{ notReadSinceMs: 1 }, { oldSinceMs: 1 }]) {
    assert.doesNotMatch(render({ oldSinceEpochMs: 1, ...told }), /The oldest reading behind/u, "another line says how old it is");
  }
  const aged = { processInstances: 3, ofProcessInstances: 512, oldestEpochMs: 1, nothingReadSinceEpochMs: null };
  assert.doesNotMatch(render({ oldSinceEpochMs: 1, aged }), /The oldest reading behind/u, "the server's own line tells more");
});

test("a search tells its result above everything else and never calls the page empty", () => {
  const found = render({ find: "charge", result: { sentence: "Found: 2 incidents.", reasons: [] }, incidents: [incident], omitted: { incidents: 1 } });
  assert.match(found, /Find an incident or held step<input[^>]*value="charge".*role="status">Found: 2 incidents\..*1 of 2 matching incidents are shown\..*Add a word to see fewer\..*aria-label="Matching incidents"/su);
  const none = render({ find: "ship", result: { sentence: "No matches found so far.", reasons: ["Some Process instances could not be searched yet."] } });
  assert.match(none, /No matches found so far\..*Why a match might be missing.*could not be searched yet/su);
  assert.doesNotMatch(none, /No current incidents/u);
  assert.match(render({ find: "ship", loading: true, shown: false }), /role="status">Searching…</u);
});

test("steps that wait are told on the page, which then does not call itself empty, also where they cannot be told", () => {
  const entry = {
    cause: "calls", hostingInstance: instance, occurrence: { processInstanceId: "order-1", elementId: "Remind", activation: 1 }, dueAt: "2026-12-31T09:12:00.000Z", moreSteps: 0,
    awaitedSteps: [{ occurrence: { processInstanceId: "order-1", elementId: "Book", activation: 1 } }], moreAwaitedCalls: 0,
  };
  const waiting = { instances: [entry], moreInstances: 0, notKnown: [], moreNotKnown: 0 };
  const html = render({ waiting, incidents: [incident] });
  assert.ok(0 < html.indexOf("Charge") && html.indexOf("Charge") < html.indexOf("Steps that are due and wait"));
  for (const told of [waiting, { ...waiting, instances: [], notKnown: [instance] }]) assert.doesNotMatch(render({ waiting: told }), /No current incidents\./u);
});
