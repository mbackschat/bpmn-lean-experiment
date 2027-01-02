/** What an operator reads on the Incidents page of instances that stopped, of the room for waiting ones, of Signals that left some out, and of Messages refused for an instance that did not answer. */
import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";
import { test } from "node:test";

import { ProcessStop, ProcessStopReason, SignalFailureReason } from "@bpmn-lean/platform-contracts";
import type { PublicFailingInstances, PublicStoppedInstances } from "@bpmn-lean/platform-contracts";
import { createElement } from "react";
import type { ComponentType } from "react";
import { renderToStaticMarkup } from "react-dom/server";
import { build } from "vite";

type Section<View> = ComponentType<Readonly<{ view: View | "unknown" | null; isAged?: boolean; openInstance?: (id: string) => void; older?: "idle" | "reading" | "failed"; loadOlder?: () => void }>>;
type Ingress = PublicFailingInstances["engine"]["ingress"];
type Named = PublicStoppedInstances["named"][number];

const dependencies = ["react/jsx-runtime", "react", "@bpmn-lean/platform-contracts", "@bpmn-lean/platform-ui-kit"] as const;
const { StoppedInstancesSection } = await loadModule<{ StoppedInstancesSection: Section<PublicStoppedInstances> }>("stopped-instances.tsx");
const { WaitingRoomSection, CutSignalsSection } = await loadModule<Record<"WaitingRoomSection" | "CutSignalsSection", Section<PublicFailingInstances>>>("engine-limits.tsx");
const { FailedSignalsSection } = await loadModule<{ FailedSignalsSection: Section<PublicFailingInstances> }>("failed-signals.tsx");
const { UnansweredMessagesSection } = await loadModule<{ UnansweredMessagesSection: Section<PublicFailingInstances> }>("unanswered-messages.tsx");
const { SignalFailureNotes } = await loadModule<{ SignalFailureNotes: ComponentType<Readonly<{ view: PublicFailingInstances | "unknown" | null; processInstanceId: string }>> }>("signal-failure-note.tsx");

const instance = { processInstanceId: "order-1", definition: { processId: "Order", version: 3 } } as unknown as Named["instance"];
const stopped = (count: number, named: readonly Named[] = [], everyInstance = true): PublicStoppedInstances => ({ count, named, nextCursor: named.length < count ? "v1.W10" : null, everyInstance });
const noticedAt = "2026-12-30T10:00:00.000Z";
const saying = (over: Partial<Ingress>): PublicFailingInstances =>
  ({ instances: [], unnamed: 0, more: false, engine: { parts: [], more: false, ingress: { known: true, stands: [], waiting: null, cutSignals: [], failedSignals: [], unansweredMessages: [], unansweredSince: null, ...over } } });
const room = (instances: number, addresses = 0): PublicFailingInstances =>
  saying({ waiting: { instances: { held: instances, limit: 8_192 }, addresses: { held: addresses, limit: 65_536 } } });
function render<View>(section: Section<View>, view: View | "unknown" | null, openInstance?: (id: string) => void): string {
  return renderToStaticMarkup(createElement(section, { view, ...(openInstance === undefined ? {} : { openInstance }) })).replaceAll("<!-- -->", "").replaceAll(/\s+/gu, " ");
}

test("a stopped instance is named with what happened, why, and what an operator can do, and nothing offers to resume it", () => {
  const html = render(StoppedInstancesSection, stopped(1, [{ instance, stopped: ProcessStop.StoppedByEngine, stopReason: ProcessStopReason.WaitingInstancesFull, noticedAt }]), () => undefined);
  for (const text of ["1 Process instance goes on no more, although its Process did not end.", "What they did stays done", "Nobody who had one of their tasks is told", "Nothing resumes a stopped instance.", "start the work again", "If this page also warns above",
    "while as many instances waited as the engine takes", "Open Process instance order-1", "Noticed", `<time dateTime="${noticedAt}">${new Date(noticedAt).toLocaleString()}</time>`]) assert.ok(html.includes(text), text);
  assert.doesNotMatch(html, /not shown|Load more|local mode|Temporal/u);
});

test("each reason and each stop without one has its own words", () => {
  const read = (how: ProcessStop, stopReason: ProcessStopReason | null) => render(StoppedInstancesSection, stopped(1, [{ instance, stopped: how, stopReason, noticedAt }]));
  const texts = [...Object.values(ProcessStopReason).map((reason) => read(ProcessStop.StoppedByEngine, reason)), ...Object.values(ProcessStop).map((how) => read(how, null))];
  assert.equal(new Set(texts).size, texts.length);
  for (const text of texts) assert.doesNotMatch(text, /undefined|host\./u);
});

test("those that are not shown yet can be loaded, and a failure to load them says so beside the ones that stay", () => {
  const view = stopped(1_200, [{ instance, stopped: ProcessStop.StoppedUnknown, stopReason: null, noticedAt }]);
  const read = (older: "idle" | "reading" | "failed") => renderToStaticMarkup(createElement(StoppedInstancesSection, { view, older, loadOlder: () => undefined })).replaceAll("<!-- -->", "").replaceAll(/\s+/gu, " ");
  assert.match(read("idle"), /1,200 Process instances go on no more.*order-1.*The 1 that was noticed last is shown\..*Load more/u);
  assert.match(read("reading"), /order-1.*Loading…/u);
  assert.match(read("failed"), /order-1.*role="alert">[^<]*could not read.*Load more/u);
});

test("a Message refused for an instance that did not answer is told with that instance, since when, and whether the engine is past it", () => {
  const [since, first, last, answered] = ["2026-12-31T08:00:00.000Z", "2026-12-31T09:00:00.000Z", "2026-12-31T10:00:00.000Z", "2026-12-31T11:00:00.000Z"];
  const line = { instance, process: { processId: "Order", version: 3 }, messageId: "Message_Paid", refused: 4, first, last, answered: null };
  const told = (...unansweredMessages: readonly Ingress["unansweredMessages"][number][]) => saying({ unansweredSince: since, unansweredMessages });
  const time = (at: string) => `<time dateTime="${at}">${new Date(at).toLocaleString()}</time>`;
  const open = render(UnansweredMessagesSection, told(line), () => undefined);
  for (const text of ["Messages refused because an instance did not answer", "nobody can tell who waits, so the Message is refused and nothing changes.", `The engine counts since ${time(since)}; it forgets the lines when it starts a new count.`,
    "Open Process instance order-1", `did not answer. Message <code>Message_Paid</code> of <code>Order</code> version 3 was refused 4 times, last at ${time(last)}. Further ones are refused too until it answers or is ended.`,
    "Each refusal names only the first such instance, and others may stand behind it."]) assert.ok(open.includes(text), `${text} in ${open}`);
  assert.doesNotMatch(open, /no longer holds|broken|More than one/u);
  const past = render(UnansweredMessagesSection, told({ ...line, messageId: null, refused: 1, answered }, { ...line, instance: null, process: null, answered }));
  for (const text of [`A Message of <code>Order</code> version 3 was refused once, last at ${time(last)}. Since ${time(answered)} it no longer holds this Message up: whoever sent the Messages can send them again as new ones.`,
    "An instance that the platform cannot name did not answer. Message <code>Message_Paid</code> was refused 4 times"]) assert.ok(past.includes(text), `${text} in ${past}`);
  assert.doesNotMatch(past, /<ol>|refused too|broken|More than one/u);
  assert.doesNotMatch(open, /only the newest/u);
  assert.match(render(UnansweredMessagesSection, told(...Array.from({ length: 16 }, () => line))), /The engine keeps only the newest 16 lines, so there may be more instances\./u);
  const old = { ...line, first: "2026-01-01T00:00:00.000Z", last: "2026-01-01T00:00:00.000Z" };
  assert.match(render(UnansweredMessagesSection, told(old)), /refused too until it answers or is ended/u, "it still holds them up");
  for (const quiet of [null, "unknown" as const, saying({}), saying({ unansweredSince: since }), told({ ...old, answered: old.last })]) assert.equal(render(UnansweredMessagesSection, quiet), "");
});

test("whoever reads of a silent instance is led to its cause first, and to terminating one last", () => {
  const at = "2026-12-31T10:00:00.000Z";
  const line = { instance, process: { processId: "Order", version: 3 }, messageId: "Message_Paid", refused: 1, first: at, last: at, answered: null };
  const html = render(UnansweredMessagesSection, saying({ unansweredSince: at, unansweredMessages: [line] }));
  const advice = html.slice(html.indexOf("<ol>"));
  const steps = [...advice.matchAll(/<li>(.*?)<\/li>/gu)].map(([, step]) => step!.trim());
  assert.equal(steps.length, 4);
  assert.match(steps[0]!, /^Wait\. .*an hour or longer.*Once its page shows its status, it answers again\. If the release was just changed, do step 2 first\.$/u);
  assert.match(steps[1]!, /“Steps the engine fails to carry out”.*then for “this release cannot continue it” in the engine Worker’s log since its last start\.$/u);
  assert.match(steps[2]!, /^If the release was changed since the instance began, terminate none\. Go back to the release before if the log says of it “this release cannot continue it”, or after more than an hour\.$/u);
  assert.match(steps[3]!, /^Only if it never was, and the log has that line for it, .*can terminate it.*Its work is then lost\.$/u);
  assert.match(advice, /One that Temporal shows as closed needs nothing\. With any other line, or none, terminate nothing\. The README of the server tells more under “An instance that does not answer”\./u);
  assert.ok(steps.join(" ").split(" ").length <= 120, "a person in trouble reads it");
  assert.doesNotMatch(html, /end (it|none|no|one)\b|ended in Temporal/u, "Temporal calls it Terminate, and such an instance takes no Cancel");
});

test("a Message can be sent again only where no other instance holds it up, and two at one Message are told as more than one", () => {
  const at = "2026-12-31T10:00:00.000Z";
  const line = { instance, process: { processId: "Order", version: 3 }, messageId: "Message_Paid", refused: 1, first: at, last: at, answered: at };
  const read = (...unansweredMessages: readonly Ingress["unansweredMessages"][number][]) => render(UnansweredMessagesSection, saying({ unansweredSince: at, unansweredMessages }));
  const held = read(line, { ...line, answered: null });
  assert.match(held, /it no longer holds this Message up, but another instance in this list still does not answer\./u);
  assert.match(held, /More than one instance did not answer for the same Message, as happens after a change of the release\./u);
  assert.doesNotMatch(held, /send them again/u);
  for (const other of [{ messageId: "Message_Other" }, { process: { processId: "Order", version: 4 } }]) {
    const apart = read(line, { ...line, ...other, answered: null });
    assert.match(apart, /send them again as new ones/u);
    assert.doesNotMatch(apart, /More than one|another instance in this list/u);
  }
  for (const unknown of [{ messageId: null }, { process: null }]) {
    const unclear = read(line, { ...line, ...unknown, answered: null });
    assert.doesNotMatch(unclear, /send them again|More than one/u, "nobody knows whether it is the same Message");
  }
});

test("those that cannot be named are told of beside the others", () => {
  const html = render(StoppedInstancesSection, { ...stopped(3, [{ instance, stopped: ProcessStop.StoppedUnknown, stopReason: null, noticedAt }]), unnamed: 2 });
  assert.match(html, /2 stopped instances are missing here, because the platform cannot read their records\..*log of the platform server names.*order-1/u);
});

test("a question without an answer is told as such, and none as nothing where the platform would know of one", () => {
  assert.match(render(StoppedInstancesSection, "unknown"), /could not read it/u);
  for (const quiet of [null, stopped(0)]) assert.equal(render(StoppedInstancesSection, quiet), "");
});

test("local mode says that it learns of a stop only when somebody looks, also while it knows of none", () => {
  const none = render(StoppedInstancesSection, stopped(0, [], false));
  assert.match(none, /The platform knows of no stopped instance\..*In local mode.*opens its page or the metrics of its Process/u);
  assert.doesNotMatch(none, /Nothing resumes|goes on no more/u);
  assert.match(render(StoppedInstancesSection, stopped(1, [{ instance, stopped: ProcessStop.StoppedUnknown, stopReason: null, noticedAt }], false)), /goes on no more.*In local mode/u);
});

test("a list that could not be read again says so and stays", () => {
  const view = stopped(1, [{ instance, stopped: ProcessStop.StoppedUnknown, stopReason: null, noticedAt }]);
  const shown = (isAged: boolean) => renderToStaticMarkup(createElement(StoppedInstancesSection, { view, isAged }));
  assert.match(shown(true), /could not read this list again.*order-1/su);
  assert.doesNotMatch(shown(false), /could not read this list again/u);
});

test("the room for waiting instances warns from four fifths of either limit on, and says when it is reached", () => {
  for (const quiet of [null, "unknown" as const, saying({}), room(6_553, 52_428)]) assert.equal(render(WaitingRoomSection, quiet), "");
  for (const near of [room(6_554), room(0, 52_429)]) assert.match(render(WaitingRoomSection, near), /soon takes no further waiting instance.*Once one of these limits is reached, the engine stops each/u);
  assert.match(render(WaitingRoomSection, room(6_554, 7)), /6,554 of at most 8,192 Process instances.*together at 7 of at most 65,536 waiting points/u);
  for (const text of ["An open task counts too if a Message or a Signal can interrupt it or go with it", "Two instances that wait for the same Signal count as two", "Cancel Process on its page under Operations, Process instances", "The two numbers here then fall"]) assert.ok(render(WaitingRoomSection, room(6_554)).includes(text), text);
  for (const full of [room(8_192), room(1, 65_536)]) assert.match(render(WaitingRoomSection, full), /stops every further instance that comes to wait.*One of these limits is reached\. The engine stops each/u);
});

test("the warning calms nobody about an instance that waits already: its next wait can stop it, and only its end makes room surely", () => {
  for (const view of [room(6_554), room(8_192)]) {
    const html = render(WaitingRoomSection, view);
    assert.doesNotMatch(html, /Those that wait already go on/u);
    for (const text of ["An instance that waits already is safe only until it goes on", "its next wait", "more waiting points", "those that have run long are at risk first", "Only an instance that ends surely makes room", "can be stopped there"]) assert.ok(html.includes(text), text);
  }
});

test("a Signal that left somebody out tells how many it reached, who waits still or did not begin, and what sending it again does", (context) => {
  context.mock.timers.enable({ apis: ["Date"], now: Date.parse("2026-12-30T00:00:00.000Z") });
  const cut = { at: "2026-12-01T00:00:00.000Z", instance, reached: 1_000 };
  const html = render(CutSignalsSection, saying({ cutSignals: [cut, { ...cut, instance: null }] }));
  for (const text of ["reaches about 1,000 waiting instances at most", "together with the Signals that those send in turn", "How many is not known", "A waiting instance that was left out still waits", "a Process that the Signal starts may not have begun", "start it yourself",
    "The operations group can send the Signal again under Messages and Signals", "reaches everybody who waits by then, about 1,000 at most again", "begins once more as well", "It comes first to those who failed before, and where they are many it can end at them again, so first correct or end those.", "carries no values of the instance", "1,000, and left others out", "Only the newest are kept, eight at most", "<code>Order</code> version 3", "An instance that the platform cannot name"]) assert.ok(html.includes(text), text);
  for (const quiet of [null, "unknown" as const, saying({}), saying({ cutSignals: [{ ...cut, at: "2026-11-30T00:00:00.000Z" }] })]) assert.equal(render(CutSignalsSection, quiet), "");
});

const failed = (over: Partial<Ingress["failedSignals"][number]> = {}): Ingress["failedSignals"][number] => ({ elementId: "Paid", process: { processId: "Order", version: 3 }, reason: SignalFailureReason.DataMissing, count: 1,
  first: "2026-12-20T00:00:00.000Z", last: "2026-12-29T00:00:00.000Z", receiver: { kind: "waits", instance }, sender: { ...instance, processInstanceId: "invoice-7" }, ...over });
const beginning = { kind: "start", processId: "Shipping" } as const;
const shipping = (version: number) => ({ processId: "Shipping", version });

test("a Signal whose receiver failed tells what it was for, why, how often, and what can be done about each kind", (context) => {
  context.mock.timers.enable({ apis: ["Date"], now: Date.parse("2026-12-30T00:00:00.000Z") });
  const told = (...lines: Ingress["failedSignals"]) => render(FailedSignalsSection, saying({ failedSignals: lines }), () => undefined);
  const both = told(failed({ count: 1_200 }), failed({ receiver: beginning, process: shipping(2), elementId: "Begin" }));
  for (const text of ["was told nothing and went on", "names the last of them", "Only the newest causes are kept, eight at most", "1,200 times since", "was left waiting at <code>Paid</code>",
    "<code>Shipping</code> version 2 was not started at <code>Begin</code>", "every instance of the same version that waits at the same step may be one of the others", "reaches everybody who waits by then, about 1,000 at most again", "reads data that is not there", "Open Process instance order-1", "Open Process instance invoice-7",
    "Nothing sends the Signal again by itself", "The operations group can send the Signal again under Messages and Signals", "carries no values of the instance"]) assert.ok(both.includes(text), text);
  const [waits, begins] = [/These pages cannot change its data.*complete that task first.*Cancel Process on its page/u, /deploy a corrected version, so that the next Signal starts it.*start it yourself/u];
  assert.match(told(failed()), waits);
  assert.doesNotMatch(told(failed()), begins);
  assert.doesNotMatch(told(failed()), /times since/u);
  assert.match(told(failed({ receiver: beginning })), begins);
  assert.doesNotMatch(told(failed({ receiver: beginning })), waits);
  const unnamed = told(failed({ receiver: { kind: "waits", instance: null } }), failed({ receiver: { kind: "waits", instance: null }, process: null }), failed({ receiver: { kind: "start", processId: null }, process: null, sender: null }));
  for (const text of ["An instance that the platform cannot name, of <code>Order</code> version 3, was left waiting", "An instance that the platform cannot name was left waiting", "A Process that the platform cannot name was not started"]) assert.ok(unnamed.includes(text), text);
});

test("two versions that failed at one Event are two lines that can be told apart, also where the engine lost one", () => {
  const html = render(FailedSignalsSection, saying({ failedSignals: [2, 3, null].map((version) =>
    failed({ last: new Date().toISOString(), receiver: beginning, elementId: "Begin", process: version === null ? null : shipping(version) })) }));
  for (const text of ["<code>Shipping</code> version 2 was not started", "<code>Shipping</code> version 3 was not started", "<code>Shipping</code>, of a version that nobody can tell, was not started"]) assert.ok(html.includes(text), text);
});

test("a corrected version is advised only where a step of the Process failed, not where its name, its version or an operator was the cause", () => {
  const advised = (...reasons: readonly SignalFailureReason[]) => render(FailedSignalsSection, saying({ failedSignals: reasons.map((reason) => failed({ last: new Date().toISOString(), receiver: beginning, reason })) }))
    .includes("deploy a corrected version, so that the next Signal starts it");
  const outside = [SignalFailureReason.InstanceFull, SignalFailureReason.NoIdentity, SignalFailureReason.VersionLost, SignalFailureReason.EndedFromOutside, SignalFailureReason.NoAnswer];
  for (const reason of Object.values(SignalFailureReason)) assert.equal(advised(reason), !outside.includes(reason as typeof outside[number]), reason);
  assert.equal(advised(...outside), false);
  assert.equal(advised(SignalFailureReason.NoIdentity, SignalFailureReason.DataMissing), true);
});

test("an instance that had done as much as it may is no reason to correct its Process, whether it waits for a service or not", () => {
  const told = (...reasons: readonly SignalFailureReason[]) => render(FailedSignalsSection, saying({ failedSignals: reasons.map((reason) => failed({ last: new Date().toISOString(), reason })) }));
  const full = told(SignalFailureReason.InstanceFull);
  for (const text of ["once a service that it waits for has answered, or a moment later if it waits for none", "nothing wrong in its Process. If it waits for a service, see that the service answers", "it takes later Signals again by itself", "Cancel Process on its page"]) assert.ok(full.includes(text), text);
  assert.ok(full.includes("The instance had done as much as the engine lets it do at one stretch.") && full.includes("One that had done as much as it may"));
  assert.doesNotMatch(full, /corrected|cannot change its data|The version named here/u);
  assert.match(told(SignalFailureReason.InstanceFull, SignalFailureReason.DataMissing), /only a corrected version of the Process helps.*see that the service answers/u);
  assert.doesNotMatch(told(SignalFailureReason.DataMissing), /see that the service answers/u);
});

test("where a new version is advised, the page says what to deploy for a step in another file's process", () => {
  const told = (over: Parameters<typeof failed>[0]) => render(FailedSignalsSection, saying({ failedSignals: [failed({ last: new Date().toISOString(), ...over })] }))
    .includes("deploy that file first, and then the files of the processes that call it");
  const begins = { kind: "start", processId: "Order" } as const;
  assert.deepEqual([told({}), told({ receiver: begins }), told({ receiver: begins, reason: SignalFailureReason.VersionLost })], [true, true, false]);
  // The engine counts by the started Process's version and the step's ID, not by the called file.
  const html = render(FailedSignalsSection, saying({ failedSignals: [failed({ last: new Date().toISOString(), count: 2 })] }));
  assert.ok(html.includes("If several of these files have a step with this ID, the line counts them together if they failed for the same reason, so look at each of them."));
});

test("a Signal after which its receiver would wait for a Message without the value it is found by says what is wrong with that value", () => {
  for (const [reason, fault] of [[SignalFailureReason.KeyMissing, "is missing"], [SignalFailureReason.KeyEmpty, "is empty"], [SignalFailureReason.KeyNotText, "is not a text, but for example a number"]] as const) {
    assert.ok(render(FailedSignalsSection, saying({ failedSignals: [failed({ last: new Date().toISOString(), reason })] }))
      .includes(`After it, the instance would wait for a Message that finds it by a value, such as an order number, and that value ${fault}. Tell whoever maintains the process model that the model has to set this value`), reason);
  }
});

test("a lost version that a Signal could not ask is told as a Process that may not have started, never as one that did not", () => {
  const html = render(FailedSignalsSection, saying({ failedSignals: [failed({ last: new Date().toISOString(), elementId: null, process: null, reason: SignalFailureReason.VersionLost, receiver: { kind: "mayStart" } })] }));
  for (const text of ["A Process whose version the engine lost may not have been started", "which Signals start that Process", "Everybody else was reached", "Deploy it again, so that later Signals start it"]) assert.ok(html.includes(text), text);
  assert.doesNotMatch(html, /was left waiting|was not started|These pages cannot change its data/u);
});

test("an instance that did not answer is told as one that may have missed the Signal, with how long the engine asks and what helps", () => {
  const line = (over: Parameters<typeof failed>[0] = {}) => failed({ last: new Date().toISOString(), elementId: null, process: null, reason: SignalFailureReason.NoAnswer, receiver: { kind: "mayWait", instance }, ...over });
  const html = render(FailedSignalsSection, saying({ failedSignals: [line({ count: 3 })] }), () => undefined);
  for (const text of ["Open Process instance order-1", "did not answer and may have missed it", "nobody knows whether it waited for it", "for at least ten minutes, longer if there are many", "it waits for only two attempts, as long as no more instances are silent than it gave up before", "only waited to be rebuilt in another engine Worker",
    "An instance with nothing wrong can be among them", "broken instances beside it took the time", "counts how often an instance was left out", "names the last one alone", "these pages cannot tell the others", "The log of the engine Worker names them, ten at most each time some are left out", "it needs the Signal once more", "3 times since", "The instance did not answer the engine in time",
    "Nothing sends the Signal again", "a Process that it starts, or a step that reacts to it each time, begins once more as well"]) assert.ok(html.includes(text), text);
  assert.doesNotMatch(html, /was left waiting|was not started|These pages cannot change its data|The version named here/u);
  assert.ok(render(FailedSignalsSection, saying({ failedSignals: [line({ receiver: { kind: "mayWait", instance: null } })] })).includes("An instance that the platform cannot name did not answer"));
  const note = renderToStaticMarkup(createElement(SignalFailureNotes, { view: saying({ failedSignals: [line()] }), processInstanceId: "order-1" })).replaceAll("<!-- -->", "").replaceAll(/\s+/gu, " ");
  for (const text of ["a Signal from <code>invoice-7</code> may have been for this instance and changed nothing. The instance did not answer", "The Incidents page tells what can be done"]) assert.ok(note.includes(text), note);
});

test("the page of an instance tells of a failed Signal that names it, and of none that names another one or a start", (context) => {
  context.mock.timers.enable({ apis: ["Date"], now: Date.parse("2026-12-30T00:00:00.000Z") });
  const notes = (...lines: Ingress["failedSignals"]) => renderToStaticMarkup(createElement(SignalFailureNotes, { view: saying({ failedSignals: lines }), processInstanceId: instance.processInstanceId })).replaceAll("<!-- -->", "").replaceAll(/\s+/gu, " ");
  const html = notes(failed(), failed({ elementId: "Checked", sender: null }));
  for (const text of ["a Signal from <code>invoice-7</code> came", "a Signal came", "<code>Paid</code> and changed nothing", "<code>Checked</code>", "reads data that is not there", "The Incidents page tells what can be done"]) assert.ok(html.includes(text), text);
  assert.equal(notes(failed({ receiver: beginning }), failed({ elementId: null, process: null, receiver: { kind: "mayStart" } }), failed({ receiver: { kind: "waits", instance: null } }), failed({ last: "2026-11-30T00:00:00.000Z" }),
    failed({ receiver: { kind: "waits", instance: { ...instance, processInstanceId: "order-2" } } })), "");
  for (const quiet of [null, "unknown" as const]) assert.equal(renderToStaticMarkup(createElement(SignalFailureNotes, { view: quiet, processInstanceId: "order-1" })), "");
});

test("each reason of a failed Signal has words of its own, and what is older than thirty days or not known shows nothing", (context) => {
  context.mock.timers.enable({ apis: ["Date"], now: Date.parse("2026-12-30T00:00:00.000Z") });
  const reasons = Object.values(SignalFailureReason);
  assert.equal(new Set(reasons.map((reason) => render(FailedSignalsSection, saying({ failedSignals: [failed({ reason })] })))).size, reasons.length);
  for (const quiet of [null, "unknown" as const, saying({}), saying({ failedSignals: [failed({ first: "2026-10-01T00:00:00.000Z", last: "2026-11-30T00:00:00.000Z" })] })]) assert.equal(render(FailedSignalsSection, quiet), "");
});

async function loadModule<Module>(name: string): Promise<Module> {
  const built = await build({
    configFile: false,
    logLevel: "silent",
    build: {
      minify: false,
      ssr: fileURLToPath(new URL(`../src/${name}`, import.meta.url)),
      target: "esnext",
      write: false,
      rollupOptions: { external: (id) => dependencies.includes(id as typeof dependencies[number]) },
    },
  });
  if (Array.isArray(built) || !("output" in built)) throw new Error("Unexpected section build result.");
  const chunk = built.output.find((entry) => entry.type === "chunk");
  if (chunk === undefined) throw new Error("The section's test bundle is missing.");
  let runnable = chunk.code;
  for (const dependency of dependencies) {
    for (const quote of ["'", '"']) {
      runnable = runnable.replaceAll(`${quote}${dependency}${quote}`, JSON.stringify(import.meta.resolve(dependency)));
    }
  }
  return await import(`data:text/javascript;base64,${Buffer.from(runnable).toString("base64")}`) as Module;
}
