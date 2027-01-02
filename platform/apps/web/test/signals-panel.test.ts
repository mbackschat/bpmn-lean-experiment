/** The Signals beside the Messages under Operations: what is asked before one is sent, that it goes once, and the list of those sent last. */
import assert from "node:assert/strict";
import { test } from "node:test";
import type { TestContext } from "node:test";

import type { ListedSignal, PublicSentSignals, SendSignalRequest, SentSignal, SignalResult } from "@bpmn-lean/platform-contracts";
import { ConfirmationDialog } from "@bpmn-lean/platform-ui-kit";
import { QueryClientProvider } from "@tanstack/react-query";
import { createElement } from "react";
import type { ComponentType, ReactNode } from "react";
import { renderToStaticMarkup } from "react-dom/server";

import { DefinitionApiError, DefinitionProtocolError } from "../src/definitions-api.ts";
import { OpenRequestKind, OpenRequests, noVersion } from "../src/open-requests.ts";
import { createQueryClient } from "../src/query-client.ts";
import { MessageUnansweredError } from "../src/sent-messages-api.ts";
import { SentSignalsApiClient } from "../src/sent-signals-api.ts";
import { useSignalForm } from "../src/use-signal-form.ts";
import { pageOf, visibleBrowser } from "./hook-page.ts";
import { loadPart, propsOf } from "./page-part.ts";

type WorkspaceProps = Parameters<typeof import("../src/sending-workspace.tsx").SendingWorkspace>[0];
type ListProps = Parameters<typeof import("../src/sent-signals-list.tsx").SentSignalsList>[0];
type PanelProps = Parameters<typeof import("../src/signals-panel.tsx").SignalsPanel>[0];
type FailedProps = Parameters<typeof import("../src/signal-result.tsx").FailedReceivers>[0];
type QuestionProps = Parameters<typeof import("../src/signal-question.tsx").SignalQuestion>[0];
const { SendingWorkspace } = await loadPart<{ SendingWorkspace: ComponentType<WorkspaceProps> }>("sending-workspace.tsx");
const { SentSignalsList, sentSignalsKey } = await loadPart<{ SentSignalsList: (props: ListProps) => ReactNode; sentSignalsKey: string }>("sent-signals-list.tsx");
const { SignalsPanel } = await loadPart<{ SignalsPanel: (props: PanelProps) => ReactNode }>("signals-panel.tsx");
const { FailedReceivers } = await loadPart<{ FailedReceivers: (props: FailedProps) => ReactNode }>("signal-result.tsx");
const { SignalQuestion } = await loadPart<{ SignalQuestion: (props: QuestionProps) => ReactNode }>("signal-question.tsx");

const sentAt = "2027-01-02T10:00:00.000Z";
type Broadcast = Extract<SignalResult, { kind: "broadcast" }>;
const broadcast = (over: Partial<Broadcast> = {}): Broadcast =>
  ({ kind: "broadcast", delivered: 0, started: 0, noLongerWaiting: 0, failed: 0, failedReceivers: [], cutShort: false, startsNotAsked: 0, ...over });
const signal = (commandId: string, name: string, result: SignalResult): SentSignal => ({ commandId, sentAt, name, result });

/** The form in a page, in front of a platform that gives the next of `answers`, and reaches two where none is left. */
function formPage(t: TestContext) {
  const sent: (readonly [id: string, request: SendSignalRequest])[] = [];
  const answers: (SignalResult | Error)[] = [];
  const given = { isOperator: true as boolean | null, found: null as SentSignal | Error | null };
  const counts = { done: 0 };
  const requests = new OpenRequests();
  const page = pageOf(() => useSignalForm({
    requests, operator: { isOperator: given.isOperator, askAgain: () => undefined }, onAnswer: () => undefined, wait: async () => undefined,
    api: {
      send: async (id, request) => {
        sent.push([id, request]);
        const answer = answers.shift() ?? broadcast({ delivered: 2 });
        if (answer instanceof Error) throw answer;
        return signal(id, request.name, answer);
      },
      find: async () => {
        if (given.found instanceof Error) throw given.found;
        return given.found;
      },
    },
  }));
  t.after(() => { page.leave(); });
  const press = (): void => { page.result.press(); page.draw(); };
  const confirm = async (): Promise<void> => {
    await page.result.confirm(() => { counts.done += 1; });
    await page.settle();
    page.draw();
  };
  return {
    page, sent, answers, given, counts, requests, press, confirm,
    enter: (name: string): void => { page.result.change({ name }); page.draw(); },
    told: (): string => {
      const { told } = page.result;
      return told === null ? "" : "failure" in told ? told.failure : told.sent.result.kind;
    },
  };
}

test("no press sends a Signal: it asks first, and only the answer to that question sends it, once", async (t) => {
  const { page, sent, counts, enter, press, confirm } = formPage(t);
  enter("price list changed");
  press();
  assert.deepEqual([page.result.isAsking, sent.length], [true, 0]);
  page.result.keep();
  page.draw();
  assert.equal(page.result.isAsking, false);
  await confirm();
  assert.equal(sent.length, 0, "an answer to no question sends nothing");
  press();
  await Promise.all([confirm(), confirm()]);
  assert.deepEqual([sent.map(([, request]) => request), page.result.isAsking, counts.done], [[{ name: "price list changed" }], false, 1]);
  assert.equal(page.result.isSent, true);
  press();
  assert.equal(page.result.isAsking, false, "the same is not even asked about until the person wants it once more");
  page.result.allowAgain();
  page.draw();
  press();
  await confirm();
  assert.deepEqual([sent.length, new Set(sent.map(([id]) => id)).size], [2, 2]);
});

test("a Signal that reached nobody can be sent again at once, and one that may have reached somebody cannot", async (t) => {
  const { page, answers, enter, press, confirm, counts } = formPage(t);
  for (const [result, isSent] of [[broadcast(), false], [broadcast({ failed: 1, failedReceivers: [{ instance: null, startEventId: "Start", refusal: { outcome: "rolledBack", code: null } }], cutShort: true }), false], [{ kind: "tooManyReceivers" }, false], [broadcast({ started: 1 }), true], [{ kind: "mayHaveBeenDelivered" }, true]] as const) {
    enter(JSON.stringify(result));
    answers.push(result);
    press();
    await confirm();
    assert.equal(page.result.isSent, isSent, JSON.stringify(result));
  }
  assert.equal(counts.done, 1);
});

test("what is missing, and who may not send, is told before any question", async (t) => {
  const { page, sent, given, enter, press, told } = formPage(t);
  press();
  assert.deepEqual([page.result.isAsking, told()], [false, "Enter the name of the Signal as the process model has it."]);
  enter("price list changed");
  given.isOperator = false;
  page.draw();
  press();
  assert.deepEqual([page.result.isAsking, told()], [false, "This try sent nothing. Only members of the operations group can send a Signal. Ask one of them to send it."]);
  given.isOperator = null;
  page.draw();
  press();
  assert.deepEqual([page.result.isAsking, sent], [false, []]);
});

test("a Signal without an answer stays open beside the Messages and is asked after under its one identifier", async (t) => {
  const { page, sent, answers, given, enter, press, confirm, told, requests } = formPage(t);
  enter("price list changed");
  answers.push(new MessageUnansweredError("No answer came back."));
  press();
  await confirm();
  assert.match(told(), /^It is not known whether the platform took the Signal/u);
  const id = sent[0]![0];
  assert.deepEqual([requests.open(OpenRequestKind.SentSignal, noVersion).map((each) => each.id), requests.open(OpenRequestKind.SentMessage, noVersion)], [[id], []]);
  given.found = new DefinitionApiError(403, "forbidden", "Only the operations group sees what became of a Signal.");
  await page.result.ask(id);
  await page.settle();
  page.draw();
  assert.equal(told(), "Only the operations group sees what became of a Signal.", "asking again would get the same");
  given.found = signal(id, "price list changed", broadcast({ delivered: 2 }));
  await page.result.ask(id);
  await page.settle();
  page.draw();
  assert.deepEqual([told(), requests.open(OpenRequestKind.SentSignal, noVersion), page.result.isSent, sent.length], ["broadcast", [], true, 1]);
});

test("the question names the Signal and whom it reaches, what it cannot tell, and has the focus on not sending", () => {
  const asked = (undecided: QuestionProps["undecided"]) => {
    const [props] = propsOf(SignalQuestion({ name: "price list changed", undecided, onCancel: () => undefined, onConfirm: () => undefined })) as readonly Parameters<typeof ConfirmationDialog>[0][];
    return { props, text: renderToStaticMarkup(createElement("div", null, props!.children)).replaceAll(/<[^>]*>/gu, "") };
  };
  const { props, text } = asked(null);
  for (const words of [
    "price list changed", "every instance that waits for it", "every version", "every process whose newest version begins with it", "the operations group may send to all of them", "cannot be taken back",
    "all other Messages and Signals wait, and so does every process that a Message or a Timer begins", "In our test that was about 10 seconds for 100 receivers and almost 2 minutes for 1,000, and it took longer until all that waited were through. Starts by hand, tasks and running instances go on as usual.",
    "cannot say beforehand how many", "more than 1,000, nobody receives it", "A model under the profile bpmn-2.0.2 takes no Signal by its name",
  ]) assert.ok(text.includes(words), words);
  assert.doesNotMatch(text, /has no answer yet/u);
  assert.match(asked({ sentBy: "ann", isFromHere: false }).text, /ann sent a Signal with this name that has no answer yet\. Only ann can send that one again, from the tab or the program that sent it\. Yours is a new one/u);
  const buttons = (propsOf(ConfirmationDialog(props!)) as readonly Readonly<{ autoFocus?: boolean; onPress?: unknown; children?: ReactNode }>[]).filter(({ onPress }) => onPress !== undefined);
  assert.deepEqual(buttons.map(({ children, autoFocus = false }) => [children, autoFocus]), [["Do not send", true], ["Send to everybody", false]]);
});

test("the question calls the repeat of one's own Signal the same one, and only another one a new one", async (t) => {
  visibleBrowser(t);
  const client = createQueryClient();
  const sent: string[] = [];
  const listed: ListedSignal[] = [];
  const api: PanelProps["api"] = {
    send: async (id, { name }) => { sent.push(id); return signal(id, name, { kind: "operatorNeeded", code: "host.requestLoop" }); },
    find: async () => null, list: async () => ({ signals: listed, next: null }),
  };
  const requests = new OpenRequests();
  const page = pageOf(() => SignalsPanel({ api, requests, operator: { isOperator: true, askAgain: () => undefined }, isActive: false }), (children) => createElement(QueryClientProvider, { client, children }));
  t.after(() => { page.leave(); client.clear(); });
  const find = <Props,>(name: string): Props | undefined => (propsOf(page.result) as readonly object[]).find((props) => name in props) as Props | undefined;
  /** What is asked when the same entries are sent while the list shows `signals`. */
  const asked = (signals: readonly ListedSignal[]): string => {
    client.setQueryData([sentSignalsKey, null], { sent: signals, next: null });
    page.draw();
    find<Readonly<{ onSubmit: (event: object) => void }>>("onSubmit")!.onSubmit({ preventDefault: () => undefined });
    page.draw();
    const question = find<QuestionProps>("undecided") ?? assert.fail("nothing is asked");
    return renderToStaticMarkup(createElement("div", null, (propsOf(SignalQuestion(question)) as readonly Parameters<typeof ConfirmationDialog>[0][])[0]!.children)).replaceAll(/<[^>]*>/gu, "");
  };
  const open = (commandId: string, sentBy: string): ListedSignal => ({ ...signal(commandId, "price list changed", { kind: "undecided" }), sentBy });
  find<Readonly<{ name: string; onChange: (event: object) => void }>>("onChange")!.onChange({ currentTarget: { value: "price list changed" } });
  page.draw();
  assert.doesNotMatch(asked([]), /has no answer yet/u);
  await find<Readonly<{ onConfirm: () => Promise<void> }>>("onConfirm")!.onConfirm();
  await page.settle();
  const [own] = sent;
  const same = /Your Signal with this name has no answer yet\. With the same values this is the same Signal again, and nobody receives it twice\. With other values it is a new one/u;
  for (const signals of [[open(own!, "demo-user")], [open("other", "ann"), open(own!, "demo-user")]]) {
    const text = asked(signals);
    assert.match(text, same);
    assert.doesNotMatch(text, /Yours is a new one|Only (?:ann|demo-user) can/u);
    find<QuestionProps>("undecided")!.onCancel();
  }
  assert.match(asked([open("other", "demo-user")]), /demo-user sent a Signal with this name that has no answer yet\..*Yours is a new one/u, "sent in another tab, whose identifier this one does not have");
  find<Readonly<{ onConfirm: () => Promise<void> }>>("onConfirm")!.onConfirm();
  await page.settle();
  assert.deepEqual(sent, [own, own], "the repeat has the identifier of the first");
});

const never = async (): Promise<never> => assert.fail("drawing asks for nothing");
const silent = { send: never, find: never, list: never };
const workspaceMarkup = (isOperator: boolean | null, over: Partial<WorkspaceProps> = {}): string => renderToStaticMarkup(createElement(QueryClientProvider, {
  client: createQueryClient(),
  children: createElement(SendingWorkspace, { messagesApi: silent, signalsApi: silent, requests: new OpenRequests(), operator: { isOperator, askAgain: () => undefined }, isActive: false, ...over }),
}));

test("an operator chooses between a Message and a Signal, and everybody else reads who can send a Signal", () => {
  const html = workspaceMarkup(true);
  for (const label of ["A Message, which one instance or process receives", "A Signal, which everybody receives who waits for it"]) assert.ok(html.includes(label), label);
  assert.match(html, /<div><div class="[^"]*" data-ui="messages">/u);
  assert.match(html, /<div hidden=""><div class="[^"]*" data-ui="signals">/u, "the Signals wait behind the Messages");
  const ofOther = workspaceMarkup(false);
  assert.match(ofOther, /Only members of the operations group can send a Signal/u);
  assert.doesNotMatch(ofOther, /type="radio"|data-ui="signals"/u);
});

test("a Signal without an answer is told of beside the Messages, where a reload leads", async () => {
  const requests = new OpenRequests();
  assert.doesNotMatch(workspaceMarkup(true, { requests }), /has no final answer yet/u);
  (await requests.send({ kind: OpenRequestKind.SentSignal, definition: noVersion, values: "" }, () => "signal-1")).unanswered();
  assert.match(workspaceMarkup(true, { requests }), /A Signal that this page sent has no final answer yet\. Choose “A Signal” above to ask what became of it\./u);
  const ofWhoeverLeftTheGroup = workspaceMarkup(false, { requests });
  assert.match(ofWhoeverLeftTheGroup, /What became of a Signal that this page sent is still open: ask one of them to look for it among the Signals sent last before anybody sends it anew/u);
  assert.doesNotMatch(ofWhoeverLeftTheGroup, /Ask one of them to send it/u);
});

test("the list shows every Signal that was sent, and names who did not take it", async (t) => {
  const { markup } = visibleBrowser(t);
  const client = createQueryClient();
  const refusal = { outcome: "rolledBack", code: null } as const;
  const failing = broadcast({
    delivered: 1, failed: 2,
    failedReceivers: [{ instance: { processInstanceId: "credit", hostingProcessInstanceId: "order-1" }, startEventId: null, refusal }, { instance: null, startEventId: "Price_Start", refusal }],
  });
  const answer: PublicSentSignals = { signals: [{ ...signal("s1", "price list changed", failing), sentBy: "shop" }], next: null };
  const page = pageOf(() => SentSignalsList({ api: { find: never, list: async () => answer }, isActive: true, operator: { isOperator: true, askAgain: () => undefined }, onOpenInstance: () => undefined }),
    (children) => createElement(QueryClientProvider, { client, children }));
  t.after(() => { page.leave(); client.clear(); });
  do {
    await new Promise((resolve) => setTimeout(resolve, 5));
    await page.settle();
  } while (client.isFetching() > 0);
  page.draw();
  const table = (propsOf(page.result) as readonly Readonly<{ rows?: readonly ListedSignal[]; rowDetails?: Readonly<{ content: (row: ListedSignal) => ReactNode }> }>[]).find(({ rows }) => rows !== undefined);
  assert.deepEqual(table?.rows?.map(({ name, sentBy }) => [name, sentBy]), [["price list changed", "shop"]]);
  const details = markup(createElement("div", null, table!.rowDetails!.content(table!.rows![0]!)));
  for (const text of ["credit", "order-1", "View instance", "Price_Start", "did not begin", "After this Signal a later step fails"]) assert.ok(details.includes(text), text);
});

test("all who did not take a Signal are shown at a press, read anew where the list names the first alone", async (t) => {
  const { markup } = visibleBrowser(t);
  const failing = (named: number): Broadcast => broadcast({
    failed: 1_000, failedReceivers: Array.from({ length: named }, (_, number) => ({ instance: null, startEventId: `Start_${String(number)}`, refusal: { outcome: "rolledBack", code: null } })),
  });
  const shown = (given: FailedProps) => {
    const page = pageOf(() => FailedReceivers(given));
    t.after(() => { page.leave(); });
    const html = (): string => markup(createElement("div", null, page.result));
    return {
      html, names: (): number => html().match(/<li>/gu)?.length ?? 0,
      press: async (label: string): Promise<void> => {
        const button = (propsOf(page.result) as readonly Readonly<{ onPress?: () => void; children?: ReactNode }>[]).find(({ onPress, children }) => onPress !== undefined && children === label);
        (button ?? assert.fail(label)).onPress!();
        await page.settle();
        page.draw();
      },
    };
  };
  const own = shown({ result: failing(620) });
  assert.equal(own.names(), 20);
  assert.match(own.html(), /The platform has no names for 380 more/u);
  await own.press("Show all");
  assert.equal(own.names(), 620);
  await own.press("Show only the first 20");
  assert.equal(own.names(), 20);

  const answers: (SentSignal | null | Error)[] = [new Error("No answer came back."), null, signal("s1", "price list changed", failing(1_000))];
  const listed = shown({ result: failing(20), readWhole: async () => {
    const answer = answers.shift()!;
    if (answer instanceof Error) throw answer;
    return answer;
  } });
  assert.doesNotMatch(listed.html(), /has no names/u, "the list does not know it");
  for (const [names, told] of [[20, /could not be read: No answer came back\./u], [20, /no longer has the record of this Signal/u], [1_000, /Start_999/u]] as const) {
    await listed.press("Show all");
    assert.equal(listed.names(), names);
    assert.match(listed.html(), told);
  }
  assert.doesNotMatch(listed.html(), /has no names|role="alert"/u);
  assert.doesNotMatch(shown({ result: broadcast({ failed: 1, failedReceivers: failing(1).failedReceivers }) }).html(), /Show all/u);
});

test("the client asks the Signals' own addresses and takes no other Signal's answer", async () => {
  const asked: string[] = [];
  const client = (body: object, status: number) => new SentSignalsApiClient("http://platform.test/app", async (input, init) => {
    asked.push(`${init?.method ?? ""} ${new URL(String(input)).pathname} ${String(init?.body)}`);
    return Response.json(body, { status });
  });
  const request = { name: "price list changed" };
  const reached = signal("s/1", "price list changed", broadcast({ delivered: 1 }));
  assert.deepEqual(await client(reached, 200).send("s/1", request), reached);
  assert.deepEqual(await client(reached, 200).find("s/1"), reached);
  assert.deepEqual(asked, [`PUT /api/v1/signals/s%2F1 ${JSON.stringify(request)}`, "GET /api/v1/signals/s%2F1 undefined"]);
  for (const [other, status] of [[{ ...reached, name: "other" }, 200], [{ ...reached, commandId: "s2" }, 200], [reached, 503]] as const) await assert.rejects(client(other, status).send("s/1", request), DefinitionProtocolError);
});
