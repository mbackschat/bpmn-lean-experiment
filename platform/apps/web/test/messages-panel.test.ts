/** The page Operations, Messages: what one press sends, who may send to whom, what is told, and the list of the Messages sent last. */
import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";
import { test } from "node:test";
import type { TestContext } from "node:test";

import type { ListedMessage, MessageResult, PublicSentMessages, SendMessageRequest, SentMessage, SentMessagePlace } from "@bpmn-lean/platform-contracts";
import { QueryClientProvider } from "@tanstack/react-query";
import { createElement, isValidElement } from "react";
import type { ComponentType, ReactNode } from "react";
import { renderToStaticMarkup } from "react-dom/server";
import { build } from "vite";

import { DefinitionApiError } from "../src/definitions-api.ts";
import { noEntries } from "../src/message-entries.ts";
import type { MessageEntries } from "../src/message-entries.ts";
import { OpenRequestKind, OpenRequests, noVersion } from "../src/open-requests.ts";
import { createQueryClient } from "../src/query-client.ts";
import { MessageUnansweredError } from "../src/sent-messages-api.ts";
import { useMessageForm } from "../src/use-message-form.ts";
import { pageOf, visibleBrowser } from "./hook-page.ts";

type PanelProps = Parameters<typeof import("../src/messages-panel.tsx").MessagesPanel>[0];
type ListProps = Parameters<typeof import("../src/sent-messages-list.tsx").SentMessagesList>[0];
const dependencies = ["react/jsx-runtime", "react", "@bpmn-lean/platform-contracts", "@bpmn-lean/platform-ui-kit", "@tanstack/react-query", "@tanstack/react-router"] as const;
const { MessagesPanel } = await loadPart<{ MessagesPanel: ComponentType<PanelProps> }>("messages-panel.tsx");
const { SentMessagesList } = await loadPart<{ SentMessagesList: ComponentType<ListProps> }>("sent-messages-list.tsx");

const sentAt = "2027-01-01T10:00:00.000Z";
const instance = { processInstanceId: "order-1", hostingProcessInstanceId: "order-1" };
const delivered: MessageResult = { kind: "delivered", instance };
const operator = (isOperator: boolean | null) => ({ isOperator, askAgain: () => undefined });
const message = (commandId: string, { name, receivers }: Pick<SendMessageRequest, "name" | "receivers">, result: MessageResult): SentMessage => ({ commandId, sentAt, name, receivers, result });

/** The form in a page, in front of a platform that gives the next of `answers`, and delivers where none is left. */
function formPage(t: TestContext, { isOperator = true as boolean | null, sendTo = undefined as string | undefined } = {}) {
  const sent: (readonly [id: string, request: SendMessageRequest])[] = [];
  const answers: (MessageResult | Error | Promise<MessageResult>)[] = [];
  const found = { message: null as SentMessage | null | Error };
  const counts = { asked: 0, answered: 0, taken: 0, done: 0 };
  const given = { isOperator, sendTo };
  const requests = new OpenRequests();
  const right = { askAgain: () => { counts.asked += 1; } };
  const page = pageOf(() => useMessageForm({
    requests, operator: { isOperator: given.isOperator, ...right }, sendTo: given.sendTo, wait: async () => undefined,
    onSendToTaken: () => { counts.taken += 1; given.sendTo = undefined; }, onAnswer: () => { counts.answered += 1; },
    api: {
      send: async (id, request) => {
        sent.push([id, request]);
        const answer = await (answers.shift() ?? delivered);
        if (answer instanceof Error) throw answer;
        return message(id, request, answer);
      },
      find: async () => {
        if (found.message instanceof Error) throw found.message;
        return found.message;
      },
    },
  }));
  t.after(() => { page.leave(); });
  return {
    page, sent, answers, found, counts, given, requests,
    enter: (change: Partial<MessageEntries>): void => { page.result.change(change); page.draw(); },
    press: async (): Promise<void> => {
      await page.result.send(() => { counts.done += 1; });
      await page.settle();
      page.draw();
    },
    told: (): string => {
      const { told } = page.result;
      return told === null ? "" : "failure" in told ? told.failure : told.message.result.kind;
    },
  };
}

const payment = { name: "payment received", receivers: "waiting", businessKey: "4711" } as const;

test("one press sends one Message: not a press meanwhile, and after it did something not the same again unasked", async (t) => {
  const { page, sent, answers, enter, press, told, counts } = formPage(t);
  enter(payment);
  const slow = Promise.withResolvers<MessageResult>();
  answers.push(slow.promise);
  const first = page.result.send(() => { counts.done += 1; });
  const meanwhile = page.result.send(() => { counts.done += 1; });
  await page.settle();
  assert.equal(page.result.busy, "send");
  slow.resolve(delivered);
  await Promise.all([first, meanwhile]);
  page.draw();
  assert.deepEqual([sent.length, told(), counts.done, page.result.isSent], [1, "delivered", 1, true]);
  await press();
  await press();
  assert.equal(sent.length, 1);

  enter({ businessKey: "4712" });
  assert.equal(page.result.isSent, false);
  await press();
  assert.equal(sent.length, 2);
  page.result.allowAgain();
  page.draw();
  await press();
  assert.equal(sent.length, 3);
  assert.equal(new Set(sent.map(([id]) => id)).size, 3, "whoever asks for it sends a Message of its own");
  enter(payment);
  assert.equal(page.result.isSent, true, "the one before the last was sent, too");
  await press();
  assert.equal(sent.length, 3);
  page.result.allowAgain();
  page.draw();
  enter({ businessKey: "4712" });
  assert.equal(page.result.isSent, true, "what was allowed for one Message is not allowed for another");
});

test("what changed nothing can be sent again at once, and what may have acted cannot", async (t) => {
  const { page, sent, answers, enter, press, told, counts } = formPage(t);
  enter(payment);
  answers.push({ kind: "noReceiver" }, { kind: "mayHaveBeenDelivered", instance: null });
  await press();
  assert.deepEqual([told(), counts.done, page.result.isSent], ["noReceiver", 0, false]);
  await press();
  assert.deepEqual([told(), counts.done, page.result.isSent, sent.length], ["mayHaveBeenDelivered", 0, true, 2]);
  await press();
  assert.equal(sent.length, 2);
  // Very rarely the instance has received it all the same, so the person looks first.
  for (const [count, kind] of [[3, "instanceFull"], [4, "instanceSilent"]] as const) {
    enter({ businessKey: kind });
    answers.push({ kind, instance });
    await press();
    await press();
    assert.deepEqual([told(), counts.done, page.result.isSent, sent.length], [kind, 0, true, count]);
  }
});

test("a Message without an answer stays open, and pressing again or asking does nothing twice", async (t) => {
  const { page, sent, answers, found, enter, press, told, requests } = formPage(t);
  const open = () => requests.open(OpenRequestKind.SentMessage, noVersion).map(({ id }) => id);
  enter(payment);
  answers.push(new MessageUnansweredError("No answer came back."));
  await press();
  assert.match(told(), /^It is not known whether the platform took the Message/u);
  const [[id]] = sent as [readonly [string, SendMessageRequest]];
  assert.deepEqual([open(), page.result.isSent], [[id], false]);

  const ask = async (): Promise<string> => {
    await page.result.ask(id);
    await page.settle();
    return told();
  };
  assert.match(await ask(), /^The platform has no Message under the identifier .* Enter the same again and send it/u);
  found.message = new TypeError("The server is away.");
  assert.match(await ask(), /^What became of the Message could not be read: The server is away\. Ask again/u);
  found.message = message(id, payment, { kind: "undecided" });
  assert.equal(await ask(), "undecided");
  assert.deepEqual(open(), [id]);
  answers.push({ kind: "undecided" }, { kind: "undecided" }, { kind: "undecided" }, { kind: "undecided" });
  await press();
  assert.ok(sent.every(([each]) => each === id));
  found.message = message(id, payment, delivered);
  assert.equal(await ask(), "delivered");
  assert.deepEqual([open(), page.result.isSent], [[], true], "what it was told of is as sent as after a press");
  const before = sent.length;
  await press();
  assert.equal(sent.length, before);
});

test("nothing goes while the right is unknown, and whoever is no operator can only begin a process", async (t) => {
  const { page, sent, answers, enter, press, told, counts, given } = formPage(t, { isOperator: null });
  enter({ name: "payment received", businessKey: "4711" });
  assert.equal(page.result.isWaitingForRight, true);
  await press();
  assert.deepEqual([sent, told()], [[], ""]);
  given.isOperator = false;
  page.draw();
  assert.deepEqual([page.result.isWaitingForRight, page.result.entries.receivers], [false, "start"]);
  await press();
  assert.deepEqual(sent.map(([, request]) => request), [{ name: "payment received", receivers: "start", businessKey: "4711" }]);
  given.isOperator = true;
  page.draw();
  assert.equal(page.result.entries.receivers, null, "an operator chooses");
  enter(payment);
  answers.push(new DefinitionApiError(403, "forbidden", "No."));
  await press();
  assert.deepEqual([counts.asked, /Only members of the operations group/u.test(told())], [1, true]);
});

test("a Message that is meant for an instance that waits never begins a process because the right went meanwhile", async (t) => {
  for (const aimed of [
    { receivers: "waiting" }, { receivers: "waitingOrStart" }, { receivers: null, processInstanceId: "order-1" }, { receivers: null, match: [{ id: 1, name: "customer", kind: "string", value: "7" }] },
  ] as const) {
    const { page, sent, enter, press, told, given } = formPage(t);
    enter({ ...payment, ...aimed });
    given.isOperator = false;
    page.draw();
    assert.deepEqual([page.result.entries, page.result.isForOperators], [{ ...noEntries, ...payment, ...aimed }, true], "nothing that was entered goes");
    await press();
    assert.match(told(), /^This try sent nothing\. Only members of the operations group/u);
    assert.equal(sent.length, 0);
    page.result.beginInstead();
    page.draw();
    assert.equal(page.result.isForOperators, false);
    await press();
    assert.deepEqual(sent.map(([, request]) => request), [{ name: "payment received", receivers: "start", businessKey: "4711" }]);
  }
  const handed = formPage(t, { isOperator: false, sendTo: "order-1" });
  await handed.page.settle();
  handed.page.draw();
  handed.enter({ name: "payment received" });
  await handed.press();
  assert.deepEqual([handed.sent, handed.page.result.isForOperators], [[], true]);
});

test("the form takes over the instance whose page led to it, once, and keeps what was entered", async (t) => {
  const { page, enter, counts, given } = formPage(t);
  enter({ name: "payment received", receivers: "start" });
  given.sendTo = "order-1";
  page.draw();
  await page.settle();
  page.draw();
  assert.deepEqual([page.result.entries.name, page.result.entries.receivers, page.result.entries.processInstanceId, counts.taken], ["payment received", "waiting", "order-1", 1]);
  enter({ processInstanceId: "" });
  given.sendTo = "order-1";
  page.draw();
  await page.settle();
  assert.equal(page.result.entries.processInstanceId, "order-1", "the same instance once more");
});

test("what is missing is told and nothing is sent", async (t) => {
  const { sent, enter, press, told, requests } = formPage(t);
  await press();
  assert.equal(told(), "Enter the name of the Message as the process model has it.");
  enter({ name: "paid" });
  await press();
  assert.equal(told(), "Choose who may receive the Message.");
  assert.deepEqual([sent, requests.open(OpenRequestKind.SentMessage, noVersion)], [[], []]);
});

const never = async (): Promise<never> => assert.fail("drawing asks for nothing");
const panelMarkup = (isOperator: boolean | null): string => renderToStaticMarkup(createElement(QueryClientProvider, { client: createQueryClient(), children: createElement(MessagesPanel, {
  api: { send: never, find: never, list: never }, requests: new OpenRequests(), operator: operator(isOperator), isActive: false,
}) }));

test("the operators choose who may receive it and see the list, and everybody else is told who can", () => {
  const ofOperator = panelMarkup(true);
  for (const label of ["An instance that waits for it, or a new one if none waits", "Only an instance that waits for it", "Only a process that begins with it"]) assert.ok(ofOperator.includes(label), label);
  assert.equal(ofOperator.match(/type="radio"[^>]*checked/gu), null, "nobody is chosen for the person");
  assert.match(ofOperator, /Messages sent last/u);
  for (const [isOperator, told] of [[false, /Only members of the operations group can send one to an instance that waits\. Ask one of them/u], [null, /Checking to whom you can send a Message/u]] as const) {
    const html = panelMarkup(isOperator);
    assert.match(html, told);
    assert.doesNotMatch(html, /type="radio"|Messages sent last|Values the instance must have/u);
    assert.equal(/<button[^>]* disabled=""[^>]*>Send</u.test(html), isOperator === null);
  }
});

const listed = (commandId: string, result: MessageResult, over: Partial<ListedMessage> = {}): ListedMessage => ({ ...message(commandId, payment, result), sentBy: "shop", businessKey: "4711", ...over });

/** The list with the pages that `answer` gives for each place. */
async function openedList(t: TestContext, answer: (before: SentMessagePlace | undefined) => PublicSentMessages, askAgain = () => undefined as void) {
  const { markup } = visibleBrowser(t);
  const client = createQueryClient();
  const right = { isOperator: true, askAgain };
  const asked: (string | undefined)[] = [];
  const page = pageOf(() => (SentMessagesList as unknown as (props: ListProps) => ReactNode)({
    api: { list: async (before) => { asked.push(before?.commandId); return answer(before); } }, isActive: true, operator: right, onOpenInstance: () => undefined,
  }), (children) => createElement(QueryClientProvider, { client, children }));
  const settle = async (): Promise<void> => {
    do {
      await new Promise((resolve) => setTimeout(resolve, 5));
      await page.settle();
    } while (client.isFetching() > 0);
    page.draw();
    await page.settle();
  };
  t.after(() => { page.leave(); client.clear(); });
  await settle();
  const elements = () => propsOf(page.result) as readonly Readonly<{ children?: ReactNode; onPress?: () => void; rows?: readonly ListedMessage[]; rowDetails?: Readonly<{ content: (row: ListedMessage) => ReactNode }> }>[];
  return {
    asked, markup,
    table: () => elements().find(({ rows }) => rows !== undefined),
    text: () => elements().flatMap(({ children }) => typeof children === "string" ? [children] : []),
    press: async (label: string) => { elements().find(({ children, onPress }) => children === label && onPress !== undefined)!.onPress!(); await settle(); },
  };
}

test("the list shows who sent what with which result, and reads older ones page by page", async (t) => {
  const pages: Readonly<Record<string, PublicSentMessages>> = {
    "": { messages: [listed("m3", { kind: "undecided" }), listed("m2", delivered)], next: { sentAt, commandId: "m2" } },
    m2: { messages: [listed("m1", { kind: "noReceiver" }, { businessKey: null })], unnamed: 1, next: null },
  };
  const list = await openedList(t, (before) => pages[before?.commandId ?? ""]!);
  assert.deepEqual(list.table()?.rows?.map(({ commandId }) => commandId), ["m3", "m2"]);
  await list.press("Show older Messages");
  assert.deepEqual([list.table()?.rows?.map(({ commandId }) => commandId), list.text().includes("Show older Messages")], [["m1"], false]);
  await list.press("Back to the last ones");
  assert.deepEqual([list.table()?.rows?.length, list.asked.slice(0, 2)], [2, [undefined, "m2"]]);
  const details = list.markup(list.table()!.rowDetails!.content(listed("m2", { kind: "delivered", instance: { processInstanceId: "credit", hostingProcessInstanceId: "order-1" } })) as never);
  for (const text of ["credit", "order-1", "View instance", "m2", "payment received"]) assert.ok(details.includes(text), text);
});

test("an empty list says so, and a person who is no operator any more is asked for again", async (t) => {
  assert.ok((await openedList(t, () => ({ messages: [], next: null }))).text().includes("Nobody has sent a Message by its name."));
  let again = 0;
  const list = await openedList(t, () => { throw new DefinitionApiError(403, "forbidden", "Only the operations group sees which Messages were sent."); }, () => { again += 1; });
  assert.ok(list.text().includes("Only the operations group sees which Messages were sent."));
  assert.equal(again, 1);
});

function propsOf(node: ReactNode): readonly object[] {
  return Array.isArray(node) ? node.flatMap(propsOf) : isValidElement<Readonly<{ children?: ReactNode }>>(node) ? [node.props, ...propsOf(node.props.children)] : [];
}

async function loadPart<Part>(file: string): Promise<Part> {
  const built = await build({
    configFile: false, logLevel: "silent",
    build: {
      minify: false, ssr: fileURLToPath(new URL(`../src/${file}`, import.meta.url)), target: "esnext", write: false,
      rollupOptions: { external: (id) => id.endsWith("/definitions-api.ts") || dependencies.includes(id as typeof dependencies[number]) },
    },
  });
  if (Array.isArray(built) || !("output" in built)) throw new Error("Unexpected build result of the page's part.");
  const chunk = built.output.find((entry) => entry.type === "chunk");
  if (chunk === undefined) throw new Error("The bundle of the page's part is missing.");
  // The part knows an error of the platform by its class, which is this test's own one only if both take it from the source.
  let runnable = chunk.code.replaceAll(/["'][^"'\n]*\/definitions-api\.ts["']/gu, JSON.stringify(import.meta.resolve("../src/definitions-api.ts")));
  for (const dependency of dependencies) for (const quote of ["'", '"']) {
    runnable = runnable.replaceAll(`${quote}${dependency}${quote}`, JSON.stringify(import.meta.resolve(dependency)));
  }
  return await import(`data:text/javascript;base64,${Buffer.from(runnable).toString("base64")}`) as Part;
}
