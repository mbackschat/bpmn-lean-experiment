/** What a tab keeps of the requests that no answer decided, and what a reload, another version and "Forget it" make of them. */
import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";
import { test } from "node:test";

import type { DeployedDefinitionVersion, ProcessInstanceStartResult } from "@bpmn-lean/platform-contracts";
import { createElement, isValidElement } from "react";
import type { ComponentType, ReactElement, ReactNode } from "react";
import { renderToStaticMarkup } from "react-dom/server";
import { build } from "vite";

import { DefinitionStartAttempts } from "../src/definition-start-attempt.ts";
import { DefinitionApiError } from "../src/definitions-api.ts";
import { OpenRequestKind, OpenRequests, rememberedRequests, tabStorage } from "../src/open-requests.ts";
import type { OpenRequest, RequestStorage } from "../src/open-requests.ts";
import { pageOf } from "./hook-page.ts";
import { clickButton } from "./shared-button.ts";

const dependencies = ["react/jsx-runtime", "react", "@bpmn-lean/platform-ui-kit", "@bpmn-lean/platform-contracts"] as const;

/** What `sources` export, in one bundle: a class that two of them name is the same one there, and another one than this file's own. */
async function bundled(...sources: readonly string[]): Promise<Record<string, ComponentType<object>>> {
  const entry = "virtual:bundled";
  const built = await build({
    configFile: false, logLevel: "silent",
    plugins: [{
      name: "bundled-sources",
      resolveId: (id) => id === entry ? id : null,
      load: (id) => id === entry ? sources.map((source) => `export * from ${JSON.stringify(fileURLToPath(new URL(source, import.meta.url)))};`).join("\n") : null,
    }],
    build: {
      minify: false, write: false, target: "esnext",
      ssr: true,
      rollupOptions: { input: entry, external: (id) => dependencies.includes(id as typeof dependencies[number]) },
    },
  });
  if (Array.isArray(built) || !("output" in built)) throw new Error("Unexpected open request test bundle.");
  const chunk = built.output.find((entry) => entry.type === "chunk" && entry.isEntry);
  if (chunk === undefined || chunk.type !== "chunk") throw new Error("Open request test bundle is missing.");
  let runnable = chunk.code;
  for (const dependency of dependencies) {
    runnable = runnable.replaceAll(`'${dependency}'`, JSON.stringify(import.meta.resolve(dependency)));
    runnable = runnable.replaceAll(`"${dependency}"`, JSON.stringify(import.meta.resolve(dependency)));
  }
  return await import(`data:text/javascript;base64,${Buffer.from(runnable).toString("base64")}`);
}

const { MessageStartPublicationPanel, DefinitionApiError: AnswerOfPanel } = await bundled("../src/message-start-publication-panel.tsx", "../src/definitions-api.ts") as unknown as
  Readonly<{ MessageStartPublicationPanel: ComponentType<object>; DefinitionApiError: typeof DefinitionApiError }>;
const { CorrelatedMessagePanel, DefinitionApiError: AnswerOfCorrelated } = await bundled("../src/correlated-message-panel.tsx", "../src/definitions-api.ts") as unknown as
  Readonly<{ CorrelatedMessagePanel: ComponentType<object>; DefinitionApiError: typeof DefinitionApiError }>;
const { OpenRequestNotice } = await bundled("../src/open-request-notice.tsx");

const definition = {
  processId: "Order", version: 2, semanticProfile: "profile", sourceOverlay: null,
  source: { kind: "bpmnSource", id: "a.bpmn", sha256: "a".repeat(64), byteLength: 1, declaredEncoding: null, decodedAs: "UTF-8" },
  startCapabilities: {
    messageStarts: [{ startEventId: "Start", channel: { kind: "operationMessage", interfaceId: "Orders", interfaceOperationId: "receive", messageId: "Order" } }],
    timerStarts: [],
  },
} as const satisfies DeployedDefinitionVersion;

/** The storage of one tab, which a reload finds as it was left. */
function tab(): RequestStorage & Readonly<{ read: () => string }> {
  const held = new Map<string, string>();
  return {
    getItem: (key) => held.get(key) ?? null,
    setItem: (key, value) => { held.set(key, value); },
    read: () => [...held.values()].join("\n"),
  };
}
const start = (values: string) => ({ kind: OpenRequestKind.Start, definition, values });
const open = (requests: OpenRequests) => requests.open(OpenRequestKind.Start, definition).map(({ id }) => id);
let drawn = 0;
const draw = () => `id-${drawn += 1}`;

test("after a reload the same values go under the identity they had, and others, or another version, under their own", async () => {
  const storage = tab();
  const sent = await new OpenRequests(storage).send(start("one"), () => "first");
  sent.unanswered();
  const reloaded = new OpenRequests(storage);
  assert.deepEqual(open(reloaded), ["first"]);
  const again = await reloaded.send(start("one"), () => "second");
  assert.deepEqual([again.id, again.sentBefore], ["first", true]);
  assert.equal((await reloaded.send(start("two"), () => "third")).id, "third");
  assert.equal((await reloaded.send({ ...start("one"), definition: { ...definition, version: 3 } }, () => "fourth")).id, "fourth");
  assert.equal((await reloaded.send({ ...start("one"), kind: OpenRequestKind.MessageStart }, () => "fifth")).id, "fifth");
});

test("a reload while the request is on its way keeps it, though the page does not call it unanswered before", async () => {
  const storage = tab();
  const requests = new OpenRequests(storage);
  await requests.send(start("one"), () => "first");
  assert.deepEqual([open(requests), open(new OpenRequests(storage))], [[], ["first"]]);
});

test("a page that the browser shows again from its memory does not write over what the tab has kept since", async () => {
  const storage = tab();
  const kept = new EventTarget();
  const left = new OpenRequests(storage, undefined, kept);
  (await new OpenRequests(storage).send(start("sent by the later page"), draw)).unanswered();
  kept.dispatchEvent(Object.assign(new Event("pageshow"), { persisted: true }));
  assert.equal(open(left).length, 1);
  (await left.send(start("sent after going back"), draw)).unanswered();
  assert.equal(open(new OpenRequests(storage)).length, 2);
});

test("of what was sent only a digest is kept, with the identity, the time, the process and the version", async () => {
  const storage = tab();
  const requests = new OpenRequests(storage, () => new Date("2026-05-04T03:02:01.000Z"));
  (await requests.send(start(JSON.stringify({ businessKey: "Order of Ada Lovelace" })), () => "first")).unanswered();
  assert.doesNotMatch(storage.read(), /Ada|Lovelace|businessKey/u);
  const [kept] = JSON.parse(storage.read()) as Record<string, unknown>[];
  assert.deepEqual(Object.keys(kept!).sort(), ["digest", "id", "kind", "processId", "sentAt", "version"]);
  assert.match(String(kept!.digest), /^[0-9a-f]{64}$/u);
  assert.deepEqual([kept!.id, kept!.sentAt, kept!.processId, kept!.version], ["first", "2026-05-04T03:02:01.000Z", "Order", 2]);
});

test("an answer that decides a request takes it away, and one under an identity that serves on keeps it for this page alone", async () => {
  const storage = tab();
  const requests = new OpenRequests(storage);
  (await requests.send(start("one"), () => "first")).decided();
  const second = await requests.send(start("one"), () => "second");
  assert.equal(second.id, "second");
  second.answered();
  assert.deepEqual([open(requests), open(new OpenRequests(storage)), storage.read()], [[], [], "[]"]);
  assert.equal((await requests.send(start("one"), draw)).id, "second");
});

test("a late answer takes away no later request of the same values", async () => {
  const requests = new OpenRequests(tab());
  const first = await requests.send(start("one"), () => "first");
  requests.drop(OpenRequestKind.Start, definition, "first");
  (await requests.send(start("one"), () => "second")).unanswered();
  first.decided();
  assert.deepEqual(open(requests), ["second"]);
});

test("a tab that stores nothing, or something else under the name, leaves the page as it is without storage", async () => {
  const refusing: RequestStorage = { getItem: () => { throw new Error("SecurityError"); }, setItem: () => { throw new Error("QuotaExceededError"); } };
  for (const storage of [refusing, null, { getItem: () => "not JSON", setItem: () => undefined }, { getItem: () => "[{\"id\":7}, null]", setItem: () => undefined }]) {
    const requests = new OpenRequests(storage);
    (await requests.send(start("one"), () => "first")).unanswered();
    assert.equal((await requests.send(start("one"), () => "second")).id, "first");
  }
  assert.equal(typeof tabStorage, "function");
});

test("the tab keeps as many of one kind as it says, the oldest yielding first", async () => {
  const storage = tab();
  const requests = new OpenRequests(storage);
  (await requests.send({ ...start("message"), kind: OpenRequestKind.MessageStart }, () => "message")).unanswered();
  for (let index = 0; index <= rememberedRequests; index += 1) (await requests.send(start(`v${index}`), () => `id-v${index}`)).unanswered();
  const reloaded = new OpenRequests(storage);
  assert.equal(open(reloaded).length, rememberedRequests);
  assert.equal(open(reloaded)[0], "id-v1");
  assert.equal(reloaded.open(OpenRequestKind.MessageStart, definition).length, 1);
});

const unanswered = new Error("Failed to fetch");
const started: ProcessInstanceStartResult = { status: "started", contentCompared: true, instance: { processInstanceId: "I", definition } };
const valued = { initialVariables: [], businessKey: "4711" };

test("a start without an answer keeps its identity over a reload, until an answer decides it", async () => {
  const storage = tab();
  const sent: string[] = [];
  const answers: (ProcessInstanceStartResult | Error)[] = [unanswered, started, started];
  const api = { start: async (_definition: unknown, startId: string) => { sent.push(startId); const answer = answers.shift()!; if (answer instanceof Error) throw answer; return answer; } };
  const loaded = () => new DefinitionStartAttempts(draw, undefined, new OpenRequests(storage));
  await assert.rejects(loaded().start(api, definition, valued));
  await loaded().start(api, definition, valued);
  await loaded().start(api, definition, valued);
  assert.equal(sent[1], sent[0]);
  assert.notEqual(sent[2], sent[0]);
  assert.equal(storage.read(), "[]");
});

test("a start whose first answer says that nothing was started is not kept, and a repeat's rejection is", async () => {
  const storage = tab();
  const rejected: ProcessInstanceStartResult = { status: "rejected", definition, failure: { code: "definition-not-deployed", evidence: "not registered" } };
  const answers: (ProcessInstanceStartResult | Error)[] = [rejected, unanswered, rejected];
  const api = { start: async () => { const answer = answers.shift()!; if (answer instanceof Error) throw answer; return answer; } };
  const attempts = new DefinitionStartAttempts(draw, undefined, new OpenRequests(storage));
  await attempts.start(api, definition, valued);
  assert.equal(storage.read(), "[]");
  await assert.rejects(attempts.start(api, definition, valued));
  await attempts.start(api, definition, valued);
  assert.equal(open(new OpenRequests(storage)).length, 1);
});

test("a first start that the server refuses is not kept as one without an answer, and a repeat's refusal is", async () => {
  const storage = tab();
  const refused = new DefinitionApiError(422, "invalidRequest", "The business key is not accepted.");
  const answers: Error[] = [refused, unanswered, refused];
  const api = { start: async () => { throw answers.shift()!; } };
  const attempts = new DefinitionStartAttempts(draw, undefined, new OpenRequests(storage));
  await assert.rejects(attempts.start(api, definition, valued));
  assert.equal(storage.read(), "[]");
  await assert.rejects(attempts.start(api, definition, valued));
  await assert.rejects(attempts.start(api, definition, valued));
  assert.equal(open(new OpenRequests(storage)).length, 1);
});

type Drawn = Readonly<{ children?: ReactNode; name?: string; onChange?: (event: object) => void; onPress?: () => void; onSubmit?: (event: object) => void; type?: unknown; tabIndex?: number; ref?: { current: unknown }; afterwards?: unknown; onForgotten?: (id: string) => void; "aria-describedby"?: string; id?: string }>;

function elementsOf(node: ReactNode): readonly Drawn[] {
  if (Array.isArray(node)) return node.flatMap(elementsOf);
  return isValidElement<Drawn>(node) ? [node.props, ...elementsOf(node.props.children)] : [];
}

/** One load of a panel, or one mounting of it after another version was shown, over `requests`. */
function mounted(panel: ComponentType<object>, own: object) {
  const given = { names: { reading: { answer: {} }, readAgain: () => undefined }, ...own };
  const page = pageOf(() => (panel as (props: object) => ReactElement)(given));
  return {
    drawn: () => elementsOf(page.result),
    markup: () => renderToStaticMarkup(page.result),
    enter: async (name: string, value: string) => {
      elementsOf(page.result).find((element) => element.name === name)!.onChange!({ currentTarget: { value } });
      await page.settle();
    },
    submit: async () => {
      elementsOf(page.result).find(({ onSubmit }) => onSubmit !== undefined)!.onSubmit!({ preventDefault: () => undefined });
      await page.settle();
    },
    /** A click or tap as the browser counts it, on a button that asks for the count; a press on any other. */
    press: async (label: string, detail = 1, timeStamp?: number) => {
      const button = elementsOf(page.result).find((element) => element.onPress !== undefined && element.children === label)!;
      clickButton(button, { detail, nativeEvent: { pointerType: "mouse" }, ...(timeStamp === undefined ? {} : { timeStamp }) });
      await page.settle();
    },
    draw: page.draw,
    settle: page.settle,
    leave: page.leave,
  };
}

test("a publication without an answer goes under its ID again after another version and after a reload, and the page says so", async () => {
  const storage = tab();
  const sent: string[] = [];
  let answer: "nothing" | "accepted" = "nothing";
  const api = {
    publish: async (publicationId: string) => {
      sent.push(publicationId);
      if (answer === "nothing") throw unanswered;
      return { publicationId, definition, messageStart: definition.startCapabilities.messageStarts[0], status: "accepted", instance: { processInstanceId: "I", definition } };
    },
  };
  let requests = new OpenRequests(storage);
  const publish = async (businessKey: string) => {
    const panel = mounted(MessageStartPublicationPanel!, { api, definition, requests });
    await panel.enter("businessKey", businessKey);
    await panel.submit();
    panel.leave();
  };
  await publish("4711");
  await publish("4711");
  requests = new OpenRequests(storage);
  assert.equal(requests.open(OpenRequestKind.MessageStart, definition).length, 1);
  assert.match(mounted(MessageStartPublicationPanel!, { api, definition, requests }).markup(), /no final answer for the publication sent at/u);
  await publish("4712");
  answer = "accepted";
  await publish("4711");
  await publish("4711");
  assert.deepEqual([sent[1], sent[3]], [sent[0], sent[0]]);
  assert.notEqual(sent[2], sent[0], "another business key is another publication");
  assert.notEqual(sent[4], sent[0], "an accepted one is over");
});

// The same answer is told of somebody else's start and of the person's own that the engine refused or no longer keeps, and only operations can look it up, by its ID.
for (const message of ["This publication ID was already used by another person.", "The engine refused the start with this publication ID, and nothing runs under it.",
  "This publication ID belongs to an earlier start that the engine no longer keeps."]) test(`after the answer "${message}" the page says by its ID that the request is used up, also over a reload, and forgets it at the person's word`, async () => {
  const storage = tab();
  const answers: Error[] = [unanswered, new AnswerOfPanel(409, "conflict", message), unanswered];
  const api = { publish: async () => { throw answers.shift()!; } };
  const panel = mounted(MessageStartPublicationPanel!, { api, definition, requests: new OpenRequests(storage) });
  const sentAgain = /asks what became of it/u;
  await panel.submit();
  const [{ id }] = new OpenRequests(storage).open(OpenRequestKind.MessageStart, definition) as [OpenRequest];
  const usedUp = new RegExp(`The ID <code>${id}</code> of the publication sent at <time[^>]*>[^<]*</time> is used up\\. Sending the same again brings the same answer and starts nothing\\.`, "u");
  assert.match(panel.markup(), sentAgain);
  await panel.submit();
  for (const markup of [panel.markup(), mounted(OpenRequestNotice!, { requests: new OpenRequests(storage), kind: OpenRequestKind.MessageStart, definition, afterwards: { current: null } }).markup()]) {
    assert.match(markup, usedUp);
    assert.doesNotMatch(markup, sentAgain);
  }
  assert.ok(panel.markup().includes(message));
  panel.leave();
  const notice = mounted(OpenRequestNotice!, { requests: new OpenRequests(storage), kind: OpenRequestKind.MessageStart, definition, afterwards: { current: null } });
  await notice.press("Forget it: a further publication is a new one");
  assert.equal(storage.read(), "[]");
});

test("an ID that the person wrote is sent, whatever is open", async () => {
  const sent: string[] = [];
  const api = { publish: async (publicationId: string) => { sent.push(publicationId); throw unanswered; } };
  const requests = new OpenRequests(tab());
  const first = mounted(MessageStartPublicationPanel!, { api, definition, requests });
  await first.submit();
  first.leave();
  const second = mounted(MessageStartPublicationPanel!, { api, definition, requests });
  await second.enter("publicationId", "mine");
  await second.submit();
  second.leave();
  assert.equal(sent[1], "mine");
});

test("where several Messages start a process the person chooses one by its name, and another one is another publication", async () => {
  const direct = (number: number) => ({ startEventId: `Start_${number}`, channel: { kind: "directMessage", messageId: `Message_${number}` } }) as const;
  const several = { ...definition, startCapabilities: { messageStarts: [direct(1), direct(2)], timerStarts: [] } } as const satisfies DeployedDefinitionVersion;
  const sent: unknown[][] = [];
  const page = mounted(MessageStartPublicationPanel!, {
    api: { publish: async (id: string, _definition: unknown, messageStart: unknown) => { sent.push([id, messageStart]); throw unanswered; } },
    names: { reading: { answer: { messageNames: [{ messageId: "Message_1", name: "Order received" }] } }, readAgain: () => undefined },
    definition: several, requests: new OpenRequests(tab()),
  });
  await page.settle();
  assert.match(page.markup(), />Order received \(Start Event Start_1\)<[\s\S]*>Message_2 \(Start Event Start_2\)</u);
  await page.submit();
  await page.enter("messageStart", "1");
  await page.submit();
  await page.enter("messageStart", "0");
  await page.submit();
  page.leave();
  assert.deepEqual(sent.map(([, messageStart]) => messageStart), [direct(1), direct(2), direct(1)]);
  assert.notEqual(sent[1]![0], sent[0]![0]);
  assert.equal(sent[2]![0], sent[0]![0], "the first one again asks what became of it");
});

test("the page tells by which Message an accepted publication started the process, by its identifier where the name cannot be read", async () => {
  for (const [reading, told] of [
    [{ answer: { messageNames: [{ messageId: "Order", name: "Order received" }] } }, "Order received"], [{ error: "no answer" }, "<code>Order</code>"],
  ] as const) {
    const page = mounted(MessageStartPublicationPanel!, {
      api: { publish: async (publicationId: string, _definition: unknown, messageStart: unknown) => ({ publicationId, definition, messageStart, status: "accepted", instance: { processInstanceId: "I", definition } }) },
      names: { reading, readAgain: () => undefined }, definition, requests: new OpenRequests(tab()),
    });
    await page.settle();
    await page.submit();
    assert.ok(page.markup().split("Publication accepted")[1]!.includes(`<dd>${told}</dd>`), page.markup());
    page.leave();
  }
});

const capability = { catches: [{ elementId: "Catch" }], channel: { kind: "operationMessage", interfaceId: "I", interfaceOperationId: "receive", messageId: "M" }, correlationKeyId: "K" } as const;

test("a Message to waiting instances without an answer goes under its command ID again after a reload, unless a new command is asked for", async () => {
  const storage = tab();
  const sent: string[] = [];
  const api = { getCapabilities: async () => ({ definition, messages: [capability] }), publish: async (commandId: string) => { sent.push(commandId); throw unanswered; } };
  const publish = async (value: string, newCommand = false) => {
    const panel = mounted(CorrelatedMessagePanel!, { operator: { isOperator: true, askAgain: () => undefined }, api, definition, requests: new OpenRequests(storage) });
    await panel.settle();
    await panel.enter("messageValue", value);
    if (newCommand) await panel.press("New command");
    await panel.submit();
    panel.leave();
  };
  await publish("Order-1");
  await publish("Order-1");
  await publish("Order-2");
  await publish("Order-1", true);
  await publish("Order-1");
  assert.equal(sent[1], sent[0]);
  assert.notEqual(sent[2], sent[0]);
  assert.notEqual(sent[3], sent[0]);
  assert.equal(sent[4], sent[3]);
  assert.doesNotMatch(storage.read(), /Order-1|Order-2/u);
});

test("after a conflict a Message to waiting instances is told as used up by its ID, without the advice to send it again", async () => {
  const storage = tab();
  const answers: Error[] = [unanswered, new AnswerOfCorrelated(409, "conflict", "The command identity conflicts with another correlated Message publication.")];
  const api = { getCapabilities: async () => ({ definition, messages: [capability] }), publish: async () => { throw answers.shift()!; } };
  const panel = mounted(CorrelatedMessagePanel!, { operator: { isOperator: true, askAgain: () => undefined }, api, definition, requests: new OpenRequests(storage) });
  await panel.settle();
  await panel.enter("messageValue", "Order-1");
  await panel.submit();
  assert.match(panel.markup(), /asks what became of it/u);
  await panel.submit();
  const [{ id }] = new OpenRequests(storage).open(OpenRequestKind.CorrelatedMessage, definition) as [OpenRequest];
  assert.match(panel.markup(), new RegExp(`The ID <code>${id}</code> of the Message sent at <time[^>]*>[^<]*</time> is used up\\. Sending the same again brings the same answer and delivers nothing\\.`, "u"));
  assert.doesNotMatch(panel.markup(), /asks what became of it/u);
});

test("whoever left the operations group reads why their Message was refused, and still what became of an earlier one is open", async () => {
  const answers: Error[] = [unanswered, new AnswerOfCorrelated(403, "forbidden", "Only members can. This request sent nothing.")];
  const api = { getCapabilities: async () => ({ definition, messages: [capability] }), publish: async () => { throw answers.shift()!; } };
  let isOperator = true;
  const panel = mounted(CorrelatedMessagePanel!, { operator: { get isOperator() { return isOperator; }, askAgain: () => { isOperator = false; } }, api, definition, requests: new OpenRequests(tab()) });
  await panel.settle();
  await panel.enter("messageValue", "Order-1");
  await panel.submit();
  assert.match(panel.markup(), /<form/u);
  await panel.submit();
  const markup = panel.markup();
  assert.doesNotMatch(markup, /<form/u);
  assert.match(markup, /Only members of the operations group can send a Message to a waiting instance\./u);
  assert.match(markup, /Only members can\. This request sent nothing\./u);
  assert.match(markup, /This page has no final answer for the Message sent at <time[^>]*>[^<]*<\/time>\. Only members of the operations group can ask what became of it\./u);
  assert.doesNotMatch(markup, /Choose the same Message/u, "there is no form to do it in");
  isOperator = true;
  panel.draw();
  assert.match(panel.markup(), /Choose the same Message, enter the same value and publish again/u);
  panel.leave();
});

test("an ID that the person chose is chosen for one sending: the next values get one by the same rules as ever", async () => {
  const sent: string[] = [];
  const api = { getCapabilities: async () => ({ definition, messages: [capability] }), publish: async (commandId: string) => { sent.push(commandId); throw unanswered; } };
  const panel = mounted(CorrelatedMessagePanel!, { operator: { isOperator: true, askAgain: () => undefined }, api, definition, requests: new OpenRequests(tab()) });
  await panel.settle();
  await panel.press("New command");
  for (const value of ["Order-1", "Order-2", "Order-1"]) {
    await panel.enter("messageValue", value);
    await panel.submit();
  }
  panel.leave();
  assert.notEqual(sent[1], sent[0], "another value is another Message");
  assert.equal(sent[2], sent[0]);
});

test("the notice of an open request tells when it was sent and forgets it at the person's word", async () => {
  const storage = tab();
  const requests = new OpenRequests(storage, () => new Date("2026-05-04T03:02:01.000Z"));
  (await requests.send(start("one"), () => "first")).unanswered();
  const notice = mounted(OpenRequestNotice!, { requests, kind: OpenRequestKind.Start, definition, afterwards: { current: null } });
  const markup = notice.markup();
  assert.match(markup, /<time dateTime="2026-05-04T03:02:01\.000Z">/u);
  assert.match(markup, /Enter the same values and start again: that asks what became of it and gives no second instance\. With other values it is a new start\./u);
  assert.match(markup, /another tab or browser/u);
  await notice.press("Forget it: a further start is a new one");
  assert.deepEqual([notice.markup(), storage.read(), (await requests.send(start("one"), () => "second")).id], ["", "[]", "second"]);
  notice.leave();
  assert.equal(renderToStaticMarkup(createElement(OpenRequestNotice!, { requests: new OpenRequests(), kind: OpenRequestKind.Start, definition } as object)), "");
});

test("a double click on “Forget it” forgets one open request, the next single click another, and the focus goes on to what is left", async () => {
  const requests = new OpenRequests(tab());
  const openStarts = () => requests.open(OpenRequestKind.Start, definition).length;
  (await requests.send(start("one"), () => "first")).unanswered();
  (await requests.send(start("two"), () => "second")).unanswered();
  const focused: string[] = [];
  const focusable = (name: string) => ({ current: { focus: () => { focused.push(name); } } });
  const notice = mounted(OpenRequestNotice!, { requests, kind: OpenRequestKind.Start, definition, afterwards: focusable("form") });
  // Nothing draws here, so the notice's own element is stood in for.
  notice.drawn().find(({ tabIndex }) => tabIndex === -1)!.ref!.current = focusable("notice").current;
  const forget = "Forget it: a further start is a new one";
  await notice.press(forget);
  assert.deepEqual([openStarts(), focused], [1, ["notice"]]);
  await notice.press(forget, 2);
  assert.equal(openStarts(), 1, "the second click of the pair lands on the next request's button");
  await notice.press(forget);
  assert.deepEqual([openStarts(), focused.at(-1)], [0, "form"]);
  notice.leave();
});

const begun = (publicationId: string, messageStart: unknown, status: string) =>
  ({ publicationId, definition, messageStart, status, instance: status === "accepted" ? { processInstanceId: `instance of ${publicationId}`, definition } : null });

test("after an accepted publication its instance can be opened, and one press more leads to a further publication under a new ID", async () => {
  const direct = (number: number) => ({ startEventId: `Start_${number}`, channel: { kind: "directMessage", messageId: `Message_${number}` } }) as const;
  const several = { ...definition, startCapabilities: { messageStarts: [direct(1), direct(2)], timerStarts: [] } } as const satisfies DeployedDefinitionVersion;
  const sent: [string, unknown, unknown][] = [];
  const opened: unknown[] = [];
  const requests = new OpenRequests(tab());
  const page = mounted(MessageStartPublicationPanel!, {
    api: { publish: async (id: string, _definition: unknown, messageStart: unknown, key: unknown) => { sent.push([id, messageStart, key]); return begun(id, messageStart, "accepted"); } },
    definition: several, requests, onOpenInstance: (instance: { processInstanceId: string }, found: boolean) => { opened.push([instance.processInstanceId, found]); },
  });
  await page.enter("businessKey", "4711");
  await page.submit();
  assert.ok(!page.drawn().some(({ onSubmit }) => onSubmit !== undefined), "no form is left that a second press could send again");
  await page.press("View instance in Operations");
  assert.deepEqual(opened, [[`instance of ${sent[0]![0]}`, false]]);
  await page.press("Publish another Message");
  assert.match(page.markup(), /name="businessKey"[^>]*value=""/u, "the next one is another order");
  assert.doesNotMatch(page.markup(), /Publication accepted/u);
  assert.equal(sent.length, 1);
  await page.enter("messageStart", "1");
  await page.submit();
  page.leave();
  assert.deepEqual(sent.map(([, messageStart, key]) => [messageStart, key]), [[direct(1), { businessKey: "4711" }], [direct(2), {}]]);
  assert.notEqual(sent[1]![0], sent[0]![0]);
  assert.equal(requests.open(OpenRequestKind.MessageStart, several).length, 0);
});

test("while the outcome of a publication is not known, a further form keeps it open and asks after it under its own ID", async () => {
  const sent: string[] = [];
  const requests = new OpenRequests(tab());
  const page = mounted(MessageStartPublicationPanel!, {
    api: { publish: async (id: string, _definition: unknown, messageStart: unknown) => { sent.push(id); return begun(id, messageStart, "indeterminate"); } }, definition, requests,
  });
  await page.enter("businessKey", "4711");
  await page.submit();
  await page.press("Publish another Message");
  assert.match(page.markup(), /no final answer for the publication sent at/u);
  assert.equal(requests.open(OpenRequestKind.MessageStart, definition).length, 1);
  await page.enter("businessKey", "4711");
  await page.submit();
  await page.press("Publish another Message");
  await page.enter("businessKey", "4712");
  await page.submit();
  page.leave();
  assert.equal(sent[1], sent[0], "the same Message and key ask after the first one");
  assert.notEqual(sent[2], sent[0]);
  assert.equal(requests.open(OpenRequestKind.MessageStart, definition).length, 2);
});

test("two presses that come before the page is drawn again send one publication", async () => {
  const sent: string[] = [];
  const page = mounted(MessageStartPublicationPanel!, {
    api: { publish: async (id: string, _definition: unknown, messageStart: unknown) => { sent.push(id); return begun(id, messageStart, "accepted"); } }, definition, requests: new OpenRequests(tab()),
  });
  const submit = page.drawn().find(({ onSubmit }) => onSubmit !== undefined)!.onSubmit!;
  submit({ preventDefault: () => undefined });
  submit({ preventDefault: () => undefined });
  await page.settle();
  page.leave();
  assert.equal(sent.length, 1);
});

test("where the names of the Messages could not be read, the panel says so and reads them again when asked", async () => {
  let tries = 0;
  const page = mounted(MessageStartPublicationPanel!, { api: {}, definition, requests: new OpenRequests(tab()), names: { reading: { error: "no answer" }, readAgain: () => { tries += 1; } } });
  assert.match(page.markup(), /role="alert">What the model calls its Messages could not be read, so only their IDs stand here: no answer</u);
  await page.press("Read the names again");
  page.leave();
  assert.equal(tries, 1);
});

test("each panel gives the notice its own first field to go on to", async () => {
  const api = { getCapabilities: async () => ({ definition, messages: [capability] }) };
  for (const [panel, field] of [[MessageStartPublicationPanel!, "publicationId"], [CorrelatedMessagePanel!, "commandId"]] as const) {
    const page = mounted(panel, { operator: { isOperator: true, askAgain: () => undefined }, api, definition, requests: new OpenRequests(tab()) });
    await page.settle();
    const afterwards = page.drawn().find((element) => element.afterwards !== undefined)!.afterwards;
    assert.equal(afterwards, page.drawn().find(({ name }) => name === field)!.ref, field);
    page.leave();
  }
});

test("a forgotten ID leaves the field, so that the further publication is a new one", async () => {
  for (const [panel, field, kind] of [[MessageStartPublicationPanel!, "businessKey", OpenRequestKind.MessageStart], [CorrelatedMessagePanel!, "messageValue", OpenRequestKind.CorrelatedMessage]] as const) {
    const sent: string[] = [];
    const requests = new OpenRequests(tab());
    const api = { getCapabilities: async () => ({ definition, messages: [capability] }), publish: async (id: string) => { sent.push(id); throw unanswered; } };
    const page = mounted(panel, { operator: { isOperator: true, askAgain: () => undefined }, api, definition, requests });
    await page.settle();
    await page.enter(field, "4711");
    await page.submit();
    // What the notice does when its button is pressed.
    requests.drop(kind, definition, sent[0]!);
    page.drawn().find((element) => element.onForgotten !== undefined)!.onForgotten!(sent[0]!);
    await page.settle();
    await page.submit();
    page.leave();
    assert.equal(sent.length, 2);
    assert.notEqual(sent[1], sent[0], kind);
  }
});

test("a business key of spaces is told, and the form goes on answering", async () => {
  const sent: string[] = [];
  const api = { publish: async (id: string) => { sent.push(id); throw unanswered; } };
  const page = mounted(MessageStartPublicationPanel!, { api, definition, requests: new OpenRequests(tab()) });
  await page.enter("businessKey", "   ");
  await page.submit();
  assert.match(page.markup(), /only spaces/u);
  assert.match(page.markup(), />Publish Message Start</u);
  await page.enter("businessKey", "4711");
  await page.submit();
  page.leave();
  assert.equal(sent.length, 1);
});

test("an answer that comes after another version was shown leaves its request for the panel that is mounted then", async () => {
  const requests = new OpenRequests(tab());
  const sent: string[] = [];
  let answer = (): void => undefined;
  const api = {
    publish: (publicationId: string) => {
      sent.push(publicationId);
      return new Promise((resolve) => {
        answer = () => { resolve({ publicationId, definition, messageStart: definition.startCapabilities.messageStarts[0], status: "accepted", instance: { processInstanceId: "I", definition } }); };
      });
    },
  };
  const openPublications = () => requests.open(OpenRequestKind.MessageStart, definition).length;
  const show = async (version: number) => {
    const panel = mounted(MessageStartPublicationPanel!, { api, definition: { ...definition, version }, requests });
    await panel.settle();
    return panel;
  };
  const first = await show(2);
  await first.enter("businessKey", "4711");
  await first.submit();
  first.leave();
  (await show(1)).leave();
  answer();
  await new Promise(setImmediate);
  assert.equal(openPublications(), 1, "nobody has seen the answer");
  const back = await show(2);
  await back.enter("businessKey", "4711");
  await back.submit();
  answer();
  await back.settle();
  back.leave();
  assert.deepEqual([sent[1], openPublications()], [sent[0], 0]);
});

test("what the page itself refuses to send is not remembered as sent", async () => {
  const requests = new OpenRequests(tab());
  let sendings = 0;
  const api = { getCapabilities: async () => ({ definition, messages: [capability] }), publish: async () => { sendings += 1; throw unanswered; } };
  for (const [panel, kind, entries] of [
    [MessageStartPublicationPanel!, OpenRequestKind.MessageStart, [["businessKey", "x".repeat(300)]]],
    [CorrelatedMessagePanel!, OpenRequestKind.CorrelatedMessage, [["commandId", "\ud800"], ["messageValue", "4711"]]],
  ] as const) {
    const page = mounted(panel, { operator: { isOperator: true, askAgain: () => undefined }, api, definition, requests });
    await page.settle();
    for (const [field, value] of entries) await page.enter(field, value);
    await page.submit();
    assert.match(page.markup(), /role="alert"/u);
    page.leave();
    assert.deepEqual([sendings, requests.open(kind, definition).length], [0, 0], kind);
  }
});

test("the notice promises a reload nothing where the browser lets the page store nothing", async () => {
  const refusing: RequestStorage = { getItem: () => null, setItem: () => { throw new Error("The quota has been exceeded."); } };
  for (const requests of [new OpenRequests(refusing), new OpenRequests()]) {
    (await requests.send(start("one"), () => "first")).unanswered();
    const markup = mounted(OpenRequestNotice!, { requests, kind: OpenRequestKind.Start, definition, afterwards: { current: null } }).markup();
    assert.match(markup, /until it is reloaded or closed/u);
    assert.doesNotMatch(markup, /over a reload/u);
  }
});

test("an ID that the person chose leaves the open request of the same values where it is", async () => {
  const requests = new OpenRequests(tab());
  (await requests.send(start("one"), () => "first")).unanswered();
  (await requests.send(start("one"), () => "unused", "chosen")).decided();
  assert.deepEqual(open(requests), ["first"]);
  assert.equal((await requests.send(start("one"), () => "second")).id, "first");
});

test("each “Forget it” names its request to a screen reader", async () => {
  const requests = new OpenRequests(tab());
  (await requests.send(start("one"), () => "first")).unanswered();
  (await requests.send(start("two"), () => "second")).unanswered();
  const forgotten: string[] = [];
  const notice = mounted(OpenRequestNotice!, { requests, kind: OpenRequestKind.Start, definition, afterwards: { current: null }, onForgotten: (id: string) => { forgotten.push(id); } });
  const buttons = () => notice.drawn().filter(({ onPress }) => onPress !== undefined);
  const described = buttons().map((button) => button["aria-describedby"]);
  assert.equal(new Set(described).size, 2);
  const paragraphs = notice.drawn().filter(({ id }) => id !== undefined).map(({ id }) => id);
  assert.ok(described.every((id) => paragraphs.includes(id)), `${described.join()} among ${paragraphs.join()}`);
  clickButton(buttons()[0]!, { detail: 1 });
  await notice.settle();
  notice.leave();
  assert.deepEqual(forgotten, ["first"]);
});

test("of two Messages under way, the one that gets no answer stays open, whatever the other is told and when", async () => {
  for (const order of [["not taken", "lost"], ["lost", "not taken"]] as const) {
    const storage = tab();
    const ends: { answer: () => void; lose: () => void }[] = [];
    const api = {
      getCapabilities: async () => ({ definition, messages: [capability] }),
      publish: (commandId: string) => new Promise((resolve, reject) => {
        ends.push({
          answer: () => { resolve({ definition, channel: capability.channel, resolution: { kind: "notTaken", commandId, code: "host.population.queueFull" } }); },
          lose: () => { reject(unanswered); },
        });
      }),
    };
    const requests = new OpenRequests(storage);
    const send = async () => {
      const panel = mounted(CorrelatedMessagePanel!, { operator: { isOperator: true, askAgain: () => undefined }, api, definition, requests });
      await panel.settle();
      await panel.enter("messageValue", "4711");
      await panel.submit();
      return panel;
    };
    (await send()).leave();
    const later = await send();
    for (const told of order) {
      if (told === "not taken") ends[0]!.answer();
      else ends[1]!.lose();
      await later.settle();
    }
    later.leave();
    assert.equal(requests.open(OpenRequestKind.CorrelatedMessage, definition).length, 1, order.join(" then "));
    assert.equal(new OpenRequests(storage).open(OpenRequestKind.CorrelatedMessage, definition).length, 1, order.join(" then "));
  }
});

test("forgetting one of two requests under the same chosen ID leaves the other", async () => {
  const requests = new OpenRequests(tab());
  (await requests.send(start("one"), () => "unused", "mine")).unanswered();
  (await requests.send(start("two"), () => "unused", "mine")).unanswered();
  const notice = mounted(OpenRequestNotice!, { requests, kind: OpenRequestKind.Start, definition, afterwards: { current: null } });
  await notice.press("Forget it: a further start is a new one");
  notice.leave();
  assert.equal(requests.open(OpenRequestKind.Start, definition).length, 1);
});

test("the second click of a pair forgets nothing, also where its button has only just come under the pointer", async () => {
  const requests = new OpenRequests(tab());
  (await requests.send(start("one"), () => "first")).unanswered();
  const notice = mounted(OpenRequestNotice!, { requests, kind: OpenRequestKind.Start, definition, afterwards: { current: null } });
  await notice.press("Forget it: a further start is a new one", 2);
  assert.equal(requests.open(OpenRequestKind.Start, definition).length, 1);
  // A key has no count of clicks.
  await notice.press("Forget it: a further start is a new one", 0);
  notice.leave();
  assert.equal(requests.open(OpenRequestKind.Start, definition).length, 0);
});

test("a “Forget it” that has only just come takes the first click at once", async () => {
  const requests = new OpenRequests(tab());
  const notice = mounted(OpenRequestNotice!, { requests, kind: OpenRequestKind.Start, definition, afterwards: { current: null } });
  await notice.settle();
  (await requests.send(start("one"), () => "first")).unanswered();
  await notice.settle();
  await notice.press("Forget it: a further start is a new one", 1, performance.now());
  notice.leave();
  assert.equal(requests.open(OpenRequestKind.Start, definition).length, 0);
});

test("a start refused twice is not told as one that may exist", async () => {
  const rejected: ProcessInstanceStartResult = { status: "rejected", definition, failure: { code: "definition-not-deployed", evidence: "not registered" } };
  for (const answer of [new DefinitionApiError(422, "invalidRequest", "The business key is not accepted."), rejected]) {
    const storage = tab();
    const api = { start: async () => { if (answer instanceof Error) throw answer; return answer; } };
    const attempts = new DefinitionStartAttempts(draw, undefined, new OpenRequests(storage));
    let earlierOpen = false;
    for (const press of [1, 2]) {
      const sent = attempts.start(api, definition, valued, undefined, () => { earlierOpen = true; });
      if (answer instanceof Error) await assert.rejects(sent, (cause: unknown) => cause === answer, `press ${press}`);
      else await sent;
      assert.deepEqual([storage.read(), earlierOpen], ["[]", false], `press ${press}`);
    }
  }
});

test("an answer that nobody saw keeps the request, also where an earlier sending is then told that nothing was done", async () => {
  const requests = new OpenRequests(tab());
  requests.show(OpenRequestKind.Start, {});
  const earlier = await requests.send(start("one"), () => "first");
  const later = await requests.send(start("one"), () => "second");
  requests.show(OpenRequestKind.Start, {});
  later.decided();
  earlier.unused();
  assert.deepEqual(open(requests), ["first"]);
});
