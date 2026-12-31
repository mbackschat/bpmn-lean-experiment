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
import type { RequestStorage } from "../src/open-requests.ts";
import { pageOf } from "./hook-page.ts";

const dependencies = ["react/jsx-runtime", "react", "@bpmn-lean/platform-ui-kit", "@bpmn-lean/platform-contracts"] as const;

async function bundled(source: string): Promise<Record<string, ComponentType<object>>> {
  const built = await build({
    configFile: false, logLevel: "silent",
    build: {
      minify: false, write: false, target: "esnext",
      ssr: fileURLToPath(new URL(source, import.meta.url)),
      rollupOptions: { external: (id) => dependencies.includes(id as typeof dependencies[number]) },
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

const { MessageStartPublicationPanel } = await bundled("../src/message-start-publication-panel.tsx");
const { CorrelatedMessagePanel } = await bundled("../src/correlated-message-panel.tsx");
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
  assert.equal((await requests.send(start("one"), () => "second")).id, "second");
  (await requests.send(start("one"), draw)).answered();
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

type Drawn = Readonly<{ children?: ReactNode; name?: string; onChange?: (event: object) => void; onPress?: () => void; onSubmit?: (event: object) => void; type?: unknown; tabIndex?: number; ref?: { current: unknown }; afterwards?: unknown }>;

function elementsOf(node: ReactNode): readonly Drawn[] {
  if (Array.isArray(node)) return node.flatMap(elementsOf);
  return isValidElement<Drawn>(node) ? [node.props, ...elementsOf(node.props.children)] : [];
}

/** One load of a panel, or one mounting of it after another version was shown, over `requests`. */
function mounted(panel: ComponentType<object>, own: object) {
  const page = pageOf(() => (panel as (props: object) => ReactElement)(own));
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
      await new Promise((resolve) => { setTimeout(resolve, 20); });
      await page.settle();
    },
    press: async (label: string) => {
      elementsOf(page.result).find(({ children, onPress }) => onPress !== undefined && children === label)!.onPress!();
      await page.settle();
    },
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
  assert.match(mounted(MessageStartPublicationPanel!, { api, definition, requests }).markup(), /A publication sent at .+ got no answer/u);
  await publish("4712");
  answer = "accepted";
  await publish("4711");
  await publish("4711");
  assert.deepEqual([sent[1], sent[3]], [sent[0], sent[0]]);
  assert.notEqual(sent[2], sent[0], "another business key is another publication");
  assert.notEqual(sent[4], sent[0], "an accepted one is over");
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

const capability = { catches: [{ elementId: "Catch" }], channel: { kind: "operationMessage", interfaceId: "I", interfaceOperationId: "receive", messageId: "M" }, correlationKeyId: "K" } as const;

test("a Message to waiting instances without an answer goes under its command ID again after a reload, unless a new command is asked for", async () => {
  const storage = tab();
  const sent: string[] = [];
  const api = { getCapabilities: async () => ({ definition, messages: [capability] }), publish: async (commandId: string) => { sent.push(commandId); throw unanswered; } };
  const publish = async (value: string, newCommand = false) => {
    const panel = mounted(CorrelatedMessagePanel!, { api, definition, requests: new OpenRequests(storage) });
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

test("an ID that the person chose is chosen for one sending: the next values get one by the same rules as ever", async () => {
  const sent: string[] = [];
  const api = { getCapabilities: async () => ({ definition, messages: [capability] }), publish: async (commandId: string) => { sent.push(commandId); throw unanswered; } };
  const panel = mounted(CorrelatedMessagePanel!, { api, definition, requests: new OpenRequests(tab()) });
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
  assert.match(markup, /Enter the same values and start again: that asks what became of it and gives no second instance\./u);
  assert.match(markup, /another tab or browser/u);
  await notice.press("Forget it: a further start is a new one");
  assert.deepEqual([notice.markup(), storage.read(), (await requests.send(start("one"), () => "second")).id], ["", "[]", "second"]);
  notice.leave();
  assert.equal(renderToStaticMarkup(createElement(OpenRequestNotice!, { requests: new OpenRequests(), kind: OpenRequestKind.Start, definition } as object)), "");
});

test("a double click on “Forget it” forgets one open request, and the focus goes on to what is left", async () => {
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
  await notice.press(forget);
  assert.equal(openStarts(), 1, "the second click lands on the next request's button");
  assert.match(notice.markup(), /So that a double click forgets one only/u);
  await notice.press("Forget another");
  await notice.press(forget);
  assert.deepEqual([openStarts(), focused.at(-1)], [0, "form"]);
  (await requests.send(start("three"), () => "third")).unanswered();
  await notice.settle();
  await notice.press(forget);
  assert.equal(openStarts(), 0, "a notice that had gone answers its first press again");
  notice.leave();
});

test("each panel gives the notice its own first field to go on to", async () => {
  const api = { getCapabilities: async () => ({ definition, messages: [capability] }) };
  for (const [panel, field] of [[MessageStartPublicationPanel!, "publicationId"], [CorrelatedMessagePanel!, "commandId"]] as const) {
    const page = mounted(panel, { api, definition, requests: new OpenRequests(tab()) });
    await page.settle();
    const afterwards = page.drawn().find((element) => element.afterwards !== undefined)!.afterwards;
    assert.equal(afterwards, page.drawn().find(({ name }) => name === field)!.ref, field);
    page.leave();
  }
});
