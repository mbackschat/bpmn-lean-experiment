import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { fileURLToPath } from "node:url";
import test from "node:test";

import { createElement } from "react";
import type { ComponentType, ReactElement } from "react";
import { renderToStaticMarkup } from "react-dom/server";
import { build } from "vite";

import {
  CompletionRefusalReason,
  DefinitionCorrelatedMessageResolutionKind,
  DefinitionCorrelatedMessageSemanticOutcomeKind,
} from "@bpmn-lean/platform-contracts";
import type {
  DefinitionCorrelatedMessagePublication,
  PublicCorrelatedMessageCapability,
} from "@bpmn-lean/platform-contracts";

import { OpenRequests } from "../src/open-requests.ts";
import { pageOf } from "./hook-page.ts";

const dependencies = [
  "react/jsx-runtime",
  "react",
  "@bpmn-lean/platform-contracts",
  "@bpmn-lean/platform-ui-kit",
] as const;
const built = await build({
  configFile: false,
  logLevel: "silent",
  build: {
    minify: false,
    ssr: fileURLToPath(new URL(
      "../src/correlated-message-panel.tsx",
      import.meta.url,
    )),
    target: "esnext",
    write: false,
    rollupOptions: {
      external: (id) => dependencies.includes(
        id as typeof dependencies[number],
      ),
    },
  },
});
if (Array.isArray(built) || !("output" in built)) {
  throw new Error("Unexpected correlated Message panel build result.");
}
const chunk = built.output.find((entry) => entry.type === "chunk" && entry.isEntry);
if (chunk === undefined || chunk.type !== "chunk") {
  throw new Error("Correlated Message panel test bundle is missing.");
}
let runnable = chunk.code;
for (const dependency of dependencies) {
  runnable = runnable.replaceAll(
    `'${dependency}'`,
    JSON.stringify(import.meta.resolve(dependency)),
  );
  runnable = runnable.replaceAll(
    `"${dependency}"`,
    JSON.stringify(import.meta.resolve(dependency)),
  );
}
const panelModule = await import(
  `data:text/javascript;base64,${Buffer.from(runnable).toString("base64")}`
) as Readonly<{
  CorrelatedMessagePanel: ComponentType<object>;
  CorrelatedMessagePublicationResult: ComponentType<Readonly<{
    publication: DefinitionCorrelatedMessagePublication;
  }>>;
  CorrelatedMessageCapability: ComponentType<Readonly<{ capability: PublicCorrelatedMessageCapability; selected: boolean }>>;
  CorrelatedMessageFailureNotice: ComponentType<Readonly<{
    failure: Readonly<{ kind: "unavailable" | "error"; message: string }>;
  }>>;
}>;
const { CorrelatedMessagePanel, CorrelatedMessageCapability, CorrelatedMessageFailureNotice, CorrelatedMessagePublicationResult } = panelModule;

const base = {
  definition: {
    processId: "CorrelatedSettlement",
    version: 2,
    source: {
      kind: "bpmnSource",
      id: "correlated-settlement.bpmn",
      sha256: "a".repeat(64),
      byteLength: 4096,
      declaredEncoding: "UTF-8",
      decodedAs: "UTF-8",
    },
    semanticProfile: "bpmn-2.0.2-bpmn-lean-message-key-correlation-v1",
    sourceOverlay: null,
    startCapabilities: { messageStarts: [], timerStarts: [] },
  },
  correlatedMessage: {
    catches: [{ elementId: "Catch_Settlement" }],
    channel: {
      kind: "operationMessage",
      interfaceId: "SettlementInterface",
      interfaceOperationId: "receiveSettlement",
      messageId: "SettlementReceived",
    },
    correlationKeyId: "SettlementCorrelationKey",
  },
} as const;

test("one element ID in two called processes is two places, each with its process", () => {
  const calledProcess = (processId: string, version: number) => ({ processId, version, sourceSha256: "b".repeat(64) });
  const html = renderToStaticMarkup(createElement(CorrelatedMessageCapability, { selected: true, capability: { ...base.correlatedMessage, catches: [
    { elementId: "Wait" }, { elementId: "Wait", calledProcess: calledProcess("Payment", 1) }, { elementId: "Wait", calledProcess: calledProcess("Payment", 2) },
  ] } }));
  assert.match(html, /<dd><span><code>Wait<\/code><\/span><span>, <code>Wait<\/code> in called Process <code>Payment<\/code>, version 1<\/span><span>, <code>Wait<\/code> in called Process <code>Payment<\/code>, version 2<\/span><\/dd>/u);
});

test("a Message that several waits would take says that the page cannot choose, and what is left to do", () => {
  const html = renderToStaticMarkup(createElement(CorrelatedMessagePublicationResult,
    { publication: semantic({ kind: DefinitionCorrelatedMessageSemanticOutcomeKind.RejectedAmbiguous }) }));
  assert.match(html, /More than one step waits for this value, in one instance or in several, and this page cannot choose between them\./u);
  assert.match(html, /Once only one of them still waits, send it again with “New command”/u);
  assert.match(html, /A program can add the business key of the instance through the engine&#x27;s API, where the instances have different ones\./u);
});

test("renders unique, zero, and ambiguous outcomes as distinct user-visible states", () => {
  const cases = [
    {
      publication: semantic({
        kind: DefinitionCorrelatedMessageSemanticOutcomeKind.Committed,
        target: { processInstanceId: "semantic-instance-42" },
      }),
      expected: /Delivered to one matching Process/u,
    },
    {
      publication: semantic({
        kind: DefinitionCorrelatedMessageSemanticOutcomeKind.RejectedNoMatch,
      }),
      expected: /No matching subscription.*Once an instance waits for it, send the Message with “New command”: the same command gets this answer again\./u,
    },
    {
      publication: semantic({
        kind: DefinitionCorrelatedMessageSemanticOutcomeKind.RejectedAmbiguous,
      }),
      expected: /Multiple matching subscriptions/u,
    },
  ];

  for (const { publication, expected } of cases) {
    const html = renderToStaticMarkup(createElement(
      CorrelatedMessagePublicationResult,
      { publication },
    ));
    assert.match(html, expected);
    assert.match(html, /command\/42/u);
    assert.doesNotMatch(html, /subscriptionId|workflowId|runId/u);
  }
});

const told = (resolution: DefinitionCorrelatedMessagePublication["resolution"]): string =>
  renderToStaticMarkup(createElement(CorrelatedMessagePublicationResult, { publication: { ...base, resolution } })).replaceAll("<!-- -->", "").replaceAll("&#x27;", "'");
const outcome = (value: Parameters<typeof semantic>[0]): string => told(semantic(value).resolution);
const target = { processInstanceId: "semantic-instance-42" };
const { Refused, RejectedInstanceFull, RejectedNoLongerWaiting, RejectedKeyUnreadable } = DefinitionCorrelatedMessageSemanticOutcomeKind;

test("a Message that the engine refused says that nothing changed, why, and that repeating the command does not help", () => {
  const reasons = {
    [CompletionRefusalReason.ValueTooLarge]: /longer than the engine stores/u,
    [CompletionRefusalReason.ResultNotStorable]: /computes something from the instance's data that the engine cannot compute or store/u,
    [CompletionRefusalReason.TooMuchData]: /hold or pass on more data at once than the engine can take/u,
    [CompletionRefusalReason.TooMuchForScript]: /leads to a Script that names more text/u,
    [CompletionRefusalReason.TooManySteps]: /run more steps at once than the engine can take/u,
    [CompletionRefusalReason.TooManyTimers]: /wait for more Timers at once than the engine can keep\. .*once other waiting steps of the instance are over/u,
    [CompletionRefusalReason.KeyMissing]: /finds it by a value, such as an order number, and that value is missing\. Tell whoever maintains the process model that the model has to set this value/u,
    [CompletionRefusalReason.KeyEmpty]: /and that value is empty\./u,
    [CompletionRefusalReason.KeyNotText]: /and that value is not a text, but for example a number\./u,
  };
  for (const [reason, why] of Object.entries(reasons)) {
    const html = outcome({ kind: Refused, target, refusal: { outcome: "unsupported", code: "engine.code", reason: reason as keyof typeof reasons } });
    assert.match(html, /Refused by the engine/u);
    assert.match(html, /No Process changed, and Process instance <code>semantic-instance-42<\/code> still waits\./u);
    assert.match(html, why);
    assert.match(html, /gives the same answer.*“New command”/u);
    assert.match(html, /<code>engine\.code<\/code>/u);
    assert.doesNotMatch(html, /indeterminate/iu);
  }
  for (const [verdict, why] of [["rolledBack", /a later step fails/u], ["semanticFailure", /a later step fails/u], ["unsupported", /cannot carry out/u], ["rejected", /gives no further reason/u]] as const) {
    assert.match(outcome({ kind: Refused, target, refusal: { outcome: verdict, code: null } }), why);
  }
  const silent = outcome({ kind: Refused, target: null, refusal: { outcome: "rejected", code: "host.population.receiverUnanswered" } });
  assert.match(silent, /No Process changed\. An instance of this version did not answer, so nobody can tell who waits for the Message\. Tell whoever runs the platform: shortly after the refusal the Incidents page names the instance\. If it no longer does, send the Message once more and look there again\..*“New command”/u);
  assert.doesNotMatch(silent, /no further reason/u);
  const before = outcome({ kind: Refused, target: null, refusal: { outcome: "rejected", code: "engine.code" } });
  assert.match(before, /No Process changed\./u);
  assert.doesNotMatch(before, /still waits/u);
});

test("an instance that went on or is full, a key without a value and a busy engine each say what is left to do", () => {
  assert.match(outcome({ kind: RejectedNoLongerWaiting, target }), /No Process changed\. Process instance <code>semantic-instance-42<\/code> went on or ended before the Message reached it.*“New command”/u);
  assert.match(outcome({ kind: RejectedInstanceFull, target }),
    /No Process changed, and Process instance <code>semantic-instance-42<\/code> still waits for the Message\. .*If it waits for a service too, it takes more once that service has answered.*If it waits for no service, it takes more a moment later\..*“New command”.*Cancel Process/u);
  const unreadable = outcome({ kind: RejectedKeyUnreadable, target: null });
  assert.match(unreadable, /An instance of this version waits for this Message and has no text to compare the value with/u);
  assert.match(unreadable, /Which instance it is could not be found out\./u);
  const named = outcome({ kind: RejectedKeyUnreadable, target });
  assert.match(named, /Process instance <code>semantic-instance-42<\/code> waits for this Message and has no text to compare the value with/u);
  assert.match(named, /no instance of this version gets it.*“New command”/u);
  assert.doesNotMatch(named, /could not be found out/u);
  assert.match(unreadable, /no instance of this version gets it.*“New command”/u);
  const { NotTaken, NotAccepted, Held, Indeterminate } = DefinitionCorrelatedMessageResolutionKind;
  const commandId = "command/42";
  const busy = told({ kind: NotTaken, commandId, code: "host.population.queueFull" });
  assert.match(busy, /No Process changed\. The engine did not take the Message at that moment\. Send it again after a while, with the same command ID and Message value\./u);
  const notAccepted = told({ kind: NotAccepted, commandId, code: "definition-not-deployed" });
  assert.match(notAccepted, /tell whoever runs the platform.*<code>definition-not-deployed<\/code>/u);
  const held = told({ kind: Held, commandId, code: "host.population.actionFailed" });
  assert.match(held, /The engine took the Message and stands still.*tell whoever runs the platform.*<code>host\.population\.actionFailed<\/code>.*same command ID and Message value.*does not deliver it twice/u);
  assert.doesNotMatch(held, /changed nothing|No Process changed|by itself/u);
  const slow = told({ kind: Held, commandId, code: "host.population.receiverUnanswered" });
  assert.match(slow, /more than 15 minutes.*may go on by itself.*same command ID and Message value.*does not deliver it twice.*still this one after some minutes, tell whoever runs the platform.*<code>host\.population\.receiverUnanswered<\/code>/u);
  assert.doesNotMatch(slow, /stands still|does not change that|changed nothing|No Process changed/u);
  assert.match(told({ kind: Indeterminate, commandId }), /Delivery indeterminate.*Nobody knows whether the Message was delivered\. Send it again with the same command ID and Message value/u);
  for (const html of [busy, notAccepted]) assert.doesNotMatch(html, /indeterminate|does not serve/iu);
});

test("sending again takes the result of the sending before away, also where no answer comes back", async () => {
  type Node = ReactElement<{ children?: unknown; onSubmit?: (event: object) => void }>;
  const formOf = (node: unknown): Node | undefined => Array.isArray(node) ? node.map(formOf).find((found) => found !== undefined)
    : typeof node !== "object" || node === null || !("props" in node) ? undefined
    : (node as Node).type === "form" ? node as Node : formOf((node as Node).props.children);
  const answers = [async () => semantic({ kind: DefinitionCorrelatedMessageSemanticOutcomeKind.Committed, target }), async () => { throw new Error("No answer came back."); }];
  const definition = base.definition;
  const api = { getCapabilities: async () => ({ definition, messages: [base.correlatedMessage] }), publish: () => answers.shift()!() };
  const requests = new OpenRequests();
  const page = pageOf(() => (CorrelatedMessagePanel as (own: object) => Node)({ api, definition, requests, operator: { isOperator: true, askAgain: () => undefined } }));
  const told = () => renderToStaticMarkup(page.result);
  const send = async () => {
    formOf(page.result)!.props.onSubmit!({ preventDefault: () => undefined });
    await page.settle();
  };
  await page.settle();
  // The form sends no Message without a value.
  type Field = ReactElement<{ name?: string; children?: unknown; onChange?: (event: object) => void }>;
  const fieldOf = (node: unknown): Field | undefined => Array.isArray(node) ? node.map(fieldOf).find((found) => found !== undefined)
    : typeof node !== "object" || node === null || !("props" in node) ? undefined
    : (node as Field).props.name === "messageValue" ? node as Field : fieldOf((node as Field).props.children);
  fieldOf(page.result)!.props.onChange!({ currentTarget: { value: "4711" } });
  await page.settle();
  await send();
  assert.match(told(), /Delivered to one matching Process/u);
  await send();
  assert.match(told(), /No answer came back\./u);
  assert.doesNotMatch(told(), /Delivered to one matching Process/u);
  page.leave();
});

test("whoever is not in the operations group reads for which Messages the version waits, and who can send one", async () => {
  let isOperator: boolean | null = false;
  let asked = 0;
  const api = { getCapabilities: async () => ({ definition: base.definition, messages: [base.correlatedMessage] }) };
  const page = pageOf(() => (CorrelatedMessagePanel as (own: object) => ReactElement)({ api, definition: base.definition, requests: new OpenRequests(), operator: { isOperator, askAgain: () => { asked += 1; } } }));
  await page.settle();
  const others = renderToStaticMarkup(page.result);
  assert.match(others, /Awaited at/u);
  assert.match(others, /Only members of the operations group can send a Message to a waiting instance\. Ask one of them, or ask whoever runs the platform to add you to the group\./u);
  assert.doesNotMatch(others, /<form|Publish correlated Message/u);
  isOperator = true;
  page.draw();
  assert.match(renderToStaticMarkup(page.result), /<form.*Publish correlated Message/su);
  assert.equal(asked, 0);
  page.leave();
});

test("the instance that waits without a key is opened from the answer", () => {
  const opened: unknown[] = [];
  const publication = semantic({ kind: RejectedKeyUnreadable, target });
  const element = (CorrelatedMessagePublicationResult as (own: object) => ReactElement<{ children: unknown }>)({ publication, onOpenInstance: (...given: unknown[]) => opened.push(given) });
  const button = (element.props.children as readonly unknown[]).find((child) => typeof child === "object" && child !== null && "props" in child && "onPress" in (child as ReactElement<object>).props) as ReactElement<{ onPress: () => void }>;
  button.props.onPress();
  assert.deepEqual(opened, [[{ processInstanceId: "semantic-instance-42", definition: base.definition }, false]]);
});

test("shows correlation unavailability as a status distinct from a failed request", () => {
  const unavailable = renderToStaticMarkup(createElement(CorrelatedMessageFailureNotice, {
    failure: { kind: "unavailable", message: "Message correlation is unavailable." },
  }));
  const failed = renderToStaticMarkup(createElement(CorrelatedMessageFailureNotice, {
    failure: { kind: "error", message: "public conflict" },
  }));

  assert.match(unavailable, /role="status"/u);
  assert.match(unavailable, /Message correlation unavailable/u);
  assert.match(unavailable, /Message correlation is unavailable\./u);
  assert.doesNotMatch(unavailable, /role="alert"/u);
  assert.match(failed, /role="alert"/u);
  assert.doesNotMatch(failed, /Message correlation unavailable/u);
});

test("places correlated Message publication in the exact-definition Triggers workspace", async () => {
  const source = await readFile(
    new URL("../src/definition-workspace.tsx", import.meta.url),
    "utf8",
  );
  assert.match(source, /<InlineDisclosure title="Triggers"[\s\S]*<CorrelatedMessagePanel/u);
  assert.match(source, /api=\{correlatedMessageApi\}/u);
});

function semantic(
  outcome: Extract<
    DefinitionCorrelatedMessagePublication["resolution"],
    { kind: "semantic" }
  >["outcome"],
): DefinitionCorrelatedMessagePublication {
  return {
    ...base,
    resolution: {
      kind: DefinitionCorrelatedMessageResolutionKind.Semantic,
      commandId: "command/42",
      ingressOrdinal: 7,
      outcome,
    },
  };
}
