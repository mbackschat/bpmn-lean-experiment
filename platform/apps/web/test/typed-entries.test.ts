/** What the page knows of entries that were typed and not sent, which the browser asks about before the page goes. */
import assert from "node:assert/strict";
import { readdir, readFile } from "node:fs/promises";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

import type { ComponentType, ReactElement, ReactNode } from "react";
import { isValidElement } from "react";
import { build } from "vite";

import { mayLoseSomething, TypedEntries, typedEntries } from "../src/typed-entries.ts";
import { pageOf } from "./hook-page.ts";
import { clickButton } from "./shared-button.ts";

type Entered = { value: string; type: string; name: string; form: unknown; checked: boolean; isConnected: boolean; closest: (asked: string) => unknown };

/** A page with its fields, which tells of the focus and of an entry as a browser does: on the way down to the field, whatever draws it. */
function browserPage() {
  const heard = new Map<string, (event: object) => void>();
  const entries = new TypedEntries();
  entries.listen({ addEventListener: (type: string, listener: (event: object) => void, isCapture: boolean) => { assert.ok(isCapture); heard.set(type, listener); } } as never);
  /** A region of the page that holds its fields, as a form does. */
  const region = () => {
    const held = new Set<unknown>();
    const around = { contains: (field: unknown) => held.has(field), get elements() { return [...held]; } };
    const field = (value: string, { type = "text", name = "", checked = false, onlyShows = false } = {}) => {
      const made: Entered = { value, type, name, form: around, checked, isConnected: true, closest: (asked) => asked === "[data-only-shows]" ? (onlyShows ? {} : null) : around };
      held.add(made);
      return made;
    };
    return { field };
  };
  const focus = (field: Entered): void => { heard.get("focusin")!({ target: field }); };
  const type = (field: Entered, value: string): void => {
    field.value = value;
    heard.get("input")!({ target: field });
  };
  const choose = (field: Entered, checked = true): void => {
    field.checked = checked;
    heard.get("input")!({ target: field });
  };
  return { entries, region, focus, type, choose };
}

test("something typed is open from the first letter until the field holds again what it held, or is gone", () => {
  const { entries, region, focus, type, choose } = browserPage();
  const { field } = region();
  const name = field("Anna");
  focus(name);
  assert.equal(entries.isOpen(), false, "looking into a field enters nothing");
  type(name, "Annas");
  assert.equal(entries.isOpen(), true);
  focus(name);
  type(name, "Anna");
  assert.equal(entries.isOpen(), false);
  type(name, "");
  assert.equal(entries.isOpen(), true, "what was taken away is an entry as well");
  name.isConnected = false;
  assert.equal(entries.isOpen(), false);

  const isUrgent = field("on", { type: "checkbox" });
  focus(isUrgent);
  choose(isUrgent);
  assert.equal(entries.isOpen(), true);
  choose(isUrgent, false);
  assert.equal(entries.isOpen(), false);

  type(field("filled in by the browser, which gives no focus"), "a@example.org");
  assert.equal(entries.isOpen(), true);
});

test("of fields that choose one value between them counts what they hold together, however the choice moved", () => {
  const { entries, region, focus, choose } = browserPage();
  const form = region();
  const [yes, no] = [form.field("true", { type: "radio", name: "approved", checked: true }), form.field("false", { type: "radio", name: "approved" })];
  const other = form.field("true", { type: "radio", name: "urgent", checked: true });
  const pick = (chosen: Entered, left: Entered): void => {
    focus(chosen);
    left.checked = false;
    choose(chosen);
  };
  pick(no, yes);
  assert.equal(entries.isOpen(), true);
  pick(yes, no);
  assert.equal(entries.isOpen(), false, "set back to what it was");

  // The library moves a choice by the arrow keys without an entry that the browser would tell of.
  focus(yes);
  focus(no);
  [yes.checked, no.checked] = [false, true];
  assert.equal(entries.isOpen(), true);
  entries.sending(yes as never)();
  assert.equal(entries.isOpen(), false);
  focus(other);
  assert.equal(entries.isOpen(), false);

  const shows = region().field("open", { type: "radio", name: "state", onlyShows: true });
  focus(shows);
  choose(shows);
  assert.equal(entries.isOpen(), false);
});

test("a field that only chooses what the page shows holds no entry", () => {
  const { entries, region, type } = browserPage();
  type(region().field("", { onlyShows: true }), "invoice");
  assert.equal(entries.isOpen(), false);
});

test("what was sent is open no more, but what was typed since, or in another form, is", () => {
  const { entries, region, focus, type } = browserPage();
  const start = region();
  const [key, id] = [start.field(""), start.field("drawn-1")];
  for (const field of [key, id]) {
    focus(field);
    type(field, "4711");
  }
  const sent = entries.sending(key as never);
  // The page puts a new identity into the field, which nobody typed.
  id.value = "drawn-2";
  sent();
  assert.equal(entries.isOpen(), false);

  type(key, "4712");
  assert.equal(entries.isOpen(), true);
  type(key, "4711");
  assert.equal(entries.isOpen(), false, "the same as was sent");
  type(key, "4712");
  const second = entries.sending(key as never);
  type(key, "4713");
  second();
  assert.equal(entries.isOpen(), true, "typed while the form was on its way");
  entries.sending(key as never)();
  assert.equal(entries.isOpen(), false);

  type(region().field(""), "in another form");
  entries.sending(key as never)();
  assert.equal(entries.isOpen(), true);
  entries.sending(null)();
  assert.equal(entries.isOpen(), true);
});

test("the browser asks before the page goes while an action is unresolved or something typed is open", (t) => {
  assert.equal(mayLoseSomething({}), false);
  assert.equal(mayLoseSomething({ work: "task" }), true);
  t.mock.method(typedEntries, "isOpen", () => true);
  assert.equal(mayLoseSomething({}), true);
});

const dependencies = ["react/jsx-runtime", "react", "@bpmn-lean/platform-ui-kit", "@bpmn-lean/platform-contracts"] as const;
const isOwner = (id: string): boolean => id.endsWith("/typed-entries.ts");

/** A panel of the page in front of the same `typedEntries` as this test. */
async function panelOf(source: string, name: string): Promise<ComponentType<object>> {
  const built = await build({
    configFile: false, logLevel: "silent",
    build: {
      minify: false, write: false, target: "esnext", ssr: fileURLToPath(new URL(source, import.meta.url)),
      rollupOptions: { external: (id) => isOwner(id) || dependencies.includes(id as typeof dependencies[number]) },
    },
  });
  if (Array.isArray(built) || !("output" in built)) throw new Error("Unexpected panel test bundle.");
  const chunk = built.output.find((entry) => entry.type === "chunk" && entry.isEntry);
  if (chunk === undefined || chunk.type !== "chunk") throw new Error("The panel test bundle is missing.");
  let runnable = chunk.code.replaceAll(/["'][^"'\n]*\/typed-entries\.ts["']/gu, JSON.stringify(import.meta.resolve("../src/typed-entries.ts")));
  for (const dependency of dependencies) for (const quote of ["'", '"']) {
    runnable = runnable.replaceAll(`${quote}${dependency}${quote}`, JSON.stringify(import.meta.resolve(dependency)));
  }
  return (await import(`data:text/javascript;base64,${Buffer.from(runnable).toString("base64")}`) as Readonly<Record<string, ComponentType<object>>>)[name]!;
}

type Drawn = Readonly<{ children?: ReactNode; name?: string; onChange?: (event: object) => void; onSubmit?: (event: object) => void; onPress?: () => void }>;
const elementsOf = (node: ReactNode): readonly Drawn[] => Array.isArray(node) ? node.flatMap(elementsOf)
  : isValidElement<Drawn>(node) ? [node.props, ...elementsOf(node.props.children)] : [];

test("a form that stays after it was sent tells that it was, and only once an answer says so", async (t) => {
  const source = { kind: "bpmnSource", id: "a.bpmn", sha256: "a".repeat(64), byteLength: 1, declaredEncoding: null, decodedAs: "UTF-8" };
  const definition = { processId: "Order", version: 2, semanticProfile: "profile", sourceOverlay: null, source, startCapabilities: { messageStarts: [], timerStarts: [{ startEventId: "S", durationMs: 1 }] } };
  const capability = { catches: [{ elementId: "Catch" }], channel: { kind: "operationMessage", interfaceId: "I", interfaceOperationId: "receive", messageId: "M" }, correlationKeyId: "K" };
  const { OpenRequests } = await import("../src/open-requests.ts");
  const { DefinitionStartAttempts } = await import("../src/definition-start-attempt.ts");
  let [asked, sent] = [0, 0];
  t.mock.method(typedEntries, "sending", () => { asked += 1; return () => { sent += 1; }; });
  let isAway = true;
  const unless = <Answer>(answer: Answer) => async (): Promise<Answer> => {
    if (isAway) throw new TypeError("network unavailable");
    return answer;
  };
  const submit = (page: ReactNode): void => { elementsOf(page).find(({ onSubmit }) => onSubmit !== undefined)!.onSubmit!({ preventDefault: () => undefined, currentTarget: null }); };
  const forms = [{
    panel: await panelOf("../src/definition-start-panel.tsx", "DefinitionStartPanel"),
    own: { definition, attempts: new DefinitionStartAttempts(() => "start-1", async () => undefined), api: { start: unless({ status: "started", contentCompared: true, instance: { processInstanceId: "I", definition } }) } },
    send: (page: ReactNode) => { clickButton(elementsOf(page).find(({ onPress }) => onPress !== undefined)!, { detail: 1 }); },
  }, {
    panel: await panelOf("../src/correlated-message-panel.tsx", "CorrelatedMessagePanel"),
    own: { definition, operator: { isOperator: true, askAgain: () => undefined }, requests: new OpenRequests(), api: {
      getCapabilities: async () => ({ definition, messages: [capability] }),
      publish: unless({ resolution: { kind: "semantic", result: { kind: "rejected" } } }),
    } },
    send: async (page: ReactNode) => {
      elementsOf(page).find(({ name }) => name === "messageValue")!.onChange!({ currentTarget: { value: "Order-1" } });
    },
    then: submit,
  }, {
    panel: await panelOf("../src/definition-schedule-panel.tsx", "DefinitionSchedulePanel"),
    own: { definition, operator: { isOperator: true, askAgain: () => undefined }, api: {
      list: async () => ({ definition, schedules: [] }), occurrences: async () => ({ occurrences: [{ dueAt: "2027-01-02T00:00:00.000Z" }] }),
      create: async (_definition: unknown, scheduleId: string) => await unless({ scheduleId, status: "scheduled", dueAt: "2027-01-02T00:00:00.000Z", timerStart: { startEventId: "S" } })(),
    } },
    send: submit,
  }] as const;
  for (const form of forms) {
    const page = pageOf(() => (form.panel as unknown as (props: object) => ReactElement)(form.own));
    await page.settle();
    for (const [away, expected] of [[true, [1, 0]], [false, [1, 1]]] as const) {
      [asked, sent] = [0, 0];
      isAway = away;
      await form.send(page.result);
      await page.settle();
      if ("then" in form) form.then(page.result);
      await page.settle();
      assert.deepEqual([asked, sent], expected, `${form.panel.name}, ${away ? "without" : "with"} an answer`);
    }
    page.leave();
  }
});

/** Where the page says of fields that they only choose what it shows, by file. Whatever a person enters anywhere else is asked about. */
const onlyShowing = {
  "action-history-panel.tsx": 1, "definition-workspace.tsx": 1, "find-entries.tsx": 1, "incident-audit-panel.tsx": 1,
  "process-instance-search-panel.tsx": 1, "process-metrics-workspace.tsx": 1, "process-showcase-panel.tsx": 1,
};
/** The parts of the library that take no entry, or take it in a field of the browser, which so tells of each. */
const libraryParts: ReadonlySet<string> = new Set(["Button", "Checkbox", "CheckboxGroup", "Dialog", "Disclosure", "Modal", "RadioGroup", "Table", "Tabs", "TextField"]);

/** What in one source file could take an entry that the page never hears of. */
const unheardEntries = (source: string): readonly string[] => [
  ...[...source.matchAll(/from "(?:react-aria-components(?:\/([A-Za-z]+))?|react-aria[^"]*|react-stately[^"]*|@react-(?:aria|stately)[^"]*)"/gu)].filter(([, part]) => !libraryParts.has(part ?? "")).map(([all]) => all),
  ...[...source.matchAll(/contentEditable|designMode|attachShadow/gu)].map(([all]) => all),
];

test("every entry on the page is heard of, but for the fields that are named here", async () => {
  const exempt: Record<string, number> = {};
  const unheard: string[] = [];
  for (const root of ["../src/", "../../../ui-kit/src/"]) {
    const folder = fileURLToPath(new URL(root, import.meta.url));
    const names = (await readdir(folder, { recursive: true })).filter((name) => /\.tsx?$/u.test(name));
    assert.ok(names.length > 5, `${root} holds the sources`);
    for (const name of names) {
      const source = await readFile(`${folder}${name}`, "utf8");
      const marks = source.match(/<\w[^>]*\sdata-only-shows\b/gu)?.length ?? 0;
      if (marks > 0) exempt[name] = marks;
      unheard.push(...unheardEntries(source).map((found) => `${name}: ${found}`));
    }
  }
  assert.deepEqual([exempt, unheard], [onlyShowing, []]);
  assert.deepEqual(unheardEntries('import { Select } from "react-aria-components/Select";\n<div contentEditable />'), ['from "react-aria-components/Select"', "contentEditable"]);
  assert.match(await readFile(fileURLToPath(new URL("../src/main.tsx", import.meta.url)), "utf8"), /^typedEntries\.listen\(document\);$/mu);
  assert.match(await readFile(fileURLToPath(new URL("../src/app.tsx", import.meta.url)), "utf8"), /enableBeforeUnload: \(\) => !document\.body\.hidden && mayLoseSomething\(retainedRef\.current\)/u);
});
