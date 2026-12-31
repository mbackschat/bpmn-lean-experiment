import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { test } from "node:test";

import { createElement } from "react";
import type { ComponentType, ReactElement } from "react";
import { renderToStaticMarkup } from "react-dom/server";
import { transformWithEsbuild } from "vite";

import { pageOf } from "./hook-page.ts";

const source = (await readFile(new URL("../src/called-diagram.tsx", import.meta.url), "utf8")).replace(
  'import { DefinitionDiagram } from "./definition-diagram.tsx";',
  "function DefinitionDiagram({ definition, highlight }) { return `The diagram of ${definition.processId}, version ${definition.version} with ${highlight.elementId}`; }",
);
const { code } = await transformWithEsbuild(source, "called-diagram.tsx", { format: "esm", jsx: "automatic", loader: "tsx" });
const runnable = ["react/jsx-runtime", "react", "@bpmn-lean/platform-ui-kit"].reduce((text, name) => text.replaceAll(`"${name}"`, JSON.stringify(import.meta.resolve(name))), code)
  .replace('"./page-part.ts"', JSON.stringify(new URL("../src/page-part.ts", import.meta.url).href));
const { CalledDiagram } = await import(`data:text/javascript;base64,${Buffer.from(runnable).toString("base64")}`) as Readonly<{ CalledDiagram: ComponentType<object> }>;

const called = { processId: "Payment", version: 4, sourceSha256: "a".repeat(64) };
const file = (processId: string, version: number) => ({ processId, version, source: { sha256: called.sourceSha256 } });

test("the step is shown in the diagram of the called file alone, and in words where that file is not here or cannot be read", async () => {
  const asked: unknown[] = [];
  let answer: () => Promise<unknown> = async () => file("Payment", 4);
  const api = { getCalledDefinition: async (...question: unknown[]) => { asked.push(question); return await answer(); } };
  const props = { api, hosting: { processId: "Order", version: 1 }, called, highlight: { elementId: "Send", markerKind: "incident" } };
  const keyed = (own: object) => (CalledDiagram as (own: object) => ReactElement<object>)(own);
  const { type, key, props: given } = keyed(props);
  const open = () => pageOf(() => (type as (own: object) => ReactElement<{ onReadAgain: () => void }>)(given));
  const told = (page: ReturnType<typeof open>) => renderToStaticMarkup(page.result).replaceAll("<!-- -->", "");

  const found = open();
  assert.equal(told(found), '<p role="status">Looking for the file of the called process <code>Payment</code>, version 4…</p>');
  await found.settle();
  assert.match(told(found), /The called process <code>Payment<\/code>, version 4, has a file of its own, whose diagram this is\.<\/p>The diagram of Payment, version 4 with Send$/u);
  assert.deepEqual(asked, [[props.hosting, called]]);

  answer = async () => file("Billing", 2);
  const other = open();
  await other.settle();
  assert.match(told(other), /The file is listed under Definitions as <code>Billing<\/code>, version 2\.<\/p>The diagram of Billing, version 2 with Send$/u);

  answer = async () => null;
  const absent = open();
  await absent.settle();
  assert.match(told(absent), /The platform does not have the file of the called process <code>Payment<\/code>, version 4, so no diagram is shown\./u);

  answer = async () => { throw new Error("away"); };
  const failed = open();
  await failed.settle();
  assert.match(told(failed), /Which file the called process <code>Payment<\/code>, version 4 came with could not be read, so no diagram is shown\.<\/p><button[^>]*>Look for the file again<\/button>/u);
  for (const page of [absent, failed]) assert.doesNotMatch(told(page), /The diagram of/u);
  answer = async () => file("Payment", 4);
  failed.result.props.onReadAgain();
  await failed.settle();
  assert.match(told(failed), /The diagram of Payment, version 4 with Send$/u);

  assert.notEqual(keyed({ ...props, called: { ...called, sourceSha256: "b".repeat(64) } }).key, key, "another file is another question, and nothing of the former stays");
  assert.equal(keyed({ ...props, called: { ...called }, hosting: { ...props.hosting } }).key, key);
  for (const page of [found, other, absent, failed]) page.leave();
  assert.ok(renderToStaticMarkup(createElement(CalledDiagram, props)).includes("Looking for the file"));
});
