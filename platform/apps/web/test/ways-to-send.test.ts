/**
 * The page reaches its server by `browser-fetch.ts` alone, which hears there of an ended sign-in, another person, a later build of the
 * page and a server that falls silent. What is sent past it would take the sign-in page of a gateway for an answer.
 */
import assert from "node:assert/strict";
import { readdir, readFile } from "node:fs/promises";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

import { parseAst, transformWithEsbuild } from "vite";

const owner = "browser-fetch.ts";
const senders: ReadonlySet<unknown> = new Set(["fetch", "XMLHttpRequest", "EventSource", "WebSocket", "WebSocketStream", "WebTransport", "Worker", "SharedWorker", "importScripts", "sendBeacon", "fetchLater"]);
/** With these an element sends by itself. */
const sendingAttributes: ReadonlySet<unknown> = new Set(["action", "formAction", "ping"]);
const globals: ReadonlySet<unknown> = new Set(["globalThis", "window", "self", "navigator"]);

type Node = Readonly<{ type: string; name?: string; value?: unknown; computed?: boolean; shorthand?: boolean; object?: Node; property?: Node; key?: Node; callee?: Node; id?: Node; init?: Node; arguments?: readonly Node[]; properties?: readonly Node[] }>;

/** What one source file sends with, as the compiler reads it: types are gone by then. */
async function sendersIn(file: string, source: string): Promise<readonly string[]> {
  const { code } = await transformWithEsbuild(source, file, { loader: file.endsWith(".tsx") ? "tsx" : "ts", jsx: "automatic" });
  const found: string[] = [];
  const visit = (node: unknown): void => {
    if (Array.isArray(node)) return node.forEach(visit);
    if (typeof node !== "object" || node === null) return;
    const { type, name, object, property, key, computed, callee, id, init } = node as Node;
    if (type === "Identifier" && senders.has(name)) found.push(name!);
    if (type === "VariableDeclarator" && id?.type === "ObjectPattern" && globals.has(init?.name)) {
      for (const taken of id.properties ?? []) if (senders.has(taken.key?.name)) found.push(`${init!.name!}.${taken.key!.name!}`);
    }
    if (type === "MemberExpression") {
      const named = computed === true ? property!.value : property!.name;
      // `this.#fetch` and a method of the page's own are ways through the owner.
      if (senders.has(named) && globals.has(object!.name)) found.push(`${object!.name!}.${String(named)}`);
      visit(object);
      if (computed === true) visit(property);
      return;
    }
    if (type === "CallExpression" && ["jsx", "jsxs"].includes(callee?.name ?? "")) {
      const [element, given] = (node as Node).arguments ?? [];
      if (element?.type === "Literal") for (const { key: written } of given?.properties ?? []) if (sendingAttributes.has(written?.name ?? written?.value)) found.push(`<${String(element.value)} ${String(written!.name ?? written!.value)}>`);
    }
    for (const [part, child] of Object.entries(node)) if (!(child === key && part === "key" && computed !== true)) visit(child);
  };
  visit(parseAst(code));
  return found.map((sender) => `${file}: ${sender}`);
}

test("only the page's one way to the server sends", async () => {
  const found: string[] = [];
  for (const root of ["../src/", "../../../ui-kit/src/"]) {
    const folder = fileURLToPath(new URL(root, import.meta.url));
    const names = (await readdir(folder, { recursive: true })).filter((name) => /\.tsx?$/u.test(name) && !name.endsWith(".d.ts"));
    assert.ok(names.length > 5, `${root} holds the sources`);
    for (const name of names) found.push(...await sendersIn(name, await readFile(`${folder}${name}`, "utf8")));
  }
  assert.deepEqual([...new Set(found)], [`${owner}: globalThis.fetch`]);
});

test("the guard sees every other way", async () => {
  for (const [source, expected] of [
    ["void fetch('/x');", ["fetch"]], ["export const way = given ?? fetch;", ["fetch"]], ["window['fetch']('/x');", ["window.fetch"]], ["export const { fetch: way } = globalThis;", ["globalThis.fetch"]],
    ["navigator.sendBeacon('/x');", ["navigator.sendBeacon"]], ["new EventSource('/x');", ["EventSource"]], ["new XMLHttpRequest();", ["XMLHttpRequest"]],
    ["export const a = <form action='/x' />;", ["<form action>"]], ["export class A { #fetch: typeof fetch = way; ask() { return this.#fetch('/x'); } }", []],
  ] as const) assert.deepEqual(await sendersIn("probe.tsx", source), expected.map((sender) => `probe.tsx: ${sender}`), source);
});
