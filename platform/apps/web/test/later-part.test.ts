import assert from "node:assert/strict";
import { test } from "node:test";
import type { TestContext } from "node:test";

import { Button } from "@bpmn-lean/platform-ui-kit";
import { createElement, isValidElement } from "react";
import type { ComponentType, ReactElement, ReactNode } from "react";
import { renderToReadableStream, renderToStaticMarkup } from "react-dom/server";

import { laterFile, LaterPart, laterPart, partFile } from "../src/later-part.ts";

const failedWith = (error: unknown): LaterPart => {
  const part = new LaterPart({ loading: "Loading…", children: createElement("p", null, "The part") });
  part.state = { ...part.state, ...LaterPart.getDerivedStateFromError(error) };
  return part;
};
const markupOf = (part: LaterPart): string => renderToStaticMarkup(part.render());
const answered = (): Response => new Response("{}", { headers: { "content-type": "application/json", "Bpmn-Person": "Anna" } });
/** The platform as it answers now; the page asks it before it loads a part. */
function platform(t: TestContext) {
  const state = { answer: answered };
  t.mock.method(globalThis, "fetch", async () => state.answer());
  return state;
}
const failureOf = async (load: () => Promise<unknown>): Promise<unknown> => await partFile(load).then(() => null, (reason: unknown) => reason);

test("a part whose file did not arrive says so in its own place, offers another try, and says what a reload costs", async (t) => {
  platform(t);
  const html = markupOf(failedWith(await failureOf(() => Promise.reject(new TypeError("Failed to fetch dynamically imported module")))));
  assert.match(html, /^<p role="alert">This part of the page could not be loaded\. The connection failed, or the platform was updated after this page was opened\. The rest of the page is still there\. Try again\. If that does not help, copy what you need and reload the page once the connection works\.<\/p><button[^>]*>Try again<\/button>$/u);
  assert.doesNotMatch(html, /submit|fetch|module/iu);
});

test("a part that is first opened after the sign-in ended names that as the cause, and its file is not even asked for", async (t) => {
  const state = platform(t);
  let asked = 0;
  const load = async () => { asked += 1; return "file"; };
  state.answer = () => new Response("", { status: 401 });
  const html = markupOf(failedWith(await failureOf(load)));
  assert.match(html, /^<p role="alert">This part of the page could not be loaded\. Your sign-in has ended\. The rest of the page is still there\. Try again once you are signed in\.<\/p><button/u);
  state.answer = () => { throw new TypeError("fetch failed"); };
  assert.match(markupOf(failedWith(await failureOf(load))), /The connection failed, or/u);
  // A browser may keep the failure of a file for as long as the page is open, so that no further try would load it.
  assert.equal(asked, 0);
  state.answer = answered;
  assert.equal(await partFile(load), "file");
});

test("with somebody else signed in, a part asks for the page's own person or a reload, and not to sign in", async (t) => {
  const state = platform(t);
  await partFile(async () => "file");
  state.answer = () => new Response("{}", { headers: { "Bpmn-Person": "Ben" } });
  const html = markupOf(failedWith(await failureOf(async () => "file")));
  assert.match(html, /This page was not opened for the person who is signed in now\. The rest of the page is still there\. Try again once the person it was opened for is signed in again, or copy what you need and reload the page\.<\/p>/u);
  assert.doesNotMatch(html, /once you are signed in/u);
  state.answer = answered;
  await partFile(async () => "file");
});

test("nothing waits for the platform any more once a part is there", async (t) => {
  platform(t);
  const waiting = (): number => process.getActiveResourcesInfo().filter((name) => name === "Timeout").length;
  const before = waiting();
  await partFile(async () => "file");
  await new Promise(setImmediate);
  assert.equal(waiting(), before);
});

test("who tries again stays at the place of the part, also at the second try", async (t) => {
  platform(t);
  const part = failedWith(await failureOf(() => Promise.reject(new TypeError("gone"))));
  let focused = 0;
  const press = (): void => {
    const before = part.state;
    part.setState = ((next: LaterPart["state"]) => { part.state = { ...part.state, ...next }; }) as never;
    (elementsOf(part.render()).find(({ type }) => type === Button) as ReactElement<Readonly<{ onPress: () => void }>>).props.onPress();
    const place = part.render() as ReactElement<Readonly<{ tabIndex: number; ref: { current: unknown } }>>;
    assert.deepEqual([place.type, place.props.tabIndex], ["div", -1]);
    place.props.ref.current = { focus: () => { focused += 1; } };
    part.componentDidUpdate({} as never, before);
  };
  press();
  assert.equal(focused, 1);
  part.state = { ...part.state, ...LaterPart.getDerivedStateFromError(await failureOf(() => Promise.reject(new TypeError("gone")))) };
  press();
  assert.equal(focused, 2);
});

/** What a page shows that holds `part`, once all of it has arrived or failed. */
async function drawn(part: ComponentType<object>): Promise<string> {
  const errors: unknown[] = [];
  const stream = await renderToReadableStream(createElement(part), { onError: (error) => { errors.push(error); } }).catch(() => null);
  if (stream === null) return `failed: ${errors.map((error) => (error as Error).name).join()}`;
  await stream.allReady;
  return await new Response(stream).text();
}

test("another try loads the part anew, as often as it takes, and a part that is there is not loaded twice", async (t) => {
  const state = platform(t);
  const loads: string[] = [];
  const Part = laterPart(async () => {
    loads.push("file");
    return () => createElement("p", null, "The part");
  });
  state.answer = () => { throw new TypeError("fetch failed"); };
  assert.equal(await drawn(Part), "failed: PartNotLoadedError");
  state.answer = answered;
  assert.equal(await drawn(Part), "failed: PartNotLoadedError", "React keeps a failure until the person asks for another try");

  const boundary = failedWith(await laterFailure(Part));
  boundary.setState = ((next: LaterPart["state"]) => { boundary.state = next; }) as never;
  const button = elementsOf(boundary.render()).find(({ type }) => type === Button) as ReactElement<Readonly<{ onPress: () => void }>>;
  button.props.onPress();
  assert.match(markupOf(boundary), /<p>The part<\/p>/u, "the boundary draws its part again");
  assert.deepEqual([await drawn(Part), await drawn(Part), loads], ["<p>The part</p>", "<p>The part</p>", ["file"]]);
});

test("a part that could not be loaded is loaded anew when it is opened again", async (t) => {
  const state = platform(t);
  const Part = laterPart(async () => () => createElement("p", null, "The part"));
  state.answer = () => { throw new TypeError("fetch failed"); };
  const left = failedWith(await laterFailure(Part));
  state.answer = answered;
  left.componentWillUnmount();
  assert.equal(await drawn(Part), "<p>The part</p>");
});

/** The error with which `part` fails, as the boundary is handed it. */
async function laterFailure(part: ComponentType<object>): Promise<unknown> {
  let failure: unknown;
  await renderToReadableStream(createElement(part), { onError: (error) => { failure = error; } }).catch(() => null);
  return failure;
}

const elementsOf = (node: ReactNode): readonly ReactElement[] => Array.isArray(node) ? node.flatMap(elementsOf)
  : isValidElement<Readonly<{ children?: ReactNode }>>(node) ? [node, ...elementsOf(node.props.children)] : [];

test("what stands around a part while it is loaded or could not be is not drawn around the part itself", async (t) => {
  platform(t);
  const around = (state: ReactNode) => createElement("section", null, state);
  const part = new LaterPart({ loading: "Loading…", around, children: createElement("p", null, "The part") });
  assert.equal(markupOf(part), "<p>The part</p>");
  part.state = { ...part.state, ...LaterPart.getDerivedStateFromError(await failureOf(() => Promise.reject(new TypeError("gone")))) };
  assert.match(markupOf(part), /^<section><p role="alert">.*<\/button><\/section>$/u);
});

test("a file that is there is asked for once, and one that failed again", async (t) => {
  const state = platform(t);
  let loads = 0;
  const file = laterFile(async () => { loads += 1; return "file"; });
  state.answer = () => { throw new TypeError("fetch failed"); };
  await assert.rejects(file());
  state.answer = answered;
  assert.deepEqual([await file(), await file(), loads], ["file", "file", 1]);
});

test("a part that loads is shown, and a fault in its own code is not called a failed load", async (t) => {
  platform(t);
  assert.equal(await partFile(async () => "file"), "file");
  assert.equal(renderToStaticMarkup(createElement(LaterPart, { loading: "Loading…", children: createElement("p", null, "The part") })), "<p>The part</p>");
  const fault = new RangeError("a fault of the part");
  assert.throws(() => failedWith(fault).render(), fault);
});
