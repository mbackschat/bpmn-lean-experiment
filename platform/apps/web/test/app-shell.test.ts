import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { test } from "node:test";

import { createElement } from "react";
import type { ComponentType, ReactNode } from "react";
import { renderToStaticMarkup } from "react-dom/server";
import { transformWithEsbuild } from "vite";

import type { PublicMe } from "@bpmn-lean/platform-contracts";

import { pagePerson } from "../src/page-person.ts";
import { WorkApiClient } from "../src/work-tasks-api.ts";

const source = await readFile(
  new URL("../src/app-shell.tsx", import.meta.url),
  "utf8",
);
const transformed = await transformWithEsbuild(source, "app-shell.tsx", {
  format: "esm",
  jsx: "automatic",
  loader: "tsx",
});
let runnable = transformed.code.replace(
  /import styles from "\.\/app-shell\.module\.css";/u,
  "const styles = new Proxy({}, { get: (_target, key) => String(key) });",
);
for (const dependency of [
  "react/jsx-runtime",
  "react",
  "@bpmn-lean/platform-ui-kit",
] as const) {
  runnable = runnable.replaceAll(
    JSON.stringify(dependency),
    JSON.stringify(import.meta.resolve(dependency)),
  );
}
for (const sibling of ["queued-focus.ts", "browser-fetch.ts", "page-person.ts"]) {
  runnable = runnable.replaceAll(`"./${sibling}"`, JSON.stringify(import.meta.resolve(`../src/${sibling}`)));
}
const module = await import(
  `data:text/javascript;base64,${Buffer.from(runnable).toString("base64")}`
) as Readonly<{
  AppShell: ComponentType<Readonly<{
    activeWorkspace: string;
    about: ReactNode;
    definitions: ReactNode;
    onNavigate: (workspace: string) => void;
    navigationHref: (workspace: string) => string;
    homeHref: string;
    onHome: () => void;
    operations: ReactNode;
    signedIn: PublicMe | null;
    work: ReactNode;
  }>>;
  AppWorkspace: Readonly<{
    About: string;
    Definitions: string;
    Operations: string;
    Work: string;
  }>;
}>;
const { AppShell, AppWorkspace } = module;

test("uses a persistent primary navigation and renders only the selected workspace", () => {
  const html = renderToStaticMarkup(createElement(AppShell, {
    activeWorkspace: AppWorkspace.Work,
    about: createElement("p", null, "about-content"),
    definitions: createElement("p", null, "definitions-content"),
    onNavigate: () => undefined,
    homeHref: "/#/work",
    onHome: () => undefined,
    navigationHref: (workspace) => `/#/${workspace}`,
    operations: createElement("p", null, "operations-content"),
    signedIn: null,
    work: createElement("p", null, "work-content"),
  }));

  assert.match(html, /aria-label="Primary navigation"/u);
  assert.match(html, /<a[^>]+href="\/#\/work"[^>]+>Work<\/a>/u);
  assert.match(html, />Work</u);
  assert.match(html, />Definitions</u);
  assert.match(html, />Operations</u);
  assert.match(html, />About</u);
  assert.match(html, /aria-current="page"[^>]*>Work</u);
  assert.match(html, /<h1 tabindex="-1">Work<\/h1>/u);
  assert.match(html, /work-content/u);
  assert.doesNotMatch(html, /about-content|definitions-content|operations-content/u);
});

test("gives Definitions the full content workspace rather than a catalog sidebar", () => {
  const html = renderToStaticMarkup(createElement(AppShell, {
    activeWorkspace: AppWorkspace.Definitions,
    about: createElement("p", null, "about-content"),
    definitions: createElement("p", null, "definitions-content"),
    onNavigate: () => undefined,
    homeHref: "/#/work",
    onHome: () => undefined,
    navigationHref: (workspace) => `/#/${workspace}`,
    operations: createElement("p", null, "operations-content"),
    signedIn: null,
    work: createElement("p", null, "work-content"),
  }));

  assert.match(html, /aria-current="page"[^>]*>Definitions</u);
  assert.match(html, /<h1 tabindex="-1">Definitions<\/h1>/u);
  assert.match(html, /definitions-content/u);
  assert.doesNotMatch(html, /about-content|work-content|operations-content/u);
  assert.doesNotMatch(html, /<aside[^>]*Definitions/u);
});

test("groups Process instances and incident work under the Operations destination", () => {
  const html = renderToStaticMarkup(createElement(AppShell, {
    activeWorkspace: AppWorkspace.Operations,
    about: createElement("p", null, "about-content"),
    definitions: createElement("p", null, "definitions-content"),
    onNavigate: () => undefined,
    homeHref: "/#/work",
    onHome: () => undefined,
    navigationHref: (workspace) => `/#/${workspace}`,
    operations: createElement("p", null, "operations-content"),
    signedIn: null,
    work: createElement("p", null, "work-content"),
  }));

  assert.match(html, /aria-current="page"[^>]*>Operations</u);
  assert.match(html, /<h1 tabindex="-1">Operations<\/h1>/u);
  assert.match(html, /operations-content/u);
  assert.doesNotMatch(html, /about-content|definitions-content|work-content/u);
});

test("opens About as a read-only utility destination", () => {
  const html = renderToStaticMarkup(createElement(AppShell, {
    activeWorkspace: AppWorkspace.About,
    about: createElement("p", null, "about-content"),
    definitions: createElement("p", null, "definitions-content"),
    onNavigate: () => undefined,
    homeHref: "/#/work",
    onHome: () => undefined,
    navigationHref: (workspace) => `/#/${workspace}`,
    operations: createElement("p", null, "operations-content"),
    signedIn: null,
    work: createElement("p", null, "work-content"),
  }));

  assert.match(html, /aria-current="page"[^>]*>About</u);
  assert.match(html, /<h1 tabindex="-1">About<\/h1>/u);
  assert.match(html, /about-content/u);
  assert.doesNotMatch(html, /definitions-content|operations-content|work-content/u);
});

test("says in a live region that the platform was updated, as soon as an answer of another build arrives, also one it cannot read", async (t) => {
  const shell = () => renderToStaticMarkup(createElement(AppShell, {
    activeWorkspace: AppWorkspace.Work,
    about: null,
    definitions: null,
    operations: null,
    signedIn: null,
    work: null,
    onNavigate: () => undefined,
    navigationHref: (workspace: string) => `#/${workspace}`,
    homeHref: "#/work",
    onHome: () => undefined,
  }));
  // The live region stands empty beforehand. The line is no status in it, which a screen reader could tell twice, and the page has
  // statuses of its own, which are found by that role.
  assert.match(shell(), /<div class="[^"]*" aria-live="polite"><\/div>/u);
  assert.doesNotMatch(shell(), /role="status"/u);

  Object.defineProperty(globalThis, "document", {
    configurable: true,
    value: { querySelector: () => ({ getAttribute: () => "old" }) },
  });
  t.after(() => { Reflect.deleteProperty(globalThis, "document"); });
  t.mock.method(globalThis, "fetch", async () => new Response('{"unknown":true}', {
    headers: { "content-type": "application/json", "Bpmn-Web-Build": "new" },
  }));
  await assert.rejects(new WorkApiClient("https://platform.test/").listTasks());

  assert.match(shell(),
    /aria-live="polite"><p>The platform was updated\. Reloading this page loses what you entered and what it knows of actions whose outcome is open\. If a start or a Message got no answer, send the same values again after the reload to learn what became of it, unless your browser lets the page store nothing\. Copy what you need, then reload the page\.<\/p><\/div>/u);
});

test("tells a screen reader once the platform takes the page again, and says nothing of it before", (t) => {
  t.after(() => { pagePerson.named("Anna%20M."); });
  const again = () => /<p class="again" aria-live="polite">(.*?)<\/p>/u.exec(renderToStaticMarkup(createElement(AppShell, {
    activeWorkspace: AppWorkspace.Work, about: null, definitions: null, operations: null, signedIn: null, work: null,
    onNavigate: () => undefined, navigationHref: (workspace: string) => `#/${workspace}`, homeHref: "#/work", onHome: () => undefined,
  })))![1];
  pagePerson.named("Anna%20M.");
  assert.equal(again(), "");
  pagePerson.hindered({ kind: "ended" });
  assert.equal(again(), "");
  pagePerson.named("Anna%20M.");
  assert.equal(again(), "You are signed in again. What you entered is still here.");
});

/** The page's text at the side and in its live region, without the marks of React. */
function shellFor(signedIn: PublicMe | null): Readonly<{ identity: string; notice: string }> {
  const html = renderToStaticMarkup(createElement(AppShell, {
    activeWorkspace: AppWorkspace.Work, about: null, definitions: null, operations: null, signedIn, work: null,
    onNavigate: () => undefined, navigationHref: (workspace: string) => `#/${workspace}`, homeHref: "#/work", onHome: () => undefined,
  }));
  return { identity: /<div class="identity">(.*?)<\/div>/u.exec(html)![1]!, notice: /aria-live="polite">(.*?)<\/div>/u.exec(html)![1]! };
}

test("says as whom the platform takes the page, with the way out where there is one, and nothing before it is known", () => {
  const me = (person: string, signIn: PublicMe["signIn"]): PublicMe => ({ person, groups: [], isOperator: false, signIn });
  assert.deepEqual([
    null, me("demo-user", { kind: "singleUser" }), me("Änna <b>", { kind: "gateway" }), me("Anna", { kind: "gateway", signOutUrl: "/oauth2/sign_out?rd=/" }),
  ].map((signedIn) => shellFor(signedIn).identity), [
    "", "<p>Everyone who opens this page acts as <strong>demo-user</strong>.</p>", "<p>Signed in as <strong>Änna &lt;b&gt;</strong></p>",
    '<p>Signed in as <strong>Anna</strong></p><p><a href="/oauth2/sign_out?rd=/">Sign out</a></p>',
  ]);
});

test("says in the live region why the platform takes nothing from the page, that what was entered is still there, and how to go on", (t) => {
  t.after(() => { pagePerson.named("Anna%20M."); });
  const notice = () => shellFor(null).notice.replace(/<p>The platform was updated\..*?<\/p>$/u, "");
  pagePerson.named("Anna%20M.");
  assert.equal(notice(), "");
  pagePerson.hindered({ kind: "ended" });
  assert.equal(notice(), '<p>Your sign-in has ended. What you entered is still here. <a href="#/work" target="_blank" rel="noopener">Sign in in a new tab</a>, then come back to this one and go on.</p>');
  pagePerson.named("J%C3%BCrgen");
  assert.match(notice(), /^<p><strong>Jürgen<\/strong> is signed in now, but this page was opened for <strong>Anna M\.<\/strong>\. It sends nothing any more, .* What was entered is still here\. Copy what you need, then reload the page\. Or sign in as Anna M\. again in another tab, then come back to this one\.<\/p>$/u);
  pagePerson.hindered({ kind: "notNamed", message: "Tell whoever runs the platform." });
  assert.equal(notice(), '<p>Tell whoever runs the platform. What you entered is still here. <a href="#/work" target="_blank" rel="noopener">Sign in in a new tab</a>, then come back to this one and go on.</p>');
});
