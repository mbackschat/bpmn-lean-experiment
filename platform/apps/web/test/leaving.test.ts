/** When a move inside the page is held back, and what becomes of typed entries that a move takes away. */
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { test } from "node:test";

import { Leaving, leavingFor, ownMoves } from "../src/leaving.ts";
import { TypedEntries } from "../src/typed-entries.ts";

const task = JSON.stringify(["I-1", "I-1", "Check", 1]);
const otherTask = JSON.stringify(["I-2", "I-2", "Check", 1]);

/** A page on which one field stands in the part that `mark` describes, with the questions that it asked and what its person says to them. */
function pageWith(mark: readonly [attribute: string, value: string] | null, { retained = {}, goesOn = false } = {}) {
  const heard = new Map<string, (event: object) => void>();
  const entries = new TypedEntries();
  entries.listen({ addEventListener: (type: string, listener: (event: object) => void) => { heard.set(type, listener); } } as never);
  const field = {
    value: "", type: "text", name: "", form: null, isConnected: true,
    closest: (asked: string) => mark !== null && asked === `[${mark[0]}]` ? { getAttribute: () => mark[1] } : null,
  };
  const page = { asked: 0, goesOn };
  return {
    page,
    type: (value: string): void => {
      heard.get("focusin")!({ target: field });
      field.value = value;
      heard.get("input")!({ target: field });
    },
    go: (pathname: string, search: Record<string, unknown> = {}, action: "PUSH" | "REPLACE" | "BACK" | "GO" = "PUSH"): Leaving =>
      leavingFor({ action, next: { pathname, search }, retained, entries, ask: () => { page.asked += 1; return page.goesOn; } }),
    entries,
  };
}
const inTask = ["data-form-of-task", task] as const;
const inVersion = ["data-form-of-version", JSON.stringify(["Order", 2])] as const;

test("a move that takes a half-filled form away is asked about, and whoever stays is asked again at the next one", () => {
  for (const [mark, moves] of [
    [inTask, [["/work", {}], ["/work", { find: "invoice" }], ["/work", { task: otherTask }]]],
    [inVersion, [["/definitions", { process: "Order", version: 1 }], ["/definitions", { process: "Invoice", version: 2 }], ["/definitions", {}]]],
    [null, [["/nowhere", {}]]],
  ] as const) {
    for (const [pathname, search] of moves) for (const action of ["PUSH", "BACK", "GO"] as const) {
      const { go, page, type } = pageWith(mark);
      assert.equal(go(pathname, search, action), Leaving.Goes, "nothing was typed");
      assert.equal(page.asked, 0);
      type("4711");
      assert.equal(go(pathname, search, action), Leaving.Stays);
      assert.equal(go(pathname, search, action), Leaving.Stays);
      assert.equal(page.asked, 2, `${action} to ${pathname} ${JSON.stringify(search)}`);
      type("");
      assert.equal(go(pathname, search, action), Leaving.Goes, "the entry was taken back");
      assert.equal(page.asked, 2);
    }
  }
});

test("whoever goes on is asked once, also where the page needs several moves for it", () => {
  const { entries, go, page, type } = pageWith(inVersion, { goesOn: true });
  type("4711");
  assert.equal(go("/definitions", { process: "Order" }), Leaving.Goes);
  assert.equal(go("/definitions", { process: "Order", version: 1, tab: "start" }), Leaving.Goes);
  assert.equal(page.asked, 1);
  assert.equal(entries.isOpen(), false, "the browser does not ask once more when the page goes");
});

test("a move that keeps the form asks nothing and forgets nothing", () => {
  for (const [mark, moves] of [
    [inTask, [["/work", { task, view: "diagram" }], ["/definitions", {}], ["/operations", { process: "Order", version: 1 }], ["/about", {}]]],
    [inVersion, [["/definitions", { process: "Order", version: 2, tab: "triggers" }], ["/definitions", { process: "Order", version: 2, view: "showcases" }], ["/work", {}], ["/operations", { process: "Order", version: 1 }]]],
  ] as const) {
    const { entries, go, page, type } = pageWith(mark);
    type("4711");
    for (const [pathname, search] of moves) assert.equal(go(pathname, search), Leaving.Goes);
    assert.equal(page.asked, 0);
    assert.equal(entries.isOpen(), true);
  }
});

test("the page's own move after a completed task or a deployment asks nothing, and nothing asks about its entries later", () => {
  for (const [mark, pathname, search] of [[inTask, "/work", {}], [inVersion, "/definitions", { process: "Order", version: 3 }]] as const) {
    const { go, page, type } = pageWith(mark);
    type("4711");
    assert.equal(go(pathname, search, "REPLACE"), Leaving.Goes);
    assert.equal(go(pathname, { ...search, tab: "start" }), Leaving.Goes, "the form may still stand there until it is drawn anew");
    assert.equal(page.asked, 0);
  }
});

test("a part that moves on by itself while another one is shown is not asked about its entries, neither on the way back to it nor when the page goes", () => {
  for (const [mark, pathname, before, after] of [
    [inTask, "/work", { task, view: "form" }, {}],
    [inVersion, "/definitions", { process: "Order", version: 2 }, { process: "Order", version: 3 }],
  ] as const) {
    for (const replace of [true, false]) {
      const { entries, go, page, type } = pageWith(mark);
      const kept: object[] = [];
      const shown: object[] = [];
      let path = "/about";
      const move = ownMoves({ pathname, shownPath: () => path, show: (search) => { shown.push(search); }, keep: (search) => { kept.push(search); }, entries });
      type("4711");
      move({ ...before, tab: "start" }, replace);
      assert.equal(entries.isOpen(), true, "the form stays");
      move(after, replace);
      assert.deepEqual([kept, shown], [[{ ...before, tab: "start" }, after], []]);
      // The form is drawn away only once the browser has nothing else to do.
      assert.equal(entries.isOpen(), false);
      assert.equal(go(pathname, after), Leaving.Goes);
      assert.equal(page.asked, 0);
      path = pathname;
      type("4712");
      move(before, replace);
      assert.deepEqual([kept.length, shown], [2, [before]]);
      assert.equal(entries.isOpen(), true, "the router asks about a move that the person sees");
    }
  }
});

test("an action whose outcome is open holds the page before any question", () => {
  const { go, page, type } = pageWith(inTask, { retained: { work: task } });
  type("4711");
  assert.equal(go("/work"), Leaving.Unresolved);
  assert.equal(go("/work", {}, "REPLACE"), Leaving.Unresolved);
  assert.equal(go("/work", { task, view: "diagram" }), Leaving.Goes);
  assert.equal(go("/nowhere"), Leaving.Unresolved);
  assert.equal(page.asked, 0);
  const incident = pageWith(null, { retained: { operations: "incident", definitions: "model" } });
  assert.equal(incident.go("/operations", { incident: "other" }), Leaving.Unresolved);
  assert.equal(incident.go("/operations", { incident: "incident" }), Leaving.Goes);
  assert.equal(incident.go("/definitions", { process: "Order" }), Leaving.Unresolved);
  assert.equal(incident.go("/work"), Leaving.Goes);
});

test("the forms of a task and of a version name what they belong to, and every move comes here", async () => {
  const source = async (name: string): Promise<string> => await readFile(new URL(`../src/${name}`, import.meta.url), "utf8");
  assert.match(await source("work-task-detail-workspace.tsx"), /data-form-of-task=\{workTaskRowId\(task\)\}/u);
  assert.match(await source("definition-workspace.tsx"), /data-form-of-version=\{versionFormKey\(definition\.processId, definition\.version\)\}/u);
  assert.match(await source("app.tsx"), /const leaving = leavingFor\(\{ action, next, retained: retainedRef\.current \}\);/u);
  assert.equal((await source("app.tsx")).match(/navigate: ownMoves\(\{/gu)?.length, 3);
});
