/** An address that a person types, or that a script sets, beside the router's own moves: held, gone on with, and what "Back" does after it. */
import assert from "node:assert/strict";
import { test } from "node:test";
import type { TestContext } from "node:test";

import { createAddressHistory } from "../src/navigation/address-history.ts";

/** One tab as a browser keeps it: a typed address is a new entry without a state, and every move along the entries comes later. */
function tabOf(t: TestContext) {
  const entries: { hash: string; state: unknown }[] = [{ hash: "#/work", state: null }];
  const heard: ((event: Pick<Event, "stopImmediatePropagation">) => void)[] = [];
  const tab = { at: 0, loadedAnew: 0 };
  const moved = (): void => {
    let isStopped = false;
    for (const listener of heard) if (!isStopped) listener({ stopImmediatePropagation: () => { isStopped = true; } });
  };
  const address = {
    pathname: "/", search: "",
    get hash() { return entries[tab.at]!.hash; },
    get href() { return `http://page.test/${entries[tab.at]!.hash}`; },
  };
  const write = (at: number, state: unknown, url: string | undefined): void => {
    entries.splice(at, entries.length, { hash: url === undefined ? entries[tab.at]!.hash : url.slice(url.indexOf("#")), state });
    tab.at = at;
  };
  const go = (by = 0): void => {
    if (by === 0) { tab.loadedAnew += 1; return; }
    setTimeout(() => {
      if (entries[tab.at + by] === undefined) return;
      tab.at += by;
      moved();
    });
  };
  const page = {
    document: { querySelector: () => null }, location: address,
    history: {
      get state() { return entries[tab.at]!.state; },
      get length() { return entries.length; },
      pushState: (state: unknown, _: string, url?: string) => { write(tab.at + 1, state, url); },
      replaceState: (state: unknown, _: string, url?: string) => {
        const later = entries.slice(tab.at + 1);
        write(tab.at, state, url);
        entries.push(...later);
      },
      go, back: () => { go(-1); }, forward: () => { go(1); },
    },
    addEventListener: (type: string, listener: typeof heard[number]) => { if (type === "popstate") heard.push(listener); },
    removeEventListener: () => undefined,
  };
  // The router's history asks nobody where it finds no document.
  Object.defineProperty(globalThis, "document", { value: page.document, configurable: true });
  t.after(() => { Reflect.deleteProperty(globalThis, "document"); });
  const history = createAddressHistory(page as unknown as Window);
  const settle = async (): Promise<void> => { for (let turn = 0; turn < 4; turn += 1) await new Promise((resolve) => { setTimeout(resolve, 1); }); };
  const person = { stays: false, asked: 0 };
  history.block({ blockerFn: () => { person.asked += 1; return person.stays; } });
  return {
    person, tab,
    shown: () => [address.hash, `#${history.location.href}`],
    open: async (path: string) => { history.push(path); await settle(); },
    type: async (hash: string) => {
      if (hash === address.hash) entries[tab.at] = { hash, state: null };
      else write(tab.at + 1, null, hash);
      moved();
      await settle();
    },
    press: async (button: "back" | "forward") => { page.history[button](); await settle(); },
  };
}

test("whoever stays at a typed address keeps the address of what the page shows, and the next Back goes back", async (t) => {
  for (const before of [[], ["/work?task=A"], ["/definitions", "/work?task=A", "/work?task=B"]]) {
    const { open, person, press, shown, tab, type } = tabOf(t);
    for (const path of before) await open(path);
    const here = `#${before.at(-1) ?? "/work"}`;
    person.stays = true;
    for (const typed of ["#/about", "#/work?task=C"]) {
      person.asked = 0;
      await type(typed);
      assert.deepEqual(shown(), [here, here], `${typed} after ${before.length} moves`);
      assert.equal(person.asked, 1);
    }
    assert.equal(tab.loadedAnew, 0);
    person.stays = false;
    if (before.length === 0) continue;
    await press("back");
    const earlier = `#${before.at(-2) ?? "/work"}`;
    assert.deepEqual(shown(), [earlier, earlier]);
  }
});

test("after a typed address that was gone on with, Back and Forward are held at the right place too", async (t) => {
  const { open, person, press, shown, type } = tabOf(t);
  await open("/definitions");
  await type("#/work?task=A");
  assert.deepEqual(shown(), ["#/work?task=A", "#/work?task=A"]);
  person.stays = true;
  await press("back");
  assert.deepEqual(shown(), ["#/work?task=A", "#/work?task=A"]);
  person.stays = false;
  await press("back");
  assert.deepEqual(shown(), ["#/definitions", "#/definitions"]);
  await press("forward");
  assert.deepEqual(shown(), ["#/work?task=A", "#/work?task=A"]);
});

test("the same address once more is no new entry, and Back still goes to the one before", async (t) => {
  const { open, person, press, shown, tab, type } = tabOf(t);
  await open("/definitions");
  await open("/work?task=A");
  person.stays = true;
  await type("#/work?task=A");
  assert.deepEqual(shown(), ["#/work?task=A", "#/work?task=A"]);
  assert.equal(tab.loadedAnew, 0);
  person.stays = false;
  await press("back");
  assert.deepEqual(shown(), ["#/definitions", "#/definitions"]);
});
