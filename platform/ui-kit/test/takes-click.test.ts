import assert from "node:assert/strict";
import { test } from "node:test";

import { submitIfTaken, takesClick, watchPresses } from "../src/takes-click.ts";

const mouse = { pointerType: "mouse" };
const finger = { pointerType: "touch" };
const button = {};
const neighbour = {};

// The rule remembers the last press, so the times go on from one test to the next, as the clock of the events does.

test("a mouse click that the browser counts as one is taken, however soon it follows and on whatever button", () => {
  for (const [timeStamp, currentTarget] of [[1_000, button], [1_001, button], [1_002, neighbour]] as const) {
    assert.equal(takesClick({ detail: 1, timeStamp, clientX: 10, clientY: 10, currentTarget, nativeEvent: mouse }), true);
  }
});

test("the second click of a pair is not taken, also on another button that has come under the pointer", () => {
  assert.equal(takesClick({ detail: 1, timeStamp: 5_000, currentTarget: button, nativeEvent: mouse }), true);
  assert.equal(takesClick({ detail: 2, timeStamp: 5_100, currentTarget: neighbour, nativeEvent: mouse }), false);
  assert.equal(takesClick({ detail: 3, timeStamp: 5_200, currentTarget: neighbour, nativeEvent: mouse }), false);
});

test("a key's second press on a button within half a second is not taken, and a press that was not taken counts too", () => {
  const press = (timeStamp: number, currentTarget: object): boolean => takesClick({ detail: 0, timeStamp, currentTarget });
  assert.equal(press(10_000, button), true);
  assert.equal(press(10_400, button), false);
  assert.equal(press(10_800, button), false, "less than half a second after the press that was not taken");
  assert.equal(press(11_300, button), true);
  assert.equal(press(11_400, neighbour), true);
});

test("a tap within half a second on the same button, or within 24 px of the last, is not taken", () => {
  const tap = (timeStamp: number, clientX: number, currentTarget: object): boolean =>
    takesClick({ detail: 1, timeStamp, clientX, clientY: 50, currentTarget, nativeEvent: finger });
  assert.equal(tap(20_000, 100, button), true);
  assert.equal(tap(20_100, 200, button), false, "the same button");
  assert.equal(tap(20_200, 224, neighbour), false, "beside the last tap, on a button that has come there");
  assert.equal(tap(20_300, 249, {}), true, "farther than a target is wide");
  assert.equal(tap(20_800, 249, {}), true, "half a second later");
});

test("a press that a held key repeats is not taken, and the one press at its release is", () => {
  const keys = new EventTarget();
  watchPresses(keys);
  const key = (type: string, repeat = false): void => { keys.dispatchEvent(Object.assign(new Event(type), { repeat })); };
  const press = (timeStamp: number): boolean => takesClick({ detail: 0, timeStamp, currentTarget: {} });
  key("keydown");
  key("keydown", true);
  assert.equal(press(30_000), false, "the browser repeats the press by itself");
  assert.equal(press(31_000), false);
  key("keyup");
  assert.equal(press(32_000), true);
});

test("a click that is not taken sends no form, and a key's click always goes through", () => {
  let prevented = 0;
  const click = (detail: number, timeStamp: number): void => {
    submitIfTaken({ detail, timeStamp, currentTarget: button, nativeEvent: mouse, preventDefault: () => { prevented += 1; } });
  };
  click(1, 40_000);
  click(2, 40_100);
  assert.equal(prevented, 1);
  // The button library tells one press of the space bar twice, and the browser sends the form with the second telling.
  click(0, 41_000);
  click(0, 41_001);
  assert.equal(prevented, 1);
});

/** A click of the browser as the window hears it, before its button does. */
function heard(page: EventTarget, detail: number, timeStamp: number, clientX: number, pointerType = "touch"): object {
  const click = Object.assign(new Event("click"), { detail, clientX, clientY: 50, pointerType });
  Object.defineProperty(click, "timeStamp", { value: timeStamp });
  page.dispatchEvent(click);
  return click;
}

test("a held key whose release the page never hears blocks no later press", () => {
  for (const [timeStamp, lost] of [[50_000, "blur"], [51_000, "visibilitychange"]] as const) {
    const page = new EventTarget();
    watchPresses(page);
    page.dispatchEvent(Object.assign(new Event("keydown"), { repeat: true }));
    page.dispatchEvent(new Event(lost));
    assert.equal(takesClick({ detail: 0, timeStamp, currentTarget: {} }), true, lost);
  }
});

test("a tap on what is outside the rule is the press that the next one follows, and no click follows itself", () => {
  const page = new EventTarget();
  watchPresses(page);
  const tap = (timeStamp: number, clientX: number): boolean =>
    takesClick({ detail: 1, timeStamp, clientX, clientY: 50, currentTarget: {}, nativeEvent: heard(page, 1, timeStamp, clientX) });
  heard(page, 1, 60_000, 100);
  assert.equal(tap(60_200, 101), false, "on a button that has come where the other one was tapped");
  assert.equal(tap(61_000, 101), true);
  heard(page, 1, 62_000, 300, "mouse");
  assert.equal(tap(62_100, 301), true, "a mouse is left to the browser's count");
});

test("a key's click that the browser sends on the key's way down is not the press before the one told at its release", () => {
  const page = new EventTarget();
  watchPresses(page);
  heard(page, 0, 70_000, 0);
  assert.equal(takesClick({ detail: 0, timeStamp: 70_100, currentTarget: page, nativeEvent: {} }), true);
});
