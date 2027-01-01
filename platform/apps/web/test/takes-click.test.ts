import assert from "node:assert/strict";
import { test } from "node:test";

import { submitIfTaken, takesClick, watchKeys } from "../src/takes-click.ts";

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
  watchKeys(keys);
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
