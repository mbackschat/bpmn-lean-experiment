import assert from "node:assert/strict";
import { test } from "node:test";

import type { ReactElement } from "react";

import { Button } from "../dist/index.js";
import type { ButtonProps } from "../dist/index.js";

const mouse = { pointerType: "mouse" };
type Click = Readonly<{ detail: number; timeStamp: number; nativeEvent: object; currentTarget?: unknown; preventDefault?: () => void }>;

/** What the button hands to the button of the library. */
const handedOn = (props: ButtonProps) =>
  (Button(props) as ReactElement<Readonly<{ onPress?: unknown; onClick?: (click: Click) => void }>>).props;

// The rule remembers the last press, so the times go on from one test to the next, as the clock of the events does.

test("a button drops the second click of a pair by itself, and tells the first with the button that was pressed", () => {
  const pressed = {} as Element;
  const told: Element[] = [];
  const library = handedOn({ onPress: (press) => { told.push(press.target); } });
  assert.equal(library.onPress, undefined);
  library.onClick!({ detail: 1, timeStamp: 1_000, currentTarget: pressed, nativeEvent: mouse });
  library.onClick!({ detail: 2, timeStamp: 1_100, currentTarget: pressed, nativeEvent: mouse });
  assert.deepEqual(told, [pressed]);
});

test("a button that says everyPress leaves its presses to the library, which tells every one", () => {
  const onPress = (): void => undefined;
  const library = handedOn({ everyPress: true, onPress });
  assert.equal(library.onPress, onPress);
  assert.equal(library.onClick, undefined);
});

test("a button that sends a form prevents the second click of a pair, and lets a key's click through", () => {
  let prevented = 0;
  const library = handedOn({ type: "submit" });
  const click = (detail: number, timeStamp: number): void => {
    library.onClick!({ detail, timeStamp, nativeEvent: mouse, preventDefault: () => { prevented += 1; } });
  };
  click(1, 2_000);
  click(2, 2_100);
  click(0, 2_200);
  assert.equal(prevented, 1);
});
