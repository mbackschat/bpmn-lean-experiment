// What the type of the shared button refuses, so that no press goes past the click rule. `type-test` reads these lines and fails
// where one of them is taken after all; nothing runs them.
import { ButtonVariant } from "../src/button.js";
import type { ButtonProps } from "../src/button.js";

declare const told: () => void;

// @ts-expect-error The colour of danger marks what cannot be taken back, which may not take every press.
export const danger: ButtonProps = { variant: ButtonVariant.Danger, everyPress: true };
// @ts-expect-error A held button that sends a form is told of no press.
export const submit: ButtonProps = { type: "submit", onPress: told };
// @ts-expect-error A handler of the page, which the rule does not reach.
export const pointer: ButtonProps = { onPointerUp: told };
// @ts-expect-error
export const mouse: ButtonProps = { onMouseDown: told };
// @ts-expect-error
export const capture: ButtonProps = { onClickCapture: told };
// @ts-expect-error
export const key: ButtonProps = { onKeyDown: told };
// @ts-expect-error A press handler of the library, which the rule does not reach either.
export const library: ButtonProps = { onPressStart: told };

export const allowed: readonly ButtonProps[] = [
  { variant: ButtonVariant.Danger, onPress: told },
  { variant: ButtonVariant.Secondary, everyPress: true, onPress: told },
  { type: "submit", variant: ButtonVariant.Primary },
  { type: "submit", everyPress: true, onPress: told },
];
