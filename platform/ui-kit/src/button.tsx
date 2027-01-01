import { Button as AriaButton } from "react-aria-components/Button";
import type { ButtonProps as AriaButtonProps } from "react-aria-components/Button";
import type { Ref } from "react";

import styles from "./button.module.css";
import { submitIfTaken, takesClick } from "./takes-click.js";

export enum ButtonVariant {
  Danger = "danger",
  Navigation = "navigation",
  Primary = "primary",
  Plain = "plain",
  Secondary = "secondary",
}

/** What a press tells: the button that was pressed. */
export type ButtonPress = Readonly<{ target: Element }>;

// The library's other press properties are left out: each of them would pass the click rule by.
export type ButtonProps = Omit<AriaButtonProps, "onClick" | "onPress" | "onPressChange" | "onPressEnd" | "onPressStart" | "onPressUp"> & Readonly<{
  /**
   * Every press is taken, also the second of a quick pair: only for a button whose second press does nothing, or nothing that
   * matters, after the first. One that turns round or discards what will be sent, or whose place another choice takes, goes
   * without it and so holds its press to the click rule (`takes-click.ts`).
   */
  everyPress?: boolean;
  /** A button of type `submit` tells none: its form is sent. */
  onPress?: (press: ButtonPress) => void;
  ref?: Ref<HTMLButtonElement>;
  variant?: ButtonVariant;
}>;

/** Accessible platform action control with shared interaction styling. */
export function Button({
  className,
  everyPress = false,
  onPress,
  variant = ButtonVariant.Primary,
  ...props
}: ButtonProps) {
  const base = `${styles.button} ${variantClassName(variant)}`;
  const exactClassName = joinClassName(base, className);
  return <AriaButton {...props} {...pressProps(props.type, everyPress, onPress)} className={exactClassName} />;
}

/**
 * How the library's button gets the press. A held one goes by its `onClick`, which has the browser's count of a pair and the time
 * of the press; the library's `onPress` has neither, and is told before the click, so that it could not be held back there.
 */
function pressProps(
  type: AriaButtonProps["type"],
  everyPress: boolean,
  onPress: ButtonProps["onPress"],
): Pick<AriaButtonProps, "onClick" | "onPress"> {
  if (everyPress) return onPress === undefined ? {} : { onPress };
  if (type === "submit") return { onClick: submitIfTaken };
  if (onPress === undefined) return {};
  return { onClick: (click) => { if (takesClick(click)) onPress({ target: click.currentTarget }); } };
}

function variantClassName(variant: ButtonVariant): string {
  switch (variant) {
    case ButtonVariant.Danger:
      return styles.danger!;
    case ButtonVariant.Navigation:
      return styles.navigation!;
    case ButtonVariant.Plain:
      return styles.plain!;
    case ButtonVariant.Primary:
      return styles.primary!;
    case ButtonVariant.Secondary:
      return styles.secondary!;
  }
}

function joinClassName(
  base: string,
  supplied: AriaButtonProps["className"],
): Exclude<AriaButtonProps["className"], undefined> {
  if (supplied === undefined) return base;
  if (typeof supplied === "function") {
    return (values) => `${base} ${supplied(values)}`.trim();
  }
  return `${base} ${supplied}`.trim();
}
