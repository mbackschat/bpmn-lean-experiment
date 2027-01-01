import { Button, ConfirmationDialog } from "@bpmn-lean/platform-ui-kit";
import type { ReactElement, ReactNode } from "react";

export type Click = Readonly<{ detail: number; timeStamp?: number; currentTarget?: object; nativeEvent?: object; preventDefault?: () => void }>;

type Handed = Readonly<{ onClick?: (click: Click) => void; onPress?: () => void }>;

/**
 * A click or tap as the browser tells it to the button that `props` draws, through the shared button and so through its rule: a
 * test that reads a page as elements would else call the page's handler past the rule.
 */
export function clickButton(props: object, click: Click): void {
  const library = (Button as unknown as (own: object) => ReactElement<Handed>)(props).props;
  if (library.onClick !== undefined) library.onClick(click);
  else library.onPress!();
}

/** A click on the confirming button of the question that is drawn with `props`. */
export function clickConfirm(props: object, click: Click): void {
  const { confirmLabel } = props as Readonly<{ confirmLabel: string }>;
  const buttons = (node: ReactNode): readonly ReactElement<Readonly<{ children?: ReactNode }>>[] => {
    if (Array.isArray(node)) return node.flatMap(buttons);
    if (typeof node !== "object" || node === null || !("props" in node)) return [];
    const element = node as ReactElement<Readonly<{ children?: ReactNode }>>;
    return element.type === Button && element.props.children === confirmLabel ? [element] : buttons(element.props.children);
  };
  const [confirm, ...others] = buttons((ConfirmationDialog as unknown as (own: object) => ReactElement)(props));
  if (confirm === undefined || others.length > 0) throw new Error(`The question has no one button “${confirmLabel}”.`);
  clickButton(confirm.props, click);
}
