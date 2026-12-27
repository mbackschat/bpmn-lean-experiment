import type { RefObject } from "react";

/** A focus the page owes the reader after they asked for something, and what held it when they did. */
export type FocusOwed = Readonly<{ from: Element | null }>;

export function owedFocus(): FocusOwed {
  return { from: document.activeElement };
}

/**
 * Focuses `element` with the next frame where nothing holds the focus or the page still owes it, but never takes it from a
 * control the reader chose since: what the page itself focuses, such as a heading, is out of the tab order. An element gone
 * by then leaves the debt to the next one queued.
 */
export function queueFocus(element: HTMLElement | null, focusOwed: RefObject<FocusOwed | null>): void {
  requestAnimationFrame(() => {
    if (element?.isConnected !== true) return;
    const owed = focusOwed.current;
    focusOwed.current = null;
    const active = document.activeElement;
    const unowned = active === null || active === document.body || !active.isConnected;
    const unchosen = owed !== null && (active === owed.from || (active instanceof HTMLElement && active.tabIndex < 0));
    if (unowned || unchosen) element.focus();
  });
}
