import { useRef, useState } from "react";

/**
 * Takes a button out of use once what it sent has been done, until the person changes what it would send.
 *
 * For a command that the server takes only once for the same values, as a planned start for a date, so that a further press could
 * only be refused. Where a further press would do something, {@link takesClick} decides.
 */
export function useSpentPress() {
  const [spent, setSpent] = useState<string | null>(null);
  // Set together with the answer: a press can arrive before React has drawn the button anew.
  const held = useRef<string | null>(null);
  return {
    /** Whether the button that would send `what` is to be shown as out of use. */
    isSpentOn: (what: string): boolean => spent === what,
    /** Whether a press that would send `what` is to be dropped. */
    refuses: (what: string): boolean => held.current === what,
    spend(what: string): void {
      held.current = what;
      setSpent(what);
    },
    again(): void {
      held.current = null;
      setSpent(null);
    },
  };
}

/** Two presses that the browser does not count as a pair still are one where the second follows this closely. */
const pairMs = 500;

/** The smallest width of a target (WCAG 2.2, success criterion 2.5.8): a tap this near the last one was not aimed elsewhere. */
const pairPx = 24;

type Click = Readonly<{
  detail: number;
  timeStamp: number;
  clientX?: number;
  clientY?: number;
  currentTarget?: unknown;
  /** The browser's event, which says what pointed. */
  nativeEvent?: object;
}>;

let previous: Readonly<{ at: number; x: number; y: number; button: unknown }> | undefined;
let isKeyRepeating = false;

/** Notes whether the key that is down is one that the browser repeats by itself while it is held. */
export function watchKeys(keys: EventTarget): void {
  keys.addEventListener("keydown", (event) => { isKeyRepeating = (event as Event & Readonly<{ repeat?: boolean }>).repeat === true; }, true);
  keys.addEventListener("keyup", () => { isKeyRepeating = false; }, true);
}

// On the window, which hears a key before the document, where the button library makes its click of a released key.
if (typeof globalThis.window?.addEventListener === "function") watchKeys(globalThis.window);

/**
 * Whether a press on a button that acts at once is taken. Every one is, whatever moved before it, but the second or a later one of
 * a quick pair, on whichever button it lands, since the first can have moved another button under it.
 *
 * A mouse goes by the browser's count alone, which follows the person's own double-click setting. A key has no count, and two taps
 * of a finger or a pen can be counted singly: for these a press within half a second of the last one is its second where it is on
 * the same button, or, for a tap, beside it. A press that a held key repeats is not taken either.
 */
export function takesClick(click: Click): boolean {
  const last = previous;
  // Also a press that is not taken is the one that the next follows.
  const press = { at: click.timeStamp, x: click.clientX ?? 0, y: click.clientY ?? 0, button: click.currentTarget };
  previous = press;
  if (click.detail > 1 || (click.detail === 0 && isKeyRepeating)) return false;
  if ((click.nativeEvent as Readonly<{ pointerType?: string }> | undefined)?.pointerType === "mouse") return true;
  if (last === undefined || !(press.at - last.at < pairMs)) return true;
  if (press.button !== undefined && press.button === last.button) return false;
  return click.detail === 0 || Math.hypot(press.x - last.x, press.y - last.y) > pairPx;
}
