import { createElement, useEffect, useRef, useState } from "react";

/**
 * Takes a button out of use once what it sent has been done, until the person changes what it would send or asks for another.
 *
 * An ordinary command is answered within some milliseconds, so the second click of a double click arrives after the answer, where
 * "pending" no longer holds it back. No time tells that click from one that is meant, since how far apart the two clicks of a pair
 * may lie is each person's own setting; so the button waits for the person to say or change something instead.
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

/** Two taps of a finger can reach the page as two single clicks, which only the time between them sets apart. */
const pairMs = 500;

/**
 * Whether a click on a button that acts at once is meant by itself. The second click of a pair is not, which the browser counts by
 * the person's own setting. Since a tap may come without that count, a pointer also has to leave half a second after `since`, when
 * the button last took a click or came to where it is. A key has no count and does not repeat while it is held.
 */
export const isMeantClick = ({ detail, timeStamp }: Readonly<{ detail: number; timeStamp: number }>, since: number): boolean =>
  detail === 0 || (detail === 1 && !(timeStamp - since < pairMs));

/**
 * An entry of a list that is shown: its name, and its shape, which names what of it sets how high it is and where its own buttons
 * stand.
 */
export type ListEntry = readonly [name: string, shape?: string];

type Place = Readonly<{ at: number; shape: string | undefined; movedAt: number }>;

/** Where each entry stands and when it last came to another place, as {@link useListClicks} defines that. */
function usePlaces(above: string | undefined, entries: readonly ListEntry[]) {
  const seen = useRef<Readonly<{ above: string; places: ReadonlyMap<string, Place> }>>(undefined);
  useEffect(() => {
    if (above === undefined) {
      seen.current = undefined;
      return;
    }
    const before = seen.current;
    const now = performance.now();
    const places = new Map<string, Place>();
    // The lowest place that one of the entries above had before; an entry that came, or changed its shape, had none.
    let lowest = -1;
    entries.forEach(([name, shape], at) => {
      const was = before?.places.get(name);
      const isOther = was === undefined || was.shape !== shape;
      const hasMoved = before !== undefined && (isOther || before.above !== above || was.at !== at || lowest >= was.at);
      places.set(name, { at, shape, movedAt: hasMoved ? now : was?.movedAt ?? -Infinity });
      lowest = Math.max(lowest, isOther ? Infinity : was.at);
    });
    seen.current = { above, places };
  }, [JSON.stringify([above ?? null, above === undefined ? null : entries])]);
  return seen;
}

/** What is told at a button whose click was dropped only because of when it came. */
const droppedText = "The list had just changed, so this click was not taken. Press again.";

/**
 * The rule for the buttons of a list that act at once, with `entries` in the order shown. `above` stands for what else stands over
 * them, and is `undefined` while there is no list to show.
 *
 * Only an entry that came to another place holds its click back, so that a list that changes every few seconds takes a click on an
 * entry that stayed where it was. It has come to another place when it came into a list that was shown, when its shape changed,
 * when `above` changed, or when not the same entries in the same shapes stand above it as before. The first showing of a list is
 * no such change. Neither is another order of the entries above, nor a change below, though a browser that shows the end of a page
 * pulls it down when the page gets shorter.
 *
 * A click that was meant as one and is not taken is told at its button until the next press, also to a screen reader.
 */
export function useListClicks(above: string | undefined, entries: readonly ListEntry[]) {
  const seen = usePlaces(above, entries);
  const [dropped, setDropped] = useState<string | null>(null);
  useEffect(() => {
    if (dropped === null) return;
    // Not the second click of a pair, which follows the dropped one before anybody has read of it.
    const press = ({ detail }: Readonly<{ detail: number }>): void => { if (detail <= 1) setDropped(null); };
    globalThis.document?.addEventListener("click", press, true);
    return () => { globalThis.document?.removeEventListener("click", press, true); };
  }, [dropped]);
  return {
    /** Whether the click on the button of the entry called `name` is taken. */
    takes(click: Readonly<{ detail: number; timeStamp: number }>, name: string): boolean {
      const isTaken = isMeantClick(click, seen.current?.places.get(name)?.movedAt ?? -Infinity);
      if (click.detail <= 1) setDropped(isTaken ? null : name);
      return isTaken;
    },
    /** What stands after that button: nothing, unless its last click was dropped. */
    told: (name: string) => dropped === name ? createElement("p", { role: "alert" }, droppedText) : null,
  };
}
