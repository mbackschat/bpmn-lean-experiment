import { useEffect, useRef, useState } from "react";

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
 * When what `shown` stands for last changed while it was shown, `undefined` while there is nothing to show yet: an entry that went,
 * or a message that came above it, can have brought another button under a pointer or a finger since.
 */
export function useMovedAt(shown: string | undefined) {
  const movedAt = useRef(-Infinity);
  const seen = useRef(shown);
  useEffect(() => {
    if (seen.current !== undefined && seen.current !== shown) movedAt.current = performance.now();
    seen.current = shown;
  }, [shown]);
  return movedAt;
}
