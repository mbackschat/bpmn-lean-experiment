import { useRef, useState } from "react";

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
