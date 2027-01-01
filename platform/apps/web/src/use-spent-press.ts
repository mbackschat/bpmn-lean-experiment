import { useRef, useState } from "react";

/**
 * Takes a button out of use once what it sent has been done, until the person changes what it would send.
 *
 * For a command that the server takes only once for the same values, as a planned start for a date, so that a further press could
 * only be refused. Where a further press would do something, the shared button's click rule decides.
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
