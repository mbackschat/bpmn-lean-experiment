import { useRef, useState } from "react";

/**
 * Takes a button out of use once what it sent has been done, until the person changes what it would send or asks for the same again.
 *
 * For a command that a further press must not send unasked: the server would refuse it, as a planned start for a date, or would do it a second
 * time, as a Message. Where neither matters, the shared button's click rule decides. It knows the last `remembered` of them.
 */
export function useSpentPress(remembered = 1) {
  const [spent, setSpent] = useState<readonly string[]>([]);
  // Set together with the answer: a press can arrive before React has drawn the button anew.
  const held = useRef(spent);
  const hold = (next: readonly string[]): void => {
    held.current = next;
    setSpent(next);
  };
  return {
    /** Whether the button that would send `what` is to be shown as out of use. */
    isSpentOn: (what: string): boolean => spent.includes(what),
    /** Whether a press that would send `what` is to be dropped. */
    refuses: (what: string): boolean => held.current.includes(what),
    spend: (what: string): void => { hold([what, ...held.current.filter((each) => each !== what)].slice(0, remembered)); },
    /** Lets `what` be sent once more, or whatever was sent. */
    again: (what?: string): void => { hold(what === undefined ? [] : held.current.filter((each) => each !== what)); },
  };
}
