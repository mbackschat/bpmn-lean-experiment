import { Button, ButtonVariant } from "@bpmn-lean/platform-ui-kit";
import { useRef } from "react";
import type { ReactNode } from "react";

import styles from "./sending.module.css";
import type { useSending } from "./use-sending.ts";

type Sending = Pick<ReturnType<typeof useSending>, "busy" | "isStillAsking" | "isWaitingForRight" | "isSent" | "allowAgain">;

/** The button that sends the form, and beside it the one that lets the same entries be sent once more. */
export function SendButtons({ sending }: Readonly<{ sending: Sending }>) {
  const sendButton = useRef<HTMLButtonElement>(null);
  return (
    <div className={styles.actions}>
      <Button ref={sendButton} type="submit" isPending={sending.busy === "send"} isDisabled={sending.busy === "ask" || sending.isWaitingForRight} {...(sending.isSent ? { "aria-disabled": true } : {})}>{sending.busy === "send" ? "Sending…" : "Send"}</Button>
      {sending.isSent ? <Button variant={ButtonVariant.Secondary} onPress={() => {
        sending.allowAgain();
        // This button goes, and the focus is not to go with it.
        sendButton.current?.focus();
      }}>Send the same once more…</Button> : null}
    </div>
  );
}

/** What stands below the form: what is under way, `note` on what became of it or the `failure`, and why **Send** takes no press. */
export function SendStatus({ noun, sending, note, failure }: Readonly<{ noun: string; sending: Sending; note: ReactNode; failure: string | null }>) {
  return (
    <>
      <div role="status" className={styles.told}>
        {sending.isStillAsking ? <p className={styles.open}>{`It is not known yet what became of the ${noun}, which is no failure. The page is asking again.`}</p> : null}
        {sending.busy === "ask" ? <p>{`Asking what became of the ${noun}…`}</p> : null}
        {note}
        {sending.isSent ? <p>{`These entries were sent, so “Send” takes them no second time. Change something for another ${noun}, or choose “Send the same once more…” and then “Send” if it is meant to arrive twice.`}</p> : null}
      </div>
      {failure === null ? null : <p className={styles.failure} role="alert">{failure}</p>}
    </>
  );
}
