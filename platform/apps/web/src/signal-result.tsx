import type { SentSignal } from "@bpmn-lean/platform-contracts";

import { SentNote, WayToInstance } from "./sent-note.tsx";
import styles from "./sending.module.css";
import { failedReceiverText, signalResultText } from "./signal-result-texts.ts";

/** What became of a Signal in full, with the first of those who did not take it and the way to them. */
export function SignalResultNote({ signal, onOpenInstance }: Readonly<{ signal: SentSignal; onOpenInstance?: ((processInstanceId: string) => void) | undefined }>) {
  const { result } = signal;
  return (
    <SentNote noun="Signal" sent={signal} told={signalResultText(result)}>
      {result.kind !== "broadcast" || result.firstFailed.length === 0 ? null : (
        <ul className={styles.failed} aria-label="Did not take the Signal">
          {result.firstFailed.map(({ instance, startEventId, refusal }, index) => (
            <li key={index}>
              {instance === null ? <p>The process with the start Event <code>{startEventId}</code> did not begin. {failedReceiverText(refusal)}</p> : (
                <>
                  <p>Process instance <code>{instance.processInstanceId}</code> stays as it was. {failedReceiverText(refusal)}</p>
                  <WayToInstance instance={instance} onOpenInstance={onOpenInstance} />
                </>
              )}
            </li>
          ))}
        </ul>
      )}
    </SentNote>
  );
}
