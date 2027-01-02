import { listedFailedReceivers } from "@bpmn-lean/platform-contracts";
import type { SentSignal, SignalResult } from "@bpmn-lean/platform-contracts";
import { Button, ButtonVariant } from "@bpmn-lean/platform-ui-kit";
import { useState } from "react";

import { SentNote, WayToInstance } from "./sent-note.tsx";
import styles from "./sending.module.css";
import { failedReceiverText, signalResultText, unnamedFailedText } from "./signal-result-texts.ts";

type OpenInstance = ((processInstanceId: string) => void) | undefined;
type Broadcast = Extract<SignalResult, { kind: "broadcast" }>;
/** Reads the Signal of a list again, in whose own answer all who did not take it have a name. */
type ReadWhole = () => Promise<SentSignal | null>;

/** What became of a Signal in full, with those who did not take it and the way to them. `readWhole` is given where `signal` stands in a list. */
export function SignalResultNote({ signal, readWhole, onOpenInstance }: Readonly<{ signal: SentSignal; readWhole?: ReadWhole; onOpenInstance?: OpenInstance }>) {
  const { result } = signal;
  return (
    <SentNote noun="Signal" sent={signal} told={signalResultText(result)}>
      {result.kind !== "broadcast" || result.failed === 0 ? null : <FailedReceivers result={result} readWhole={readWhole} onOpenInstance={onOpenInstance} />}
    </SentNote>
  );
}

export type FailedReceiversProps = Readonly<{ result: Broadcast; readWhole?: ReadWhole | undefined; onOpenInstance?: OpenInstance }>;

/** At first as many as a list names, and all others at a press. */
export function FailedReceivers({ result, readWhole, onOpenInstance }: FailedReceiversProps) {
  const [whole, setWhole] = useState<Broadcast | null>(readWhole === undefined || result.failed === result.failedReceivers.length ? result : null);
  const [isAll, setAll] = useState(false);
  const [isReading, setReading] = useState(false);
  const [failure, setFailure] = useState<string | null>(null);
  const named = (whole ?? result).failedReceivers;
  const unnamed = whole === null ? 0 : result.failed - named.length;

  async function press(): Promise<void> {
    setFailure(null);
    if (whole !== null || readWhole === undefined) {
      setAll(!isAll);
      return;
    }
    setReading(true);
    try {
      const read = await readWhole();
      if (read?.result.kind === "broadcast") {
        setWhole(read.result);
        setAll(true);
      } else setFailure("The platform no longer has the record of this Signal, so the others cannot be named.");
    } catch (cause: unknown) {
      setFailure(`The others could not be read${cause instanceof Error ? `: ${cause.message}` : "."} Press again after a while.`);
    } finally {
      setReading(false);
    }
  }

  return (
    <>
      {/* What became of a sending is read out as it appears, and up to 1,000 names would drown it. */}
      <ul className={styles.failed} aria-label="Did not take the Signal" aria-live="off">
        {(isAll ? named : named.slice(0, listedFailedReceivers)).map(({ instance, startEventId, refusal }, index) => (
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
      {unnamed === 0 ? null : <p>{unnamedFailedText(unnamed)}</p>}
      {failure === null ? null : <p role="alert">{failure}</p>}
      {result.failed <= listedFailedReceivers || (whole !== null && named.length <= listedFailedReceivers) ? null : (
        // It stays at its place and so keeps the focus.
        <Button everyPress variant={ButtonVariant.Secondary} isPending={isReading} onPress={() => { void press(); }}>{isAll ? `Show only the first ${String(listedFailedReceivers)}` : "Show all"}</Button>
      )}
    </>
  );
}
