import { useEffect, useMemo, useRef, useState } from "react";

import type { CurrentCommittedExecution } from "@bpmn-lean/platform-contracts";

import { IncidentActionOperation } from "./incident-action-operation.ts";
import type { IncidentOperationsApi } from "./incident-operations-api.ts";
import { awaitedEndRereadDelay, noticeBeside, pendingCancellation, submitCancellation } from "./instance-cancellation.ts";
import type { InstanceCancellationNotice } from "./instance-cancellation.ts";

export type InstanceCancellation = Readonly<{
  notice: InstanceCancellationNotice | null;
  busy: boolean;
  cancel: () => void;
  resubmit: () => void;
}>;

/**
 * One cancellation at a time under one action ID, until the server tells how it ended. That is told at once, and the
 * instance is read again beside it: once, and ever less often while its end is known or open and `current` does not show
 * it. `readAgain` is `null` while nobody looks at the page; the readings then rest and go on afterwards.
 */
export function useInstanceCancellation(
  api: Pick<IncidentOperationsApi, "submitAction">,
  processInstanceId: string,
  current: CurrentCommittedExecution | null,
  readAgain: (() => void) | null,
): InstanceCancellation {
  const operation = useMemo(() => new IncidentActionOperation(api), [api]);
  const [notice, setNotice] = useState<InstanceCancellationNotice | null>(null);
  const [busy, setBusy] = useState(false);
  const standing = noticeBeside(notice, current);
  // For good, so that a later reading that fails does not ask again about an instance that was seen to be over.
  if (standing !== notice) setNotice(standing);
  const shown = useRef(false);
  const [rereads, setRereads] = useState(0);
  const read = useRef(readAgain);
  useEffect(() => { read.current = readAgain; });
  useEffect(() => {
    shown.current = true;
    return () => { shown.current = false; };
  }, []);

  const isRead = readAgain !== null;
  useEffect(() => {
    const delay = isRead ? awaitedEndRereadDelay(notice, current, rereads) : null;
    if (delay === null) return;
    const timer = setTimeout(() => {
      // Counted in the state, so that the next reading is due even when this one changes nothing on the page.
      setRereads(rereads + 1);
      read.current?.();
    }, delay);
    return () => { clearTimeout(timer); };
  }, [notice, current, isRead, rereads]);

  async function submit(): Promise<void> {
    setBusy(true);
    setNotice(pendingCancellation);
    setRereads(0);
    const answered = await submitCancellation(operation);
    setNotice(answered);
    setBusy(false);
    // Reads nothing once its page is left, where another instance may be shown by now.
    if (!answered.resubmit && shown.current) read.current?.();
  }

  return {
    notice: standing,
    busy,
    cancel: () => {
      operation.begin(crypto.randomUUID(), { kind: "cancelInstance", processInstanceId });
      void submit();
    },
    resubmit: () => { void submit(); },
  };
}
