import { useEffect, useMemo, useRef, useState } from "react";

import type { CurrentCommittedExecution } from "@bpmn-lean/platform-contracts";

import { IncidentActionOperation } from "./incident-action-operation.ts";
import type { IncidentOperationsApi } from "./incident-operations-api.ts";
import { cancellationNotices } from "./instance-cancellation.ts";
import type { InstanceCancellationNotice } from "./instance-cancellation.ts";

export type InstanceCancellation = Readonly<{
  notice: InstanceCancellationNotice | null;
  busy: boolean;
  cancel: () => void;
  resubmit: () => void;
}>;

/** One cancellation at a time under one action ID, until the server tells how it ended; the instance is read again before that is told. */
export function useInstanceCancellation(
  api: Pick<IncidentOperationsApi, "submitAction">,
  processInstanceId: string,
  readCurrent: () => Promise<CurrentCommittedExecution | null>,
): InstanceCancellation {
  const operation = useMemo(() => new IncidentActionOperation(api), [api]);
  const [notice, setNotice] = useState<InstanceCancellationNotice | null>(null);
  const [busy, setBusy] = useState(false);
  const shown = useRef(false);
  useEffect(() => {
    shown.current = true;
    return () => { shown.current = false; };
  }, []);

  /** Reads nothing once its page is left, where another instance may be shown by now. */
  async function readShown(): Promise<CurrentCommittedExecution | null> {
    return shown.current ? await readCurrent() : null;
  }

  async function submit(): Promise<void> {
    setBusy(true);
    try {
      for await (const next of cancellationNotices(operation, readShown)) setNotice(next);
    } finally {
      setBusy(false);
    }
  }

  return {
    notice,
    busy,
    cancel: () => {
      operation.begin(crypto.randomUUID(), { kind: "cancelInstance", processInstanceId });
      void submit();
    },
    resubmit: () => { void submit(); },
  };
}
