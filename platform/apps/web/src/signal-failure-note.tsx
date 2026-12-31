import { useEffect } from "react";

import { useFailingInstances, type FailingInstancesView } from "./failing-instances.tsx";
import { signalFailureText } from "./failed-signals.tsx";
import type { IncidentOperationsApi } from "./incident-operations-api.ts";
import { isSignalShown } from "./named-instance.tsx";
import { readAgainAfterMs, useReadAgain } from "./read-again.ts";

/** Reads for as long as the person is at the page of an instance that is not over, whether a Signal for it failed. */
export function InstanceSignalFailures({ api, isActive, processInstanceId }: Readonly<{
  api: Pick<IncidentOperationsApi, "listFailingInstances">; isActive: boolean; processInstanceId: string;
}>) {
  const { view, load, loadAgain } = useFailingInstances(api);
  useEffect(() => { if (isActive) void load(); }, [isActive, load]);
  useReadAgain({ isOn: isActive, afterMs: readAgainAfterMs.quiet, readAtMs: null, read: loadAgain });
  return <SignalFailureNotes view={view} processInstanceId={processInstanceId} />;
}

/** The engine names the last receiver of a cause alone, so an instance without a note may have missed a Signal too. */
export function SignalFailureNotes({ view, processInstanceId }: Readonly<{ view: FailingInstancesView; processInstanceId: string }>) {
  if (view === null || view === "unknown") return null;
  const own = view.engine.ingress.failedSignals.filter(({ last, receiver }) =>
    "instance" in receiver && receiver.instance?.processInstanceId === processInstanceId && isSignalShown(last));
  return own.map(({ elementId, last, reason, receiver, sender }, index) => (
    <p data-ui="signal-failure" key={index}>
      At <time dateTime={last}>{new Date(last).toLocaleString()}</time>, a Signal{sender === null ? "" : <> from <code>{sender.processInstanceId}</code></>}{" "}
      {receiver.kind === "mayWait" ? "may have been for this instance and changed nothing."
        : <>came for this instance at <code>{elementId}</code> and changed nothing.</>} {signalFailureText(reason)} The Incidents page tells what can be done.
    </p>
  ));
}
