import type { PublicProcessInstanceIdentity } from "@bpmn-lean/platform-contracts";
import { Button, ButtonVariant } from "@bpmn-lean/platform-ui-kit";

/** For how long a Signal that did not do what it was sent for is shown. The engine remembers the newest ones without an end. */
const signalShownMs = 30 * 86_400_000;

export function isSignalShown(at: string): boolean {
  return Date.now() - Date.parse(at) < signalShownMs;
}

/** An instance the engine named, with the way to its page, or that the platform has no record of it. */
export function NamedInstance({ instance, openInstance }: Readonly<{ instance: PublicProcessInstanceIdentity | null; openInstance?: (processInstanceId: string) => void }>) {
  if (instance === null) return "An instance that the platform cannot name";
  const { definition: { processId, version }, processInstanceId } = instance;
  return (
    <>
      <code>{processId}</code> version {version}{" "}
      {openInstance === undefined ? <code>{processInstanceId}</code> : (
        <Button everyPress aria-label={`Open Process instance ${processInstanceId}`} variant={ButtonVariant.Secondary} onPress={() => { openInstance(processInstanceId); }}>
          {processInstanceId}
        </Button>
      )}
    </>
  );
}

export function ProcessVersion({ process: { processId, version } }: Readonly<{ process: Readonly<{ processId: string; version: number }> }>) {
  return <><code>{processId}</code> version {version}</>;
}

export function Instant({ at }: Readonly<{ at: string }>) {
  return <time dateTime={at}>{new Date(at).toLocaleString()}</time>;
}
