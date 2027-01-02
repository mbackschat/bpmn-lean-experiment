/**
 * Signal broadcast: the population command `broadcast` (`Kernel.Population.broadcast`), addressed by the Signal alone. It
 * reaches every open wait for the Signal, of every running instance of any deployment, and the Signal starts of every
 * current one ([population semantics](../../../docs/kernel/semantics/POPULATION-SEMANTICS-SPEC.md#signal-broadcasts)). An
 * instance whose wait opens or closes while the population looks for them may be missed (CIB-LIM-0205), so its answer
 * tells what became of each receiver it lists, never that nobody else waited. Which receiver comes first is the engine's
 * choice: the kernel command's explicit `order` replays a recorded one and is not offered.
 */
import { populationCommandDigest } from "@bpmn-lean/temporal-host/host";

import { requireWireString, snapshotValue, type EngineBinding, type JsonValue } from "./common.js";
import type { EngineHost } from "./host.js";
import { submitPopulationCommand, type EnginePopulationCommandAnswer } from "./population-command.js";

/**
 * A Signal by its name, as the CIB profiles address one (CIB-INT-0028), or, under a profile that reads BPMN's own
 * addresses, by the identifier of its `signal` element and the target namespace of the Definitions that declare it,
 * `null` when they have none. An address of the other kind reaches nobody.
 */
export type EngineSignalAddress =
  | Readonly<{ kind: "name"; name: string }>
  | Readonly<{ kind: "identifier"; id: string; namespace: string | null }>;

/** `variables` are installed at every receiver as its profile allows; where one's Signals carry none, they are refused. */
export type EngineSignalBroadcastRequest = Readonly<{
  host: EngineHost;
  commandId: string;
  signal: EngineSignalAddress;
  variables: readonly EngineBinding[];
}>;

function addressJson(signal: EngineSignalAddress): JsonValue {
  switch (signal.kind) {
    case "name":
      return { name: requireWireString(signal.name, "signal.name") };
    case "identifier":
      return { signalRef: { id: requireWireString(signal.id, "signal.id"), ...(signal.namespace === null ? {} : { namespace: signal.namespace }) } };
  }
}

export async function broadcastEngineSignal(request: EngineSignalBroadcastRequest): Promise<EnginePopulationCommandAnswer> {
  return submitPopulationCommand(request.host, broadcastKind, "broadcast", broadcastContent(request));
}

/**
 * The digest of a broadcast, by which its answer is told from that of another one under the same identifier, as
 * `engineMessageContentSha256` is that of a publication: whoever keeps it keeps it from the sending.
 */
export function engineSignalContentSha256(broadcast: Omit<EngineSignalBroadcastRequest, "host">): string {
  return populationCommandDigest(broadcastKind, broadcastContent(broadcast));
}

const broadcastKind = "broadcast";

function broadcastContent(request: Omit<EngineSignalBroadcastRequest, "host">) {
  return {
    commandId: requireWireString(request.commandId, "commandId"),
    address: addressJson(request.signal),
    variables: snapshotValue(request.variables, "variables") as unknown as JsonValue,
  };
}
