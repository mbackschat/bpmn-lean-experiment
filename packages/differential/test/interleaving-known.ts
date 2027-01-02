/**
 * What the host is known to do otherwise than the kernel would in any order of its inputs, each with a short run that
 * shows it. A cure makes its entry's run right, which fails the test until the entry is gone.
 */
import type { Workload as Runnable } from "./host-interleavings.ts";
import { nothing, type Json, type Plan } from "./host-interleavings.ts";
import { Verdict } from "./interleaving-oracle.ts";
import { replay, type Failing } from "./interleaving-shrink.ts";
import { complete, ownWorkload, publish, relaying, start, throwingToEachOther } from "./interleaving-workloads.ts";
import { boundarySequence } from "../../temporal-host/test/fixtures/boundary-sequence.ts";
import type { JsonValue } from "@bpmn-lean/temporal-host/host";

export interface Known {
  readonly id: string;
  readonly what: string;
  /** Whether the host still shows it. */
  readonly shows: (() => Promise<boolean>) & { readonly failing: () => Promise<Failing> };
}

const moving = (event: "message" | "signal"): Promise<JsonValue> => boundarySequence(event, true, ["H1", ["M"]], ["H2", []], ["H3", ["M"]], ["H4", []]);
/** Whether a run still gets `verdict`; `failing` is that run. */
const judged = (verdict: Verdict, workload: () => Promise<Runnable>, plan: Partial<Plan> = {}): Known["shows"] => {
  const failing = async (): Promise<Failing> => ({ workload: await workload(), plan: { ...nothing, ...plan } });
  return Object.assign(async () => (await replay(await failing())).verdict === verdict, { failing });
};
const signal: Json = { kind: "broadcast", commandId: "send", address: { name: "M" }, variables: [] };

export const known: readonly Known[] = [
  {
    id: "CIB-LIM-0205", what: "a fan-out reads its receivers at different instants",
    shows: judged(Verdict.MixedInstants, async () => ownWorkload("CIB-LIM-0205", { moving: await moving("signal") },
      [start("moving", "One"), start("moving", "Two"), complete("moving", "One", "H1"), signal, complete("moving", "One", "H2"), complete("moving", "Two", "H1")], 3, 6),
    { ranks: [["client of complete H2 of One", 0.6], ["client of complete H1 of Two", 0.3]], held: ["answer of registryLookup? RegistryShard 0"] }),
  },
  {
    id: "CIB-LIM-0212", what: "a thrown Signal reaches an instance that began to wait after it was thrown",
    shows: judged(Verdict.Unexplained, async () => ownWorkload("CIB-LIM-0212", await throwingToEachOther(),
      [start("one", "A"), start("other", "B"), complete("one", "A", "T"), complete("other", "B", "T")], 2, 4, { registry: { shards: 1, pageEntries: 1 } })),
  },
  {
    id: "receiver gone", what: "a command reaches a receiver later than it found it: a Message's sender is told a failure no order gives",
    shows: judged(Verdict.ReceiverGone, async () => ownWorkload("receiver gone", { moving: await moving("message") },
      [start("moving", "One"), publish("send"), complete("moving", "One", "H1")], 1, 3),
    { ranks: [["client of complete H1 of One", 0.3]], held: ["answer of messageReceivers? Process One"] }),
  },
  {
    id: "told early", what: "an answer that committed nothing, as a Query's, tells of an instance whose waits are not registered yet, and what its caller sends next misses it",
    shows: judged(Verdict.ToldEarly, async () => ownWorkload("told early", { moving: await moving("message") },
      [start("moving", "One"), complete("moving", "One", "OnH1M"), publish("send")], 0, 3, { callers: [0, 1, 1] }),
    { ranks: [["registerPopulation of Process One", 0.3]] }),
  },
  {
    id: "within a fan-out", what: "an input falls between two receivers of one broadcast, as the engine contract allows and the kernel's runner, whose commands are one step each, cannot order",
    shows: judged(Verdict.WithinFanOut, async () => ownWorkload("within a fan-out", await relaying(),
      [start("relay", "One"), start("relay", "Two"), signal, start("waits", "Late")], 2, 4),
    { ranks: [["client of start Late", 0.3]], held: ["deliverInOrder of Ingress #2 begins"] }),
  },
];
