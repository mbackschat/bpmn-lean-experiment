/**
 * Orders that showed a defect since cured, each a workload and the few decisions that bring the defect about. Random runs
 * find these seldom, so a push replays them; that each fails without its cure was seen once, with the cure taken back.
 */
import { boundarySequence } from "../../temporal-host/test/fixtures/boundary-sequence.ts";
import { boundWith } from "../../temporal-host/test/fixtures/created-ingress.ts";
import { config, nothing, population } from "./host-interleavings.ts";
import type { Failing } from "./interleaving-shrink.ts";
import { answeredAway, answeringEachOther, broadcast, complete, ownWorkload, publish, start, throwingInOrder } from "./interleaving-workloads.ts";

const moving = async (event: "message" | "signal", interrupting: boolean) =>
  ({ moving: await boundarySequence(event, interrupting, ["H1", ["M"]], ["H2", []], ["H3", ["M"]], ["H4", []]) });
const registry = { shards: 1, pageEntries: 1 };

export const cured: readonly { readonly what: string; readonly failing: () => Promise<Failing> }[] = [
  {
    // a3997f1d6
    what: "a chain that leaves the registry and returns between two pages of a scan is reached once",
    failing: async () => ({
      workload: ownWorkload("found twice", await moving("signal", false), [start("moving", "One"), start("moving", "Two"),
        { kind: "broadcast", commandId: "send", address: { name: "M" }, variables: [] }, complete("moving", "One", "H1"), complete("moving", "One", "H2")],
      2, 5, { callers: [0, 0, 1, 0, 0], registry }),
      plan: { ...nothing, ranks: [["client of complete H1 of One", 0.3], ["client of complete H2 of One", 0.3]], held: ["signalReceivers? Process One"] },
    }),
  },
  {
    // 878e0fd0c
    what: "a delivery repeated after its receiver continued as new and closed is answered with what it did",
    failing: async () => ({
      workload: ownWorkload("closed since", await moving("message", true), [start("moving", "One"), publish("send"), complete("moving", "One", "OnH1M")], 1, 3, { registry }),
      plan: { ...nothing, ranks: [["client of complete OnH1M of One", 0.3]], held: ["deliverInOrder of Ingress waited"],
        lost: ["answer of populationDeliver Process One", "answer of deliverInOrder of Ingress"], suggested: ["task Process One #3"] },
    }),
  },
  {
    // The registration barrier of `answeredOnce` (`workflow-host.ts`).
    what: "an input that makes the addresses due again which a registration under way takes back is answered once they are registered",
    failing: async () => ({
      workload: ownWorkload("due again", await moving("message", true),
        [start("moving", "One"), complete("moving", "One", "H1"), complete("moving", "One", "H2"), publish("send")], 1, 4, { callers: [0, 0, 1, 1], registry }),
      plan: { ...nothing, ranks: [["client of complete H2 of One", 0.4], ["client of send", 0.4]], held: ["answer of registerPopulation of Process One #2"] },
    }),
  },
  {
    // The look for a command's record (`population-record.ts`).
    what: "a command sent again after the ledger yielded its answer and the ingress continued as new is answered as the first time",
    // Room for the deployment and the last answer or two beside the one in flight.
    failing: async () => ({
      workload: ownWorkload("forgotten", await moving("message", true), [start("moving", "One"), publish("again"), start("moving", "Two"),
        ...Array.from({ length: 12 }, (_, index) => publish(`other ${String(index)}`, `nobody ${String(index)}`)), publish("again")], 0, 0, { continuationBytes: boundWith(850, config, population) }),
      plan: { ...nothing, suggested: ["task Ingress #50"] },
    }),
  },
  {
    // The refusal of a delivery by a chain that owes an earlier hand-off (`earlierEmitOwed` in `protocol.ts`).
    what: "the Signals of one instance are performed in the order it threw them though a command under way brings the later one about",
    failing: async () => ({
      workload: ownWorkload("in order", await throwingInOrder(),
        [start("throws", "A"), start("waits", "C"), broadcast("send"), complete("throws", "A", "T")], 2, 4, { registry }),
      plan: nothing,
    }),
  },
  {
    // The same, of what the hand-off that goes first reaches, with the ingress continued as new inside the inner one.
    what: "a hand-off that goes before a delivery waits in its turn for one its receiver owes, across a Run of the ingress",
    failing: async () => ({
      workload: ownWorkload("each other", await answeringEachOther(),
        [start("one", "A"), start("other", "B"), start("hearsOne", "C"), start("hearsOther", "D"),
          complete("one", "A", "T"), complete("other", "B", "T"), broadcast("send")], 4, 7, { registry }),
      plan: { ...nothing, suggested: ["task Ingress #53"] },
    }),
  },
  {
    // A Message whose delivery was refused so is looked up again (`interrupted` in `population.ts`).
    what: "a Message is not sent on to a wait that a hand-off which goes before it made its receiver leave",
    failing: async () => ({
      workload: ownWorkload("answered away", await answeredAway(),
        [start("throws", "A"), start("answers", "B"), complete("throws", "A", "T"), publish("send")], 2, 4, { registry }),
      plan: nothing,
    }),
  },
];
