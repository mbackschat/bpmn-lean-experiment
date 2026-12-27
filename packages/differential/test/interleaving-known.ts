/**
 * What the host is known to do otherwise than the kernel would in any order of its inputs, each with a short run that
 * shows it. A cure makes its entry's run right, which fails the test until the entry is gone; entry A's takes `sparesA`
 * with it, all that a random run avoids. D and F change neither an answer nor a final state, so no random run finds them.
 */
import type { Workload as Runnable } from "./host-interleavings.ts";
import { ProcessClient, createHostActivities, nothing, workflows, type Json, type Plan } from "./host-interleavings.ts";
import { Verdict } from "./interleaving-oracle.ts";
import { replay, type Failing } from "./interleaving-shrink.ts";
import { complete, ownWorkload, publish, relaying, start, throwingTwice } from "./interleaving-workloads.ts";
import { TemporalStandIn, inOrder, type Move } from "../../temporal-host/test/temporal-stand-in.ts";
import { boundarySequence, wireProgram } from "../../temporal-host/test/fixtures/boundary-sequence.ts";
import type { JsonValue } from "@bpmn-lean/temporal-host/host";

export interface Known {
  readonly id: string;
  readonly what: string;
  /** Whether the host still shows it. */
  readonly shows: (() => Promise<boolean>) & { readonly failing?: () => Promise<Failing> };
}

const moving = (event: "message" | "signal"): Promise<JsonValue> => boundarySequence(event, true, ["H1", ["M"]], ["H2", []], ["H3", ["M"]], ["H4", []]);
/** Whether a run still gets `verdict`; `failing` is that run. */
const judged = (verdict: Verdict, workload: () => Promise<Runnable>, plan: Partial<Plan> = {}): Known["shows"] => {
  const failing = async (): Promise<Failing> => ({ workload: await workload(), plan: { ...nothing, ...plan } });
  return Object.assign(async () => (await replay(await failing())).verdict === verdict, { failing });
};
const signal: Json = { kind: "broadcast", commandId: "send", address: { name: "M" }, variables: [] };

/** The lost answers that show entry A: a caller's input to an instance, sent again, the instance named by its Workflow ID until it started. */
export const sparesA = ({ actor, label }: Move): boolean => actor.startsWith("client of ") && / (?:Process |bpmn-process-)/u.test(label);

const hour = 3_600_000;
const startOf = (instanceId: string): JsonValue => ({ kind: "start", commandId: "start", instanceId, variables: [] });
const completing = (instanceId: string, elementId: string): JsonValue => complete("", instanceId, elementId)["stimulus"] as JsonValue;

/** One instance alone, its Run told to continue as new once `rolls` holds, and its client. */
function alone(program: JsonValue, scheduling: "external" | "durable", rolls: () => boolean, effects: () => Promise<unknown>) {
  const temporal = new TemporalStandIn({ workflows, scheduler: { ...inOrder, suggests: rolls },
    activities: { ...createHostActivities({ effects: effects as Parameters<typeof createHostActivities>[0]["effects"], scriptTimeoutMs: 1_000 }) } });
  const client = new ProcessClient(temporal.client(), "q");
  /** What `call` answers, once it did. */
  const answered = async <T>(call: () => Promise<T>): Promise<T> => {
    let answer: { readonly value: T } | undefined;
    void temporal.as("a client", call).then((value) => { answer = { value }; });
    if (!await temporal.settle(() => answer !== undefined)) throw new Error("no answer");
    return answer!.value;
  };
  const config = { scheduling, effectStartToCloseMs: 60_000, historyEventBudget: null } as Parameters<typeof client.start>[0]["config"];
  return { temporal, client, answered, start: () => answered(() => client.start({ workflowId: "W", program, config, start: startOf("W") })) };
}

export const known: readonly Known[] = [
  {
    id: "A", what: "an input to an instance whose answer was lost is judged again when sent again, and a committed one rejected",
    shows: judged(Verdict.Unexplained, async () => ownWorkload("A", { moving: await moving("message") }, [start("moving", "One"), complete("moving", "One", "H1")], 0, 0),
      { lost: ["answer of command Process One"] }),
  },
  {
    id: "E", what: "two inputs of one instance under one command identifier hand their thrown Signals on once",
    shows: judged(Verdict.Unexplained, async () => ownWorkload("E", await throwingTwice(),
      [start("waits", "Waits"), start("twice", "Twice"), complete("twice", "Twice", "T1", "same"), complete("twice", "Twice", "T2", "same")], 0, 0)),
  },
  {
    id: "I", what: "a command sent again after the ledger yielded its answer and the ingress continued as new acts twice",
    // The bound leaves the ledger about 20,000 bytes beside the room every admission keeps for an answer.
    shows: judged(Verdict.Unexplained, async () => ownWorkload("I", { moving: await moving("message") }, [start("moving", "One"), publish("again"), start("moving", "Two"),
      ...Array.from({ length: 12 }, (_, index) => publish(`other ${String(index)}`, `nobody ${String(index)}`)), publish("again")], 0, 0, { continuationBytes: 215_000 }),
    { suggested: ["task Ingress #36"] }),
  },
  {
    id: "D", what: "an effect's retry that waits for its time keeps a Run that must continue as new from starting anything else",
    shows: async () => {
      const task = (id: string, extra = "", inner = ""): string => `<bpmn:serviceTask id="${id}" implementation="urn:bpmn-lean:effect:probe-v1"
        camunda:delegateExpression="\${bpmnLeanEffectHandler}" ${extra}>${inner}</bpmn:serviceTask>`;
      const flows = [["Start", "Split"], ["Split", "Slow"], ["Split", "U"], ["U", "Quick"], ["Quick", "V"], ["V", "Join"], ["Slow", "Join"], ["Join", "End"]];
      const program = await wireProgram("signal", [], `<bpmn:parallelGateway id="Split"/><bpmn:parallelGateway id="Join"/><bpmn:userTask id="U"/><bpmn:userTask id="V"/>${task("Quick")}${
        task("Slow", 'camunda:asyncBefore="true"', "<bpmn:extensionElements><camunda:failedJobRetryTimeCycle>R3/PT8H</camunda:failedJobRetryTimeCycle></bpmn:extensionElements>")}${
        flows.map(([from, to], index) => `<bpmn:sequenceFlow id="F${String(index)}" sourceRef="${from!}" targetRef="${to!}"/>`).join("")}`);
      let failed = false;
      let due = false;
      const { temporal, client, answered, start: begin } = alone(program, "durable", () => due, async () => {
        if (failed) return { kind: "success", outputs: [] };
        failed = true;
        return { kind: "technicalFailure" };
      });
      await begin();
      await temporal.settle(() => false, { patient: false });
      due = true;
      await answered(() => client.command("W", completing("W", "U")));
      const completed = temporal.now;
      const waitsAt = (elementId: string): boolean => JSON.stringify(temporal.peek("W", "observation", 0) ?? null).includes(`\\"elementId\\":\\"${elementId}\\"`);
      if (!await temporal.settle(() => waitsAt("V"))) throw new Error("V never waits");
      return temporal.now - completed > hour;
    },
  },
  {
    id: "F", what: "a reader of an instance's publication that had not read a Run's revisions when it continued as new finds a gap",
    shows: async () => {
      const { client, answered, start: begin, temporal } = alone(await moving("message"), "external", () => true, async () => { throw new Error("no effect runs"); });
      await begin();
      await answered(() => client.command("W", completing("W", "H1")));
      await temporal.settle();
      return (await answered(() => client.publication("W", 0))).kind === "gap";
    },
  },
  {
    id: "CIB-LIM-0205", what: "a fan-out reads its receivers at different instants",
    shows: judged(Verdict.MixedInstants, async () => ownWorkload("CIB-LIM-0205", { moving: await moving("signal") },
      [start("moving", "One"), start("moving", "Two"), complete("moving", "One", "H1"), signal, complete("moving", "One", "H2"), complete("moving", "Two", "H1")], 3, 6),
    { ranks: [["client of complete H2 of One", 0.6], ["client of complete H1 of Two", 0.3]], held: ["answer of registryLookup? RegistryShard 0"] }),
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
    { ranks: [["client of start Late", 0.3]], held: ["deliverPopulation of Ingress #2 begins"] }),
  },
];
