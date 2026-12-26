/**
 * The programs of the checked-cache test (`checked-cache.invariance-test.ts`), each in its own process, in the normal build or, with
 * `--import ./checked-cache.ts`, the checked one (and with `--import ./checked-cache-mutant.ts`, a mutant of it):
 * - `checked-cache-run.ts answers <cases.json> <out.json> [<scenario>...]` runs the cases of `key-order-cases.ts` (the
 *   named scenarios' only, when given) through the TypeScript kernel and writes a `CheckedRun`;
 * - `checked-cache-run.ts shard <cases.json> <out.json> <index> <count>` does the same for the `index`th of `count`
 *   contiguous shards of the cases, so the corpus test holds one shard's run in a process at a time;
 * - `checked-cache-run.ts compensation-witness` removes the one compensation run of a hand-built state that holds a
 *   running context and a resume and prints the violations the whole check finds, as the corpus never removes a run
 *   that holds a context;
 * - `checked-cache-run.ts termination-witness` terminates an instance of a hand-built Multi-Instance run and prints the
 *   violations the whole check finds, as no admitted model ends an instance terminated (R-12);
 * - `checked-cache-run.ts offer-witness` runs `offerWitnessModel` and prints what the checked build saw, as no corpus
 *   case offers again, at a later quiescent point of one closure, a join slot it found refused at an earlier one;
 * - `checked-cache-run.ts resume-witness` marks the offer queue after a hand-built micro-step that removes a resume, through
 *   its writer (`eraseRun`, which reports the scope occurrences of the resume it removes), where a join is parked, and
 *   prints how many scope occurrences it left pending, as no corpus case removes a run's resume where a join is parked.
 */
import { createHash } from "node:crypto";
import { readFile, writeFile } from "node:fs/promises";

import type { Compensable, CompensationRun, MultiInstanceRun, ScopeOccurrenceId, State } from "../../kernel/src/state.ts";
import type * as Summarized from "../../kernel/src/state/summarized.ts";
import type * as OfferQueue from "../../kernel/src/step/offer-queue.ts";
import { checkWhole } from "./checked-cache-check.ts";
import { cibCumulativeProfile, readCaseKernelProgram } from "./kernel-program.ts";
import { state as kernel, slots } from "./checked-cache-kernel.ts";
import { takeReport } from "./checked-cache-observe.ts";
import { type KeyOrderCase, typeScriptAnswer } from "./key-order-cases.ts";

/** What `answers` and `shard` write: each case's scenario and its answer's sha256, in case order, and what the checked build saw. */
export type CheckedRun = Readonly<{
  /** The number of cases in the file, of which `scenarios` are the ones this run took. */
  total: number;
  scenarios: readonly string[];
  digests: readonly string[];
  /** The cases with a violation, and the index rows and check points that found one in each. */
  flagged: ReadonlyArray<Readonly<{ scenario: string; found: ReadonlyArray<Readonly<{ row: string; at: string }>> }>>;
  violations: number;
  steps: number;
  starts: number;
  commits: number;
  /** The quiescent points whose round the checked build compared with `readyJoins`'. */
  offers: number;
}>;

/** The cases of the file a run takes. */
type Selection = (all: readonly KeyOrderCase[]) => readonly KeyOrderCase[];

/** The named scenarios' cases, every case when none is named. */
function named(only: readonly string[]): Selection {
  return (all) => {
    const cases = only.length === 0 ? all : all.filter((one) => only.includes(one.scenario));
    if (cases.length !== (only.length === 0 ? all.length : only.length)) throw new Error("a named scenario is not a case");
    return cases;
  };
}

/** The `index`th of `count` contiguous shards, which together take each case once, in case order. */
function shardOf(index: number, count: number): Selection {
  if (!Number.isInteger(index) || !Number.isInteger(count) || index < 0 || index >= count) throw new RangeError(`shard ${String(index)} of ${String(count)}`);
  return (all) => all.slice(Math.floor(index * all.length / count), Math.floor((index + 1) * all.length / count));
}

/** The selected cases and the file's case count, the other cases left for the collector rather than held through the run. */
async function load(casesPath: string, select: Selection): Promise<{ total: number; cases: readonly KeyOrderCase[] }> {
  const all = JSON.parse(await readFile(casesPath, "utf8")) as KeyOrderCase[];
  return { total: all.length, cases: [...select(all)] };
}

async function answers(casesPath: string, outPath: string, select: Selection): Promise<void> {
  const { total, cases } = await load(casesPath, select);
  const scenarios: string[] = [], digests: string[] = [], flagged: Array<CheckedRun["flagged"][number]> = [];
  let [violations, steps, starts, commits, offers] = [0, 0, 0, 0, 0];
  for (const one of cases) {
    const answer = typeScriptAnswer(one.batch);
    const seen = takeReport();
    scenarios.push(one.scenario);
    digests.push(createHash("sha256").update(answer).digest("hex"));
    violations += seen.violations.length;
    steps += seen.steps;
    starts += seen.starts;
    commits += seen.commits;
    offers += seen.offers;
    if (seen.violations.length > 0) {
      const found = new Map(seen.violations.map(({ row, at }) => [`${row}|${at}`, { row, at }]));
      flagged.push({ scenario: one.scenario, found: [...found.values()] });
    }
  }
  const written: CheckedRun = { total, scenarios, digests, flagged, violations, steps, starts, commits, offers };
  await writeFile(outPath, JSON.stringify(written), "utf8");
}

/** A run that holds a running context, put into the compensation data of a fresh state and removed again. */
function compensationWitness(): { afterPut: number; afterRemove: unknown } {
  const fresh = kernel.initial("i", []);
  const scope = kernel.scopeList(fresh.scopes)[0]!.id;
  const handler: Compensable = {
    subject: "Task", handler: "Undo", scope, occurrence: { processInstanceId: "i", element: "Task", activation: 1, role: kernel.ActivationRole.Element },
    completion: 1, closure: 0, rank: [0, 0], snapshot: null, children: null,
  };
  const run: CompensationRun = {
    trigger: { processInstanceId: "i", element: "Throw", activation: 1 }, scope, pending: null,
    running: kernel.runningOfSorted([["1:a#0/" as ScopeOccurrenceId, handler]])!,
    leave: null, onEnd: { tag: kernel.RunEndTag.Resume, waiting: { tag: kernel.ResumeTag.Occur, element: "Boundary", scope, leave: kernel.leaveOutgoing } }, joins: null, readied: null,
  };
  const put = kernel.compensationsPutRun(fresh.slots.compensation, run);
  const removed = kernel.compensationsRemoveRun(put, { scope: run.scope, trigger: run.trigger });
  const at = (compensation: State["slots"]["compensation"]) => checkWhole({ ...fresh, slots: { ...fresh.slots, compensation } }, "commit");
  return { afterPut: at(put).length, afterRemove: at(removed) };
}

/** A Multi-Instance run of two instances whose first began and was terminated. */
function terminationWitness(): { afterBegin: number; afterTermination: unknown } {
  const fresh = kernel.initial("i", []);
  const scope = kernel.scopeList(fresh.scopes)[0]!.id;
  const waiting: MultiInstanceRun = {
    scope, element: "A", occurrence: kernel.occurrenceId(scope, "A", 1), members: [], strings: false,
    iterations: kernel.waitingFor(2), begun: 0, completed: 0, terminated: 0, active: null,
  };
  const begun = kernel.runBeginAt(waiting, 0, "1:a#0/" as ScopeOccurrenceId);
  const at = (run: MultiInstanceRun) =>
    checkWhole({ ...fresh, slots: { ...fresh.slots, multiInstances: kernel.insertRun(fresh.slots.multiInstances, run) } }, "commit");
  return { afterBegin: at(begun).length, afterTermination: at(kernel.runTerminate(begun, 0)) };
}

/**
 * A join parked at the root scope occurrence, where a compensation run holds a resume, and the micro-step that removes the
 * run (DC21): it reports nothing, so `offerQueueMarkReported` leaves the join's scope occurrence pending, for the next
 * read to mark its slot, only because it held a resume before the micro-step, as Lean's `Laws.Step.reportedScopes` says.
 */
async function resumeWitness(): Promise<{ marked: number }> {
  const built = (module: string): string => new URL(module, import.meta.resolve("@bpmn-lean/kernel")).href;
  const summarized = await import(built("./state/summarized.js")) as typeof Summarized;
  const offers = await import(built("./step/offer-queue.js")) as typeof OfferQueue;
  const fresh = kernel.initial("i", []);
  const scope = kernel.scopeList(fresh.scopes)[0]!.id;
  // parked by an earlier unit: the micro-step reports no parking
  const arrived = summarized.park(fresh, { occurrence: kernel.occurrenceId(scope, "Join", 1), flow: "Flow_X", scope });
  const parked: State = { ...arrived, slots: { ...arrived.slots, parkedBy: null } };
  const handler: Compensable = {
    subject: "Task", handler: "Undo", scope, occurrence: { processInstanceId: "i", element: "Task", activation: 1, role: kernel.ActivationRole.Element },
    completion: 1, closure: 0, rank: [0, 0], snapshot: null, children: null,
  };
  const run: CompensationRun = {
    trigger: { processInstanceId: "i", element: "Throw", activation: 1 }, scope, pending: kernel.recordsOfSorted([[1, handler]])!, running: null,
    leave: null, onEnd: { tag: kernel.RunEndTag.Resume, waiting: { tag: kernel.ResumeTag.Occur, element: "Join", scope, leave: kernel.leaveOutgoing } }, joins: null, readied: null,
  };
  const before: State = { ...parked, slots: { ...parked.slots, compensation: slots.compensationsPutRun(parked.slots.compensation, run) } };
  const after = summarized.eraseRun(before, run.scope, run.trigger);
  const queue = offers.offerQueueMarkReported(kernel.seedUnit, after, offers.offerQueuePending(null));
  let marked = 0;
  for (let list = queue.pending; list !== null; list = list.rest) for (let at = list.scopes; at !== null; at = at.rest) marked += 1;
  return { marked };
}

/**
 * Two Inclusive joins in one closure (DC21): the Parallel fork's branches park at *Join A*, which *Join B*'s parked
 * arrival can still reach, and at *Join B*, whose other input *Route B* takes away (its `${false}` flow) once the third
 * branch runs. At the closure's first quiescent point *Join A* is refused and *Join B* fires; its token takes *Route A*'s
 * default away from *Join A*, so at the next quiescent point only an offer of the slot found refused before completes
 * the instance.
 */
const offerWitnessModel = `<?xml version="1.0" encoding="UTF-8"?>
<definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance"
             id="Definitions_OfferWitness" targetNamespace="urn:bpmn-lean:test:offer-witness">
  <process id="Process_OfferWitness" isExecutable="true">
    <startEvent id="Start" />
    <parallelGateway id="Fork" gatewayDirection="Diverging" />
    <inclusiveGateway id="Join_A" gatewayDirection="Converging" />
    <inclusiveGateway id="Join_B" gatewayDirection="Converging" />
    <exclusiveGateway id="Route_A" gatewayDirection="Diverging" default="Flow_RouteA_End" />
    <exclusiveGateway id="Route_B" gatewayDirection="Diverging" default="Flow_RouteB_End" />
    <endEvent id="End_A" />
    <endEvent id="End_B" />
    <endEvent id="End_Joined" />
    <sequenceFlow id="Flow_Start" sourceRef="Start" targetRef="Fork" />
    <sequenceFlow id="Flow_Z" sourceRef="Fork" targetRef="Join_A" />
    <sequenceFlow id="Flow_X" sourceRef="Fork" targetRef="Join_B" />
    <sequenceFlow id="Flow_Y" sourceRef="Fork" targetRef="Route_B" />
    <sequenceFlow id="Flow_RouteB_Join" sourceRef="Route_B" targetRef="Join_B">
      <conditionExpression xsi:type="tFormalExpression">\${false}</conditionExpression>
    </sequenceFlow>
    <sequenceFlow id="Flow_RouteB_End" sourceRef="Route_B" targetRef="End_B" />
    <sequenceFlow id="Flow_JoinB" sourceRef="Join_B" targetRef="Route_A" />
    <sequenceFlow id="Flow_RouteA_Join" sourceRef="Route_A" targetRef="Join_A">
      <conditionExpression xsi:type="tFormalExpression">\${false}</conditionExpression>
    </sequenceFlow>
    <sequenceFlow id="Flow_RouteA_End" sourceRef="Route_A" targetRef="End_A" />
    <sequenceFlow id="Flow_JoinA" sourceRef="Join_A" targetRef="End_Joined" />
  </process>
</definitions>
`;

/** `offerWitnessModel` started once, and what the checked build saw: its quiescent offers and the violations found. */
async function offerWitness(): Promise<{ offers: number; found: ReadonlyArray<Readonly<{ row: string; at: string }>>; answer: string }> {
  const bytes = new TextEncoder().encode(offerWitnessModel);
  const sha256 = createHash("sha256").update(bytes).digest("hex");
  const relativePath = "offer-witness.bpmn";
  const program = JSON.parse(JSON.stringify(await readCaseKernelProgram({ relativePath, bytes, sha256, overlay: null }, cibCumulativeProfile()))) as unknown;
  const scenario = {
    kind: "scenario", id: "offer-witness", profile: cibCumulativeProfile(),
    bpmn: { id: "offer-witness", relativePath, sha256, sourceOverlay: null },
    stimuli: [{ kind: "start", commandId: "s01-start", instanceId: "Instance_1", variables: [] }],
  };
  const answer = typeScriptAnswer({ entry: "hostView", program, scenario });
  const seen = takeReport();
  return { offers: seen.offers, found: seen.violations.map(({ row, at }) => ({ row, at })), answer };
}

if (import.meta.main) {
  const [command, casesPath, outPath, ...only] = process.argv.slice(2);
  switch (command) {
    case "answers":
      if (casesPath === undefined || outPath === undefined) throw new TypeError("usage: checked-cache-run.ts answers <cases.json> <out.json> [<scenario>...]");
      await answers(casesPath, outPath, named(only));
      break;
    case "shard": {
      const [index, count] = only;
      if (casesPath === undefined || outPath === undefined || index === undefined || count === undefined) {
        throw new TypeError("usage: checked-cache-run.ts shard <cases.json> <out.json> <index> <count>");
      }
      await answers(casesPath, outPath, shardOf(Number(index), Number(count)));
      break;
    }
    case "compensation-witness":
      console.log(JSON.stringify(compensationWitness()));
      break;
    case "termination-witness":
      console.log(JSON.stringify(terminationWitness()));
      break;
    case "offer-witness":
      console.log(JSON.stringify(await offerWitness()));
      break;
    case "resume-witness":
      console.log(JSON.stringify(await resumeWitness()));
      break;
    default:
      throw new TypeError(`unknown program ${String(command)}`);
  }
}
