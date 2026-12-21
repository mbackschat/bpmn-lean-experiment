/**
 * Controls for the retained witnesses whose README claim a surviving route change would otherwise have left unchecked
 * (ENGINEERING-POLICY "Contracts and evidence", C10; review `K5B-SECOND-OPINION-3` section 7). Each control runs one
 * witness through `step` twice: with the registered hooks, which must agree with the retained evidence, and with the
 * competing behavior the schedule's README names, which must disagree at the field the README names: the command
 * outcome, the Process status, a variable or an open wait.
 *
 * Two kinds of mutant appear. A route mutant leaves an element by another flow, or by fewer, as the review's
 * interception did; a behavior mutant is the wrong account the claim excludes: a join that waits for an unselected path, a
 * join that fires at its first arrival, a job crossed inside the command that left it, a boundary that does not
 * interrupt. An observation-limit pin is no control: it runs the review's own surviving change and requires AGREEMENT,
 * so a README line that says "the result does not answer" breaks the day the result starts to answer it. A pin also
 * requires that its mutant took effect, so an agreement is never a mutant that never ran.
 *
 * No control, by schedule, because no realistic mutant of the compared result separates the claim, or the claim is the
 * kernel's own and a kernel test guards it:
 * - `cycle-compositions/automatic-loop-tail-at-closure-bound`: a kernel-capacity claim, guarded by `flow-automatic-burst.test.ts`.
 * - `call-raised-outputs/multi-instance-thrower-at-busy-root`: the busy-root premise ends inside the start's closure, so no
 *   hook mutant shows in the result; `propagation-called-root.test.ts` guards it.
 * - `error-catch-conditional-order/esp-boundary-code`, `business-failure-enclosing` and `interrupted-outputs-outer-conditional`:
 *   the competing behavior offers a catcher's code variable before the interrupt, and the kernel writes it through the
 *   registry's own propagation hooks (`registry.ts`), which the exported `hooks` do not expose. `error-catch-variables.test.ts`
 *   and `write-versus-interrupt.test.ts` run that order on the kernel; the pins below record only what the results do not carry.
 */
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import path from "node:path";
import { test } from "node:test";

import {
  ComparisonKind,
  DifferentialTarget,
  compareTargetResults,
  disagreementLocation,
  foldSynchronousEffects,
} from "@bpmn-lean/differential";
// guard-exception(16): harness: the seeded hook and program mutants test that the retained witnesses notice them; the
// registered hooks' runs are corpus scenarios the behavior oracle pairs.
import {
  FailureTag, recorded, GatewayKindTag, LeaveTag, decodeProgram, elementEnvelope, elementHeader, failureCode, failureName, hooks, leaveFlows, observationJson,
  itemList, parkedList, step, stimulusFromJson,
} from "@bpmn-lean/kernel";
import type { Binding, Failure, Program, State } from "@bpmn-lean/kernel";

import { projectRoot } from "./pipeline-target-support.ts";
import { readSourceFor } from "./scenario-discovery.ts";
import type { CanonicalResult, ScenarioDocument } from "./scenario-discovery.ts";

type Hooks = typeof hooks;
type Json = Record<string, any>;

/** What a control runs: hooks, and a rewrite of the decoded program, each applied by `run`; `applied` counts the mutant's effects. */
type Mutant = Readonly<{ hooks?: Hooks; program?: (program: Program) => Program; applied: () => number }>;
/** A mutant is built per run, so its counters start at zero. */
type MakeMutant = () => Mutant;

type Witness = Readonly<{
  label: string;
  program: Program;
  stimuli: ReadonlyArray<readonly [string, unknown]>;
  evidence: CanonicalResult;
  synchronousAfter: ReadonlySet<string>;
  effectInputs: ReadonlySet<string>;
}>;

async function witness(directory: string, name: string): Promise<Witness> {
  const base = path.join("scenarios/open-rows", directory, name);
  const scenario = JSON.parse(await readFile(path.join(projectRoot, `${base}.scenario.json`), "utf8")) as ScenarioDocument;
  const stimuli = scenario.stimuli as ReadonlyArray<Json>;
  const evidence = JSON.parse(await readFile(path.join(projectRoot, `${base}.cibseven-evidence.json`), "utf8")) as Json;
  const read = await readSourceFor(`${base}.scenario.json`, scenario.bpmn, scenario.profile);
  assert.equal(read.kind, "read", JSON.stringify(read));
  const decoded = decodeProgram((read as Extract<typeof read, { kind: "read" }>).program);
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  return {
    label: `${directory}/${name}`,
    program: decoded.value,
    stimuli: stimuli.map((stimulus) => {
      const parsed = stimulusFromJson(stimulus);
      assert.ok(parsed.ok, parsed.ok ? "" : parsed.refusal);
      return parsed.value;
    }),
    evidence: evidence["result"] as CanonicalResult,
    synchronousAfter: new Set(((evidence["producerObservations"]?.["mappingExecutions"] ?? []) as Json[])
      .map((run) => run["afterCommandId"] as string)),
    effectInputs: new Set(stimuli.filter((stimulus) => stimulus["kind"] === "effectResult")
      .map((stimulus) => stimulus["commandId"] as string)),
  };
}

/** The canonical result of `run.ts`'s scenario runner under `mutant`. */
function run(subject: Witness, mutant: Mutant): CanonicalResult {
  const program = mutant.program === undefined ? subject.program : mutant.program(subject.program);
  const trace: Json[] = [{ kind: "deployment", outcome: "committed" }];
  let state: State | null = null;
  let shown: Json[] = [];
  let outcome = "committed";
  for (const [index, [commandId, input]] of subject.stimuli.entries()) {
    const stepped = step(mutant.hooks ?? hooks, program, state, input as Parameters<typeof step>[3]);
    let failure: Failure;
    if (stepped.ok) {
      // As the runner does, a committed state whose observation fails fails its input.
      const observed = observationJson(program, stepped.value);
      if (observed.ok) {
        state = stepped.value;
        shown = [observed.value as Json];
        trace.push({ kind: "command", commandId, outcome: "committed" }, ...shown);
        continue;
      }
      failure = observed.failure;
    } else failure = stepped.failure;
    const record = recorded(failure);
    if (!record.ok) throw new Error(record.error);
    trace.push({ kind: "command", commandId, outcome: failureName(record.value), code: failureCode(record.value) }, ...shown);
    if (record.value.tag !== FailureTag.Rejected || index === subject.stimuli.length - 1) {
      outcome = failureName(record.value);
      break;
    }
  }
  return JSON.parse(JSON.stringify({ outcome: { kind: "semantic", outcome }, trace })) as CanonicalResult;
}

const registered: Mutant = { applied: () => 0 };

/** Where the retained evidence and the run under `mutant` first differ, `null` when they agree. */
function firstDifference(subject: Witness, mutant: Mutant): string | null {
  const folded = foldSynchronousEffects(run(subject, mutant), subject.evidence, {
    synchronousAfter: subject.synchronousAfter,
    effectInputs: subject.effectInputs,
  });
  const comparison = compareTargetResults(
    { target: DifferentialTarget.RetainedCibEvidence, result: subject.evidence },
    [{ target: DifferentialTarget.KernelTs, result: folded }],
  );
  if (comparison.kind === ComparisonKind.Refused) assert.fail(`${subject.label}: ${JSON.stringify(comparison)}`);
  return comparison.kind === ComparisonKind.Agreement ? null : disagreementLocation(comparison.disagreement);
}

/** The compared field a disagreement location names: what the README calls the command outcome, status, variable or open wait. */
function fieldOf(location: string): string {
  const member = /^trace\[\d+\]\.(\w+)/u.exec(location)?.[1];
  switch (member) {
    case "outcome": return "commandOutcome";
    case "status": return "processStatus";
    case "variables": return "variable";
    case "openWaits": return "openWait";
    default: return location;
  }
}

/** The registered kernel agrees with the retained evidence, and the competing behavior `make` disagrees at `field`. */
async function separates(directory: string, name: string, field: string, make: MakeMutant): Promise<void> {
  const subject = await witness(directory, name);
  assert.equal(firstDifference(subject, registered), null, `${subject.label}: the registered hooks disagree with the retained evidence`);
  const mutant = make();
  const location = firstDifference(subject, mutant);
  assert.ok(mutant.applied() > 0, `${subject.label}: the mutant never took effect`);
  assert.notEqual(location, null, `${subject.label}: the retained evidence does not separate the competing behavior`);
  assert.equal(fieldOf(location ?? ""), field, `${subject.label}: first difference at ${location}`);
}

/** An observation-limit pin: the retained evidence still agrees with the run under `make`, which took effect. */
async function cannotSeparate(directory: string, name: string, make: MakeMutant): Promise<void> {
  const subject = await witness(directory, name);
  assert.equal(firstDifference(subject, registered), null, `${subject.label}: the registered hooks disagree with the retained evidence`);
  const mutant = make();
  const location = firstDifference(subject, mutant);
  assert.ok(mutant.applied() > 0, `${subject.label}: the mutant never took effect`);
  assert.equal(location, null, `${subject.label}: the result now separates what its README says it cannot, at ${location}`);
}

/** The program's element or boundary identifier a source identifier names; a name no program holds fails the control. */
function elementId(program: Program, source: string): string {
  const found = program.elements.find((element) => elementHeader(element).origin.sourceId === source);
  if (found !== undefined) return elementHeader(found).id;
  const boundary = program.elements.flatMap((element) => [...(elementEnvelope(element)?.boundaries ?? [])] as Json[])
    .find((candidate) => candidate["sourceId"] === source);
  assert.ok(boundary !== undefined, `no element or boundary ${source}`);
  return boundary["id"] as string;
}

function flowId(program: Program, source: string): string {
  assert.ok(program.flows.some((flow) => flow.id === source), `no flow ${source}`);
  return source;
}

/**
 * An element that leaves by other flows: its `occurrence`th completion that names flows leaves by `flows` (`LeaveTag.Flows`
 * is what an Exclusive Gateway's choice and a completion under `ConditionOrder.beforeOutputs` resolve to), every such
 * completion when `occurrence` is null. An empty `flows` drops the branch: the token ends.
 */
const leavingBy = (element: string, flows: readonly string[], occurrence: number | null = null): MakeMutant => () => {
  let seen = 0;
  let count = 0;
  return {
    applied: () => count,
    hooks: {
      ...hooks,
      outflow: (ctx, found, leave, state) => {
        if (found.element !== elementId(ctx.program, element) || leave.tag !== LeaveTag.Flows || leave.selected.length === 0) {
          return hooks.outflow(ctx, found, leave, state);
        }
        seen += 1;
        if (occurrence !== null && seen !== occurrence) return hooks.outflow(ctx, found, leave, state);
        count += 1;
        return hooks.outflow(ctx, found, leaveFlows(flows.map((flow) => flowId(ctx.program, flow))), state);
      },
    },
  };
};

/** A converging gateway that treats the flow an arrival came on as its only incoming flow, so every arrival fires it. */
const joinOnArrival: MakeMutant = () => {
  let count = 0;
  return {
    applied: () => count,
    hooks: {
      ...hooks,
      arriveGateway: (ctx, header, payload, occurrence, state) => {
        if (occurrence.incoming === null || payload.incoming.length < 2) return hooks.arriveGateway(ctx, header, payload, occurrence, state);
        count += 1;
        return hooks.arriveGateway(ctx, header, { ...payload, incoming: [occurrence.incoming] }, occurrence, state);
      },
    },
  };
};

/** An Inclusive join that waits for every incoming flow, as a Parallel join does: PC-CF-04's "waiting forever for an unselected path". */
const waitsForEveryInput: MakeMutant = () => {
  let count = 0;
  return {
    applied: () => count,
    hooks: {
      ...hooks,
      arriveGateway: (ctx, header, payload, occurrence, state) => {
        if (payload.kind.tag !== GatewayKindTag.Inclusive || payload.incoming.length < 2) {
          return hooks.arriveGateway(ctx, header, payload, occurrence, state);
        }
        count += 1;
        return hooks.arriveGateway(ctx, header, { ...payload, kind: { tag: GatewayKindTag.Parallel } }, occurrence, state);
      },
    },
  };
};

/** `program` with the element `source` replaced by `change` of it. */
const editElement = (source: string, change: (element: Json) => Json) => (program: Program): Program => {
  const id = elementId(program, source);
  return { ...program, elements: program.elements.map((element) => elementHeader(element).id === id ? change(element as Json) as typeof element : element) };
};

/** An element whose `asyncBefore` mark is gone: the job it stood is crossed inside the command that left it (CIB-LIM-0139). */
const unmarked = (source: string): MakeMutant => () => {
  let count = 0;
  return {
    applied: () => count,
    program: (program) => editElement(source, (element) => {
      count += 1;
      return { ...element, payload: { ...element["payload"], envelope: { ...element["payload"]["envelope"], asyncBefore: false } } };
    })(program),
  };
};

/** A boundary of the element `host` that does not interrupt its host. */
const nonInterrupting = (host: string, boundary: string): MakeMutant => () => {
  let count = 0;
  return {
    applied: () => count,
    program: (program) => editElement(host, (element) => {
      const envelope = element["payload"]["envelope"] as Json;
      count += 1;
      return {
        ...element,
        payload: {
          ...element["payload"],
          envelope: {
            ...envelope,
            boundaries: (envelope["boundaries"] as Json[]).map((entry) => entry["id"] === boundary ? { ...entry, interrupting: false } : entry),
          },
        },
      };
    })(program),
  };
};

/** An interrupting Event Sub-Process whose start does not interrupt its parent. */
const nonInterruptingEventSubProcess = (source: string): MakeMutant => () => {
  let count = 0;
  return {
    applied: () => count,
    program: (program) => editElement(source, (element) => {
      count += 1;
      return { ...element, payload: { ...element["payload"], kind: { ...element["payload"]["kind"], interrupting: false } } };
    })(program),
  };
};

/** The program's profile option `name` set to `value`. */
const withOption = (name: string, value: string): MakeMutant => () => {
  let count = 0;
  return {
    applied: () => count,
    program: (program) => {
      count += 1;
      return { ...program, options: { ...program.options, [name]: value } };
    },
  };
};

/**
 * The `nth` instance the loop counts as completed, counted as ended without completing (Table 10.30's terminated), so the
 * completion condition never reads it: each ending a called instance reaches is counted `Counted` by the registered hook.
 */
const uncounted = (nth: number): MakeMutant => () => {
  let seen = 0;
  let count = 0;
  return {
    applied: () => count,
    hooks: {
      ...hooks,
      instanceCompleted: (ctx, body, occurrence, writes, completion, state) => {
        seen += 1;
        if (seen !== nth) return hooks.instanceCompleted(ctx, body, occurrence, writes, completion, state);
        count += 1;
        return hooks.instanceEnded(ctx, body, occurrence, state);
      },
    },
  };
};

/**
 * An Inclusive join that, once the work of `finished` has no open item, is offered again as if nothing upstream could
 * reach its empty inputs: a re-examination that counts no suspended position (DC19). Before that it behaves as the kernel,
 * so the start's own offers stay the registered ones.
 */
const reexaminedWithoutUpstream = (finished: string): MakeMutant => () => {
  let count = 0;
  return {
    applied: () => count,
    hooks: {
      ...hooks,
      arriveGateway: (ctx, header, payload, occurrence, state) => {
        const standing = parkedList(state.slots.parked);
        const working = itemList(state.openItems).some((item) => item.element === elementId(ctx.program, finished));
        if (payload.kind.tag !== GatewayKindTag.Inclusive || working || !standing.some((entry) => entry.occurrence === occurrence.id)) {
          return hooks.arriveGateway(ctx, header, payload, occurrence, state);
        }
        const filled = payload.incoming.filter((flow) => standing.some((entry) => entry.flow === flow && entry.scope === occurrence.scope));
        count += 1;
        // Two incoming flows keep the arrival a join's (a single flow passes the occurrence on and leaves its parked entry).
        return hooks.arriveGateway(ctx, header, { ...payload, incoming: [...filled, ...filled] }, occurrence, state);
      },
    },
  };
};

/** Boundaries of `host` armed at the clock of the job that stood the host (0), not at the clock of the job's run. */
const armedAtCreation = (host: string): MakeMutant => () => {
  let count = 0;
  return {
    applied: () => count,
    hooks: {
      ...hooks,
      openBegun: (ctx, occurrence, boundaries, opened, state) => {
        if (!boundaries || occurrence.element !== elementId(ctx.program, host)) return hooks.openBegun(ctx, occurrence, boundaries, opened, state);
        count += 1;
        const armed = hooks.openBegun(ctx, occurrence, boundaries, opened, { ...state, logicalTimeMs: 0 });
        return armed.ok ? { ok: true, value: { ...armed.value, logicalTimeMs: state.logicalTimeMs } } : armed;
      },
    },
  };
};

/** The decision's Integer output named `name` stored as a Java `Long`, the class the retained `Long` twins tell from `Integer`. */
const outputAsLong = (name: string): MakeMutant => () => {
  let count = 0;
  return {
    applied: () => count,
    hooks: {
      ...hooks,
      writeOutputs: (ctx, scope, writes, writer, state) => hooks.writeOutputs(ctx, scope, writes.map(([written, value]) => {
        if (written !== name || value.tag !== "int") return [written, value] satisfies Binding;
        count += 1;
        // The kernel's entry point exports no `IntClass`; its `Long` is the wire name "long" (`il/types/expression.ts`).
        return [written, { ...value, carrier: "long" } as unknown as Binding[1]] satisfies Binding;
      }), writer, state),
    },
  };
};


const claimRouting = "exclusive-choice-compositions";

test("PC-CF-02: a severe-only claim routed to the fraud or the large-claim branch opens that branch's wait", async () => {
  for (const flow of ["Flow_Fraud", "Flow_Large"]) {
    await separates(claimRouting, "claim-routing-severe-only", "openWait", leavingBy("RouteClaim", [flow]));
  }
});

test("PC-CF-02: a default-only claim routed to the fraud or the large-claim branch opens that branch's wait", async () => {
  for (const flow of ["Flow_Fraud", "Flow_Large"]) {
    await separates(claimRouting, "claim-routing-default-only", "openWait", leavingBy("RouteClaim", [flow]));
  }
});

test("PC-CF-02: the reversed source's winner, the severe candidate, is told from the original's, the large claim", async () => {
  await separates(claimRouting, "claim-routing-reversed-large-and-severe-true", "openWait", leavingBy("RouteClaim", ["Flow_Large"]));
});

test("observation limit: the Manual Task and the default Task merge, so severe and default are not told apart (exclusive-choice-compositions/README)", async () => {
  await cannotSeparate(claimRouting, "claim-routing-severe-only", leavingBy("RouteClaim", ["Flow_Standard"]));
  await cannotSeparate(claimRouting, "claim-routing-default-only", leavingBy("RouteClaim", ["Flow_Severe"]));
  await cannotSeparate(claimRouting, "claim-routing-reversed-large-and-severe-true", leavingBy("RouteClaim", ["Flow_Standard"]));
});

const splitOrder = "split-branch-order";

test("PC-BASIC-03: an Inclusive split that selects only the first-declared branch leaves its write, not the last-declared branch's", async () => {
  await separates(splitOrder, "inclusive-split-both-selected", "variable", leavingBy("Split", ["Flow_Zeta"]));
});

test("observation limit: the first-declared branch dropped leaves the last-declared write and the join's wait (split-branch-order/README)", async () => {
  await cannotSeparate(splitOrder, "inclusive-split-both-selected", leavingBy("Split", ["Flow_Alpha"]));
});

test("CIB-LIM-0139: a body whose job is crossed inside the start meets the Signal the start threw, so the instances do not wait", async () => {
  await separates("continuation-job-failure", "parallel-signal-crossing", "openWait", unmarked("Each"));
});

test("observation limit: a Signal thrown to no receiver and no throw at all coincide (continuation-job-failure/README)", async () => {
  await cannotSeparate("continuation-job-failure", "parallel-signal-crossing", leavingBy("Split", ["Flow_ToEach"]));
});

const callBodies = "multi-instance-call-activity";

test("PC-MI-12: each of two terminated called instances counts toward the completion condition that ends the body", async () => {
  for (const nth of [1, 2]) await separates(callBodies, "parallel-child-terminates", "openWait", uncounted(nth));
});

test("PC-MI-12: a Terminate ending and an uncaught Error ending each count toward the completion condition", async () => {
  for (const nth of [1, 2]) await separates(callBodies, "parallel-child-endings", "openWait", uncounted(nth));
});

test("observation limit: a first child that never waited and a first child cancelled with the body coincide (multi-instance-call-activity/README)", async () => {
  await cannotSeparate(callBodies, "parallel-child-terminates", leavingBy("Gateway_Ending", ["Flow_Ending_Terminate"], 1));
  await cannotSeparate(callBodies, "parallel-child-endings", leavingBy("Gateway_Ending", ["Flow_Ending_Terminate"], 1));
});

const unselected = "inclusive-join-compositions";

test("PC-CF-04: a join that fires at the first arrival opens Decide while Review B can still reach it", async () => {
  await separates(unselected, "unselected-path-selected-path", "openWait", joinOnArrival);
});

test("PC-CF-04: a join that waits for the unselected path never opens Decide after Review A", async () => {
  await separates(unselected, "unselected-path-unselected-then-parked", "openWait", waitsForEveryInput);
});

test("observation limit: Review B's route into the join or to its own End is not told apart (inclusive-join-compositions/README)", async () => {
  await cannotSeparate(unselected, "unselected-path-selected-path", leavingBy("RetryDecision", ["Flow_Closed"]));
  await cannotSeparate(unselected, "unselected-path-unselected-then-parked", leavingBy("RetryDecision", ["Flow_Retry"]));
});

const activation = "inclusive-join-activation";

test("PC-CF-04: a join that waits for the withdrawn or closed path never opens Decide after Review A", async () => {
  await separates(activation, "boundary-exit-withdrawn-then-parked", "openWait", waitsForEveryInput);
  await separates(activation, "boundary-path-closed-then-parked", "openWait", waitsForEveryInput);
});

test("PC-CF-04: a join offered again that counts no suspended position upstream opens Decide beside the compensation's wait", async () => {
  await separates(activation, "compensation-path-undo-then-decide", "openWait", reexaminedWithoutUpstream("ReviewA"));
});

test("observation limit: the route of the withdrawn or closed path and the direct branch's token are not told apart (inclusive-join-activation/README)", async () => {
  // The review's substitutions send a token along a flow declared for another source (`Flow_BDone` from the boundary,
  // `Flow_Escalated` from the host), which no model declares but a hook can take; the compared result still agrees.
  await cannotSeparate(activation, "boundary-exit-withdrawn-then-parked", leavingBy("Withdrawn", ["Flow_BDone"]));
  await cannotSeparate(activation, "boundary-path-closed-then-parked", leavingBy("ReviewB", ["Flow_Escalated"]));
  await cannotSeparate(activation, "compensation-path-undo-then-decide", leavingBy("SplitCase", ["Flow_ToA"]));
});

test("PC-TIMER-06: a boundary armed with the clock of the job's creation carries the wrong deadline after the run", async () => {
  await separates("timer-boundary-hosts", "job-host-deadline-from-run", "openWait", armedAtCreation("Review"));
});

test("PC-TIMER-06: a job host whose job is crossed arms its boundaries at the start", async () => {
  await separates("timer-boundary-hosts", "job-host-message-before-run", "openWait", unmarked("Review"));
});

test("observation limit: which End the Timer's or the Message's boundary leads to is not told apart (timer-boundary-hosts/README)", async () => {
  await cannotSeparate("timer-boundary-hosts", "job-host-deadline-from-run", leavingBy("Late", ["Flow_Withdrawn"]));
  await cannotSeparate("timer-boundary-hosts", "job-host-message-before-run", leavingBy("Withdrawn", ["Flow_Late"]));
});

const callReturn = "call-exceptional-return";

test("PC-SCOPE-06: a nested Reserve that books instead of reporting noCarrier opens no Reassign task", async () => {
  await separates(callReturn, "no-carrier-skips-nested-boundary", "openWait", leavingBy("Gateway_Outcome", ["Flow_Book_Booked"], 1));
});

test("PC-SCOPE-06: a Timer that does not interrupt the Call leaves the nested Reserve open", async () => {
  await separates(callReturn, "timer-interrupts-while-book-called", "openWait", nonInterrupting("CallActivity_Route", "Boundary_Route_Timeout"));
});

test("observation limit: the Spare's own outcome is not told apart (call-exceptional-return/README)", async () => {
  await cannotSeparate(callReturn, "no-carrier-skips-nested-boundary", leavingBy("Gateway_Outcome", ["Flow_Book_NoCarrier"], 2));
  await cannotSeparate(callReturn, "timer-interrupts-while-book-called", leavingBy("Gateway_Outcome", ["Flow_Book_NoCarrier"], 1));
});

test("PC-ERROR-03: a fork that drops the Review branch opens no Assess wait", async () => {
  await separates("error-multi-instance", "parallel-second-child-fails", "openWait", leavingBy("Gateway_Fork", ["Flow_Fork_Notify"]));
});

test("observation limit: the Notify branch's instances leave nothing the result carries (error-multi-instance/README)", async () => {
  await cannotSeparate("error-multi-instance", "parallel-second-child-fails", leavingBy("Gateway_Fork", ["Flow_Fork_Review"]));
});

test("CIB-EXT-0025: a delivery whose variable is not installed does not commit", async () => {
  await separates("delivery-targets", "host-non-interrupting-local", "commandOutcome", withOption("deliveryVariables", "mappedOnly"));
});

test("observation limit: the Host's and the Nudge's end are not told apart (delivery-targets/README)", async () => {
  await cannotSeparate("delivery-targets", "host-non-interrupting-local", leavingBy("Host", ["Flow_Nudge_NudgeEnd"]));
});

test("PC-AUTO-03: an Event Sub-Process that does not interrupt its parent leaves the Stage's contents and boundary open", async () => {
  await separates("event-subprocess-before-jobs", "nested-host-boundary", "openWait", nonInterruptingEventSubProcess("Amend"));
});

test("observation limit: the End the Stage and the esp-boundary-code, business-failure and interrupted-outputs routes lead to is not told apart", async () => {
  await cannotSeparate("event-subprocess-before-jobs", "nested-host-boundary", leavingBy("Stage", ["Flow_Cancelled_End"]));
  await cannotSeparate("error-catch-conditional-order", "esp-boundary-code", leavingBy("T", ["b1"]));
  await cannotSeparate("error-catch-conditional-order", "business-failure-enclosing", leavingBy("QB", ["f2"]));
  await cannotSeparate("error-catch-conditional-order", "interrupted-outputs-outer-conditional", leavingBy("OB", ["f2"]));
});

const hitPolicies = "business-rule-hit-policies";

test("PC-AUTO-07: a decision that does not run writes no result where the schedules' tables write one", async () => {
  for (const name of ["unique-single-match", "unique-no-match", "unique-absent-input", "first-no-match", "any-no-match", "not-compare-null-input"]) {
    await separates(hitPolicies, name, "variable", leavingBy("Select", ["Flow_NoPolicy"]));
  }
});

test("PC-AUTO-07: a single-result policy on no match writes a present Null, which a list policy's empty list is not", async () => {
  for (const name of ["unique-no-match", "first-no-match"]) await separates(hitPolicies, name, "variable", leavingBy("Select", ["Flow_ToGradeCollect"]));
});

test("PC-AUTO-07: two matching rules mapped to a list differ from the first match alone", async () => {
  for (const name of ["collect-overlap", "rule-order-overlap"]) await separates(hitPolicies, name, "variable", leavingBy("Select", ["Flow_ToGradeFirst"]));
});

test("PC-AUTO-07: no match mapped to a list is the empty list, not a single-result policy's Null", async () => {
  await separates(hitPolicies, "collect-no-match", "variable", leavingBy("Select", ["Flow_ToGradeFirst"]));
});

test("PC-AUTO-07: a decision without a result variable writes nothing, where one with a result variable writes it", async () => {
  await separates(hitPolicies, "no-result-variable", "variable", leavingBy("Select", ["Flow_ToGradeUnique"]));
});

test("PC-AUTO-07: a decision output stored as a Java Long flips the equals the next task reads", async () => {
  for (const name of ["output-number-contains-integer", "output-number-contains-long", "output-text-contains-integer", "output-text-contains-long"]) {
    await separates(hitPolicies, name, "openWait", outputAsLong("result"));
  }
});

test("observation limit: a table of another policy or entry form that gives the same value is not told apart (business-rule-hit-policies/README)", async () => {
  await cannotSeparate(hitPolicies, "unique-single-match", leavingBy("Select", ["Flow_ToGradeFirst"]));
  await cannotSeparate(hitPolicies, "unique-no-match", leavingBy("Select", ["Flow_ToGradeFirst"]));
  await cannotSeparate(hitPolicies, "unique-absent-input", leavingBy("Select", ["Flow_ToGradeFirst"]));
  await cannotSeparate(hitPolicies, "collect-overlap", leavingBy("Select", ["Flow_ToGradeRuleOrder"]));
  await cannotSeparate(hitPolicies, "collect-no-match", leavingBy("Select", ["Flow_ToGradeRuleOrder"]));
  await cannotSeparate(hitPolicies, "rule-order-overlap", leavingBy("Select", ["Flow_ToGradeCollect"]));
  await cannotSeparate(hitPolicies, "first-no-match", leavingBy("Select", ["Flow_ToGradeAnyAgree"]));
  await cannotSeparate(hitPolicies, "any-no-match", leavingBy("Select", ["Flow_ToGradeFirst"]));
  await cannotSeparate(hitPolicies, "no-result-variable", leavingBy("Select", ["Flow_NoPolicy"]));
  await cannotSeparate(hitPolicies, "output-number-contains-integer", leavingBy("Select", ["Flow_ToTextEntry"]));
  await cannotSeparate(hitPolicies, "output-number-contains-long", leavingBy("Select", ["Flow_ToTextEntry"]));
  await cannotSeparate(hitPolicies, "output-text-contains-integer", leavingBy("Select", ["Flow_ToNumberEntry"]));
  await cannotSeparate(hitPolicies, "output-text-contains-long", leavingBy("Select", ["Flow_ToNumberEntry"]));
});
