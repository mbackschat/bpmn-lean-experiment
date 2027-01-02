/**
 * The closure law of `flow.concurrentWrite` (issue #99) over every discovered admitted scenario: admission's closure
 * walk (`closureReach`, the walk `admission/flow/closure.ts` refuses racing branches with, ascending out of Scopes and called
 * processes) reaches every occurrence one committed input begins, in the instance and in the called instances its Calls
 * start (issue #219), and counts every name the closure writes once the input's own installation is done. A closure the
 * walk under-counts would let a standards-profile model whose result depends on branch order be admitted.
 *
 * The run is the oracle: each committed input of each scenario is stepped with the kernel's hooks, `written` observed,
 * and the walk begun where the input lands: for a start, where the kernel says the chosen start lands (`startLanding`:
 * the start and the root level's Conditional Event Sub-Processes, which the instance's start evaluates before the start
 * begins, or nowhere when the start stands its job); for any other input the elements the first transition begins, the
 * occurrence the input completes (none for `setVariables`, `removeVariables` or `cancelIncidentProcess`), or, for a
 * job's run, where the kernel says that run lands (`jobLanding`: an element its run begins afresh is entered, so a
 * standing Event Sub-Process's or Sub-Process's interior is walked), the Event Sub-Process whose start it fires, every
 * join parked before it, and every Conditional catch when it writes itself. Writes before the first
 * transition that begins or ends an occurrence are the input's own installation, which no branch makes.
 *
 * The walk also guards what no law of the frame rule proves (R-49): that the frame of a framed Activity stands while the
 * Activity waits. A frame that left early would lose a local without a refusal (`localPlace` in `feature/work.ts`).
 */
import assert from "node:assert/strict";
import { test } from "node:test";
import { isDeepStrictEqual } from "node:util";

import {
  OpenKindTag,
  ScopeKindTag,
  decodeProgram,
  elementActivity,
  elementHeader,
  elementScope,
  firingStimulusFromJson,
  hooks,
  itemList,
  jobPhaseView,
  openItemAttachedTo,
  parkedList,
  programBoundary,
  programElement,
  programFramesElement,
  programTarget,
  scopeList,
  step,
  type Program,
  type State,
} from "@bpmn-lean/kernel";
import { VisitTag, admit, closureReach, conditionalCatches, jobLanding, startLanding, type Visit } from "@bpmn-lean/kernel/admission";

import { pipelineTestTimeoutMs } from "../../../scripts/pipeline-budget.ts";
import { DiscoveredKind, discoverScenarios, scenarioKernelInput } from "./scenario-discovery.ts";

type Write = Readonly<{ name: string }>;
type Transition = Readonly<{
  cause: Readonly<{ tag: string }>;
  started: ReadonlyArray<Readonly<{ occurrence: Readonly<{ element: string; processInstanceId: string }> }>>;
  ended: ReadonlyArray<unknown>;
}>;
type Observed = State & Readonly<{ journal: readonly Transition[]; instanceId: string }>;

/** The visit that begins or, with `completes`, completes `id`, an element, or fires it, a boundary; `null` for neither. */
function begun(program: Program, id: string, completes: boolean): Visit | null {
  const element = programElement(program, id);
  if (element !== null) return completes ? { tag: VisitTag.Completes, element } : { tag: VisitTag.Enters, element };
  const boundary = programBoundary(program, id);
  return boundary === null ? null : { tag: VisitTag.Fires, boundary: boundary[1] };
}

/**
 * Where the run of a job at `id` that `before` holds lands (`jobLanding`), read off the phase of each job item there, or
 * `null` where `before` holds none: the input fires another item.
 */
function jobRun(program: Program, before: State | null, id: string): Visit[] | null {
  const jobs = before === null ? [] : itemList(before.openItems).flatMap((item) =>
    item.element === id && item.kind.tag === OpenKindTag.Job ? [item.kind.detail.phase] : []);
  return jobs.length === 0 ? null : jobs.flatMap((phase) => jobLanding(program, id, jobPhaseView(phase).beginsAfresh));
}

/** The Event Sub-Process whose start `id` is, as begun. */
function eventSubProcess(program: Program, id: string): Visit | null {
  const element = programElement(program, id);
  const parent = element === null ? null : elementHeader(element).parent;
  const enclosing = parent === null ? null : programElement(program, parent);
  const scope = enclosing === null ? null : elementScope(enclosing);
  return enclosing !== null && scope !== null && scope[1].kind.tag === ScopeKindTag.EventSubProcess
    ? { tag: VisitTag.Enters, element: enclosing }
    : null;
}

/**
 * The own waits of framed Activities in `state`, counted, and those whose occurrence owns no standing scope occurrence. A
 * job stands before its Activity begins or after it left, so it is no wait of the Activity.
 */
function framedWaits(program: Program, state: State): Readonly<{ waits: number; frameless: readonly string[] }> {
  const framed = itemList(state.openItems).filter((item) => {
    const element = programElement(program, item.element);
    return item.kind.tag !== OpenKindTag.Job && openItemAttachedTo(item) === null && element !== null &&
      elementActivity(element) !== null && programFramesElement(program, element);
  });
  const frames = scopeList(state.scopes).filter((entry) => entry.calledInstance === null).map((entry) => entry.occurrence);
  return {
    waits: framed.length,
    frameless: framed.filter((item) => !frames.some((owner) => isDeepStrictEqual(owner, item.id.occurrence))).map((item) => item.element),
  };
}

test("admission's closure walk reaches every occurrence and counts every write of every committed input's closure, and a framed Activity waits beside its frame", {
  timeout: pipelineTestTimeoutMs(),
}, async () => {
  const violations: string[] = [];
  let closures = 0;
  let waits = 0;
  for (const scenario of await discoverScenarios()) {
    if (scenario.kind !== DiscoveredKind.Scenario) continue;
    const input = await scenarioKernelInput(scenario.relativePath, scenario.document.bpmn, scenario.document.profile);
    if (input.kind === "refused") continue;
    const decoded = decodeProgram(input.program);
    if (!decoded.ok || admit(decoded.value) !== null) continue;
    const program = decoded.value;
    let state: Observed | null = null;
    for (const item of scenario.document.stimuli) {
      const stimulus = firingStimulusFromJson(item);
      if (!stimulus.ok) break;
      const [command, firing] = stimulus.value;
      const log: Array<readonly [number, Write]> = [];
      const observed = {
        ...hooks,
        written: (ctx: Parameters<typeof hooks.written>[0], writes: readonly Write[], after: Observed) => {
          for (const write of writes) log.push([after.journal.length - 1, write]);
          return hooks.written(ctx, writes as Parameters<typeof hooks.written>[1], after);
        },
      } as typeof hooks;
      const before: Observed | null = state;
      const outcome = step(observed, program, before, firing);
      if (!outcome.ok) continue;
      state = outcome.value as Observed;
      const framed = framedWaits(program, state);
      waits += framed.waits;
      violations.push(...framed.frameless.map((id) => `${scenario.relativePath} ${command}: ${id} waits without its frame`));
      const journal = state.journal;
      if (journal.length === 0) continue;
      closures += 1;
      const origins: Visit[] = [];
      if (firing.tag === "start") {
        // The input's transition names the start the kernel chose (`chooseStart`); an interrupting root Conditional
        // start leaves it unbegun, so what the transition began cannot say where the start landed.
        const chosen = journal[0]!.element;
        if (chosen !== null) origins.push(...startLanding(program, chosen));
      } else {
        for (const fact of journal[0]!.started) {
          const visit = begun(program, fact.occurrence.element, false);
          if (visit !== null) origins.push(visit);
        }
      }
      const action = firing.tag === "command" ? firing.payload.action.tag : null;
      const landing = firing.tag === "start" || firing.tag === "cancelInstance" ? null
        : firing.tag === "command" ? (firing.payload.subject.tag === "occurrence" ? firing.payload.subject.ref.element : null)
        : firing.payload.occurrence.element;
      const espStart = landing === null ? null : eventSubProcess(program, landing);
      if (espStart !== null) origins.push(espStart);
      for (const parked of before === null ? [] : parkedList(before.slots.parked)) {
        const join = programTarget(program, parked.flow);
        const visit = join === null ? null : begun(program, join, true);
        if (visit !== null && visit.tag === VisitTag.Completes) origins.push(visit);
      }
      if (log.length > 0 || action === "setVariables" || action === "removeVariables") origins.push(...conditionalCatches(program));
      const job = landing !== null && firing.tag === "timerFire" && firing.payload.occurrence.role === "job"
        ? jobRun(program, before, landing) : null;
      if (job !== null) origins.push(...job);
      else if (landing !== null && action !== "setVariables" && action !== "removeVariables" && action !== "cancelIncidentProcess") {
        const visit = begun(program, landing, true);
        if (visit !== null) origins.push(visit);
      }
      const reach = closureReach(program, origins);
      const where = `${scenario.relativePath} ${command}`;
      for (const transition of journal) {
        for (const fact of transition.started) {
          const id = fact.occurrence.element;
          if (!reach.reached.includes(id)) {
            violations.push(`${where}: begins ${id} unreached`);
          }
        }
      }
      const installed = journal.findIndex((transition) => transition.started.length > 0 || transition.ended.length > 0);
      const { writes } = reach.footprint;
      for (const [index, write] of log) {
        const transition = journal[index];
        if (transition === undefined || transition.cause.tag === "input" || installed === -1 || index < installed) continue;
        if (!writes.all && !writes.names.includes(write.name) && !reach.locals.includes(write.name)) {
          violations.push(`${where}: writes ${write.name} uncounted`);
        }
      }
    }
  }
  assert.ok(closures > 0, "no closure was walked");
  assert.ok(waits > 0, "no framed Activity waited");
  assert.deepEqual(violations, []);
});
