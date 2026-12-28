/**
 * The probe program of the cost-witness test (`cost-witness.test.ts`), run in its own process under the cost-witness build
 * (`COST_WITNESS=<witness> node --import ./cost-witness.ts`): `cost-witness-run.ts <witness> <n>...` grows the witness's
 * family to each size `n` in turn (the sizes ascending, each reached from the state before), and at each runs the one probe
 * command on the real kernel and then with each mutant of the witness switched on, and prints a `Run` as JSON.
 *
 * Only the probe command is counted: the count restarts just before it. The setup's last command, at each size, is a `Warm`
 * command that does nothing: the first command after a commit that parks N arrivals offers each of the commit's renamed
 * arrivals again (`State.offerSeed`, DC14), a one-time cost of the commit that parked them which the probe must not pay.
 * A state is immutable, so each probe runs on the state the setup reached, once per mutant and twice per kernel: the two
 * counts of a kernel must be equal (the count is deterministic), or the run fails.
 */
import { createHash } from "node:crypto";

// guard-exception(16): harness: counts operations on the built TypeScript kernel and asserts no semantic answer
import {
  decodeProgram, heldList, itemList, multiInstanceList, occurrenceList, orderedEntries, parkedList, runStep, scopeList, stimulusFromJson, variablesList,
} from "@bpmn-lean/kernel";
import type { Program, State } from "@bpmn-lean/kernel";

import { counted, type Count, operations, restart } from "./cost-witness-count.ts";
import * as models from "./cost-witness-models.ts";
import { activate, loadRecount } from "./cost-witness-scan.ts";
import { mutants, type WitnessId, witnesses } from "./cost-witness-table.ts";
import { catalogProfile, cibCumulativeProfile, readCaseKernelProgram } from "./kernel-program.ts";

/** What one probe counted: the count, its `operations`, and the micro-steps the probe's input committed. */
export type Measured = Readonly<{ count: Count; operations: number; microSteps: number }>;

/** What the probes measured at one family size: each family's size before them, the real kernel and each mutant. */
export type Probe = Readonly<{ n: number; sizes: Readonly<Record<string, number>>; real: Measured; mutants: Readonly<Record<string, Measured>> }>;

export type Run = Readonly<{ witness: WitnessId; probes: readonly Probe[] }>;

const defaultProfile = cibCumulativeProfile();

const integer = (name: string, value: number): unknown => ({ name, value: { kind: "integer", value } });
const start = (n: number): unknown => ({ kind: "start", commandId: "start", instanceId: "Instance_1", variables: [integer("n", n)] });
const complete = (commandId: string, processInstanceId: string, elementId: string, activation: number): unknown => (
  { kind: "command", commandId, occurrence: { processInstanceId, elementId, activation }, action: { kind: "completeUserTask", values: [] } });

const fail = (commandId: string, processInstanceId: string, elementId: string, activation: number): unknown => (
  { kind: "effectResult", commandId, occurrence: { processInstanceId, elementId, activation }, outcome: { kind: "technicalFailure" } });

const setValue = (commandId: string, processInstanceId: string, elementId: string, activation: number, name: string, value: number): unknown => (
  { kind: "command", commandId, occurrence: { processInstanceId, elementId, activation }, action: { kind: "setVariables", values: [integer(name, value)] } });

/**
 * A witness's script: its model, the members each `Add` makes (the start variable `n`), and its probe. `null` for `queue`,
 * whose probe is the start itself and whose family is the queue the start's closure fills.
 */
type Script = Readonly<{ model: string; perAdd: number; probe: unknown; profile?: string }> | null;

const scripts: Readonly<Record<WitnessId, Script>> = {
  subtree: { model: models.subtreeModel, perAdd: 16, probe: complete("probe", "Instance_1", "CKill", 1) },
  held: { model: models.heldModel, perAdd: 32, probe: complete("probe", "Instance_1", "CKill", 1) },
  parked: { model: models.parkedModel, perAdd: 32, probe: complete("probe", "Instance_1", "CKill", 1) },
  record: { model: models.recordModel, perAdd: 8, probe: complete("probe", "Instance_1", "CKill", 1) },
  called: { model: models.calledModel, perAdd: 16, probe: complete("probe", "call:10:Instance_1:4:Cell:1", "Sign", 1) },
  cleared: { model: models.clearedModel, perAdd: 16, probe: complete("probe", "Instance_1", "CKill", 1) },
  attached: { model: models.attachedModel, perAdd: 16, probe: complete("probe", "Instance_1", "Work", 1) },
  items: { model: models.itemsModel, perAdd: 1, probe: complete("probe", "Instance_1", "Spawn", 1) },
  frames: { model: models.framesModel, perAdd: 1, probe: complete("probe", "Instance_1", "Cell", 1) },
  release: { model: models.releaseModel, perAdd: 16, probe: setValue("probe", "Instance_1", "CWork", 1, "Property_Ctx", 1) },
  ordered: { model: models.orderedModel, perAdd: 16, probe: complete("probe", "Instance_1", "SWork", 1), profile: catalogProfile([], ["CIB-OP-0016"]) },
  rekind: { model: models.rekindModel, perAdd: 1, probe: fail("probe", "Instance_1", "Cell", 1) },
  elements: { model: models.elementsModel, perAdd: 16, probe: setValue("probe", "Instance_1", "SWait", 1, "Property_Own", 5) },
  reach: { model: models.reachModel, perAdd: 1, probe: complete("probe", "Instance_1", "Cell", 1) },
  retained: { model: models.retainedModel, perAdd: 1, probe: complete("probe", "Instance_1", "CWork", 1) },
  queue: null,
};

/** The size of each family of a state, read through the kernel's public accessors. */
const familySizes: Readonly<Record<string, (state: State) => number>> = {
  scopes: (state) => scopeList(state.scopes).length,
  occurrences: (state) => occurrenceList(state.occurrences).length,
  parked: (state) => parkedList(state.slots.parked).length,
  held: (state) => heldList(state.slots.held).length,
  multiInstances: (state) => multiInstanceList(state.slots.multiInstances).length,
  openItems: (state) => itemList(state.openItems).length,
  variables: (state) => variablesList(state.variables).length,
  scopeOrdinals: (state) => orderedEntries(state.scopeOrdinals).length,
  occurrenceOrdinals: (state) => orderedEntries(state.occurrenceOrdinals).length,
  busyCount: (state) => orderedEntries(state.busyCount).length,
  calledIn: (state) => orderedEntries(state.calledIn).length,
  instances: (state) => orderedEntries(state.slots.instances).length,
  activations: (state) => orderedEntries(state.activations).length,
  attached: (state) => orderedEntries(state.attached).length,
  refs: (state) => orderedEntries(state.refs).length,
  elementItems: (state) => Math.max(0, ...orderedEntries(state.elements).map(([, items]) => orderedEntries(items).length)),
  retained: (state) => orderedEntries(state.slots.compensation.retained).length,
  reachPositions: (state) => Math.max(0, ...orderedEntries(state.reachIn).map(([, keys]) => orderedEntries(keys).reduce((total, [, count]) => total + count, 0))),
};

async function programOf(model: string, id: WitnessId, profile = defaultProfile): Promise<Program> {
  const bytes = new TextEncoder().encode(model);
  const sha256 = createHash("sha256").update(bytes).digest("hex");
  const read = JSON.parse(JSON.stringify(await readCaseKernelProgram({ relativePath: `cost-witness-${id}.bpmn`, bytes, sha256, overlay: null }, profile))) as unknown;
  const decoded = decodeProgram(read);
  if (!decoded.ok) throw new Error(`cost witness ${id}: ${decoded.refusal}`);
  return decoded.value;
}

/** The state after the stimulus `json`; a command that does not commit fails the witness, as it would not measure its probe. */
function commit(program: Program, state: State | null, json: unknown): State {
  const decoded = stimulusFromJson(json);
  if (!decoded.ok) throw new Error(`cost witness stimulus: ${decoded.refusal}`);
  const stepped = runStep(program, state, decoded.value[1], null);
  if (!stepped.ok) throw new Error(`cost witness command ${decoded.value[0]} did not commit: ${JSON.stringify(stepped.failure)}`);
  return stepped.value;
}

/** The count of the probe `json` on `state` under the mutant `name` (`""` for the kernel), taken twice: equal, or the count is not deterministic. */
function measure(program: Program, state: State | null, json: unknown, name: string): Measured {
  activate(name);
  const once = (): Measured => {
    restart();
    const committed = commit(program, state, json);
    const count = counted();
    return { count, operations: operations(count), microSteps: committed.journal.length };
  };
  const first = once();
  const second = once();
  activate("");
  if (JSON.stringify(first) !== JSON.stringify(second)) throw new Error(`the count of mutant ${JSON.stringify(name)} is not deterministic: ${JSON.stringify([first, second])}`);
  return first;
}

async function run(id: WitnessId, sizes: readonly number[]): Promise<Run> {
  const script = scripts[id];
  await loadRecount();
  const names = Object.keys(mutants).filter((name) => mutants[name]!.witness === id);
  const probes: Probe[] = [];
  if (script === null) {
    for (const n of sizes) {
      const program = await programOf(models.queueModel(n), id);
      probes.push({ n, sizes: {}, real: measure(program, null, start(0), ""), mutants: Object.fromEntries(names.map((name) => [name, measure(program, null, start(0), name)])) });
    }
    return { witness: id, probes };
  }
  const program = await programOf(script.model, id, script.profile);
  let state = commit(program, null, start(script.perAdd));
  let [added, warmed] = [0, 0];
  for (const n of sizes) {
    for (; added * script.perAdd < n; added += 1) state = commit(program, state, complete(`add${String(added + 1)}`, "Instance_1", "Add", added + 1));
    warmed += 1;
    state = commit(program, state, complete(`warm${String(warmed)}`, "Instance_1", "Warm", warmed));
    probes.push({
      n, sizes: Object.fromEntries(witnesses[id].families.map((name) => [name, familySizes[name]!(state)])), real: measure(program, state, script.probe, ""),
      mutants: Object.fromEntries(names.map((name) => [name, measure(program, state, script.probe, name)])),
    });
  }
  return { witness: id, probes };
}

if (import.meta.main) {
  const [id, ...sizes] = process.argv.slice(2);
  if (id === undefined || !Object.hasOwn(witnesses, id) || sizes.length === 0) throw new TypeError("usage: cost-witness-run.ts <witness> <n>...");
  process.stdout.write(`${JSON.stringify(await run(id as WitnessId, sizes.map(Number)))}\n`);
}
