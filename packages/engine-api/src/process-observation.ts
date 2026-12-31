/**
 * Reading one process chain behind an opaque locator: its retained description and the kernel's canonical state
 * observation (`Kernel.Run.observationJson`), whose `openWaits` is `Kernel.Host`'s open-wait list with typed detail.
 * Every read distinguishes an ended chain (`closed`), a chain the host does not know (`unknown`), a host it could not
 * reach (`unavailable`) and a state that does not follow its contract (`unreadable`), which no repeated read mends.
 */
import {
  NotTakenError,
  inputUpdateId,
  readUntakenSteps,
  workflowClosed,
  workflowUnknown,
  ChainState,
  type HoldReason,
  type HoldReceived,
  type HostSnapshot,
  type ProcessDescription,
  type TaskObservation,
  type UntakenReading,
} from "@bpmn-lean/temporal-host/host";

import { commandIdentifierRefusal } from "./command-identifier.js";
import { member, occurrenceRoleOf, requireWireString, type EngineBinding, type EngineOccurrenceId, type JsonValue } from "./common.js";
import { engineProcessWorkflowId, reportUnanswered, type EngineHost } from "./host.js";
import { EngineObservationIntegrityError, engineObservation, type EngineObservedWaits } from "./open-waits.js";
import { engineProcessLocatorWorkflowId, type EngineProcessLocator } from "./process-locator.js";
import { retainedInstanceId } from "./start-dispatch.js";

/** One open wait of the canonical observation; `detail.kind` names the wait's detail form. */
export type EngineOpenWait = Readonly<{
  id: EngineOccurrenceId;
  definition: JsonValue | null;
  input: string | null;
  detail: Readonly<{ kind: string } & Record<string, JsonValue>>;
}>;

export type EngineStateObservation = Readonly<{
  instanceId: string;
  status: string;
  logicalTimeMs: number;
  variables: readonly EngineBinding[];
  openWaits: readonly EngineOpenWait[];
}>;

export enum ObservedKind {
  Running = "running",
  Closed = "closed",
  Unknown = "unknown",
  Unavailable = "unavailable",
  Unreadable = "unreadable",
}

/** One hold of one instance's life. A release names it whole, so it never reaches another life, hold or step. */
export type EngineHoldId = Readonly<{ life: string; number: number; occurrence: EngineOccurrenceId }>;

/**
 * A step that rests because the host could not commit what its attempt brought (`HostSnapshot.holds`): since when, why,
 * and what the attempt had brought. The rest of its instance goes on. `script` is present exactly when the step is a Script.
 */
export type EngineHeldStep = Readonly<{ id: EngineHoldId; atMs: number; reason: `${HoldReason}`; received: `${HoldReceived}`; script?: true }>;

export type Observed =
  | Readonly<{
      kind: ObservedKind.Running;
      workflowId: string;
      description: ProcessDescription;
      waits: EngineObservedWaits;
      /** What `asked` sees, of the state `waits` tell; `null` where nothing was asked or the task is not open. */
      values: JsonValue;
      /** Read after `waits`, so a step may be held, or released, that its waits show otherwise. */
      holds: readonly EngineHeldStep[];
      /** What `holds` was read from, itself after `description`. */
      snapshot: HostSnapshot;
    }>
  | Readonly<{ kind: ObservedKind.Unreadable; cause: EngineObservationIntegrityError }>
  | Readonly<{ kind: ObservedKind.Closed | ObservedKind.Unknown | ObservedKind.Unavailable }>;

/** The variables `names` as the User Task `task` sees them. */
export type AskedValues = Readonly<{ task: EngineOccurrenceId; names: readonly string[] }>;

/** The kernel's status name for an instance that has not ended (`Kernel.InstanceStatus.statusName`). */
export const running = "running";

/**
 * The open instance's description and state. One that ended or halted is closed even while its chain still runs for the
 * Signals it owes (`HostSnapshot.owed`), so the kernel's status and the halt decide, not Temporal's. A chain neither the engine nor its population started for
 * `processInstanceId`, or whose instance never committed a start, is unknown.
 */
export async function observeProcess(
  host: EngineHost, locator: EngineProcessLocator, processInstanceId: string, asked: AskedValues | null = null,
): Promise<Observed> {
  const workflowId = engineProcessLocatorWorkflowId(locator);
  requireWireString(processInstanceId, "processInstanceId");
  try {
    return await observedOf(await host.processes.describe(workflowId), processInstanceId, () => asked === null
      ? host.processes.observation(workflowId).then((state) => ({ state, values: null }))
      : host.processes.taskObservation(workflowId, asked.task, asked.names), () => host.processes.hostView(workflowId));
  } catch (error) {
    return unanswered(host, error);
  }
}

/** What `description` and the answers to the two further questions tell, each asked only where the one before leaves it open; a damaged state is thrown. */
export async function observedOf(
  description: ProcessDescription | null, processInstanceId: string, state: () => Promise<TaskObservation>, hostView: () => Promise<HostSnapshot>,
): Promise<Observed> {
  if (description === null || retainedInstanceId(description.memo) !== processInstanceId) return { kind: ObservedKind.Unknown };
  if (description.chain !== ChainState.Running) return { kind: ObservedKind.Closed };
  const read = await state();
  if (read.state === null) return { kind: ObservedKind.Unknown };
  // Read whole before anything is concluded from it: a damaged state proves no end.
  const waits = engineObservation(read.state);
  if (waits.status !== running) return { kind: ObservedKind.Closed };
  // Asked second: a halt is never taken back, so an instance without one now had none when its state was read.
  const snapshot = await hostView();
  if (snapshot.halt !== null) return { kind: ObservedKind.Closed };
  return { kind: ObservedKind.Running, workflowId: description.workflowId, description, waits, values: read.values, holds: heldSteps(snapshot), snapshot };
}

/** What a question of `observedOf` that failed leaves to be told; a lost answer is reported. */
export function unanswered(host: EngineHost, error: unknown): Observed {
  if (error instanceof EngineObservationIntegrityError) return { kind: ObservedKind.Unreadable, cause: error };
  reportUnanswered(host, error);
  return { kind: ObservedKind.Unavailable };
}

/** The holds of `snapshot`, each named by the life that same snapshot tells. */
function heldSteps({ firstRunId, holds }: HostSnapshot): readonly EngineHeldStep[] {
  return holds.map(({ number, occurrence, ...rest }) => ({ id: { life: firstRunId, number, occurrence }, ...rest }));
}

/**
 * How long the question that confirms untaken steps may take. The engine client sets no deadline, and the readers of a list
 * give the whole instance up after 5 and 7.5 seconds, its incidents included, so this one ends well before. A judgement.
 */
export const confirmationLimitMs = 2_000;

/**
 * The steps of the instance `observed` that no Worker has taken for `untakenAfterMs`, at `nowEpochMs` of this process. Not
 * having learned it takes nothing else from the reading: it is `known: false`, never an empty answer that would pass for none.
 */
export async function untakenSteps(host: EngineHost, observed: Extract<Observed, { kind: ObservedKind.Running }>, nowEpochMs: number): Promise<UntakenReading> {
  const { workflowId, description, snapshot } = observed;
  try {
    return await readUntakenSteps(description.pending, snapshot, description.taskQueue, nowEpochMs, async () => {
      const again = await within(confirmationLimitMs, host.processes.describe(workflowId));
      return again?.chain === ChainState.Running ? again.pending : undefined;
    });
  } catch (error) {
    reportUnanswered(host, error);
    return { known: false, untaken: [] };
  }
}

/** The answer, or a failure once it has taken longer than `limitMs`; an answer after that is dropped. */
export async function within<Answer>(limitMs: number, answer: Promise<Answer>): Promise<Answer> {
  let timer: ReturnType<typeof setTimeout> | undefined;
  const late = new Promise<never>((_resolve, reject) => {
    timer = setTimeout(() => { reject(new Error(`no answer within ${String(limitMs)} ms`)); }, limitMs);
  });
  try {
    return await Promise.race([answer, late]);
  } finally {
    clearTimeout(timer);
  }
}

export function sameOccurrence(left: EngineOccurrenceId, right: EngineOccurrenceId): boolean {
  return left.processInstanceId === right.processInstanceId && left.elementId === right.elementId &&
    left.activation === right.activation && left.role === right.role;
}

export function requireOccurrence(value: EngineOccurrenceId, name: string): EngineOccurrenceId {
  if (typeof value.processInstanceId !== "string" || typeof value.elementId !== "string" ||
      !Number.isSafeInteger(value.activation) || value.activation < 0) {
    throw new TypeError(`${name} must be an occurrence identity`);
  }
  const role = occurrenceRoleOf(value, name);
  return {
    processInstanceId: value.processInstanceId, elementId: value.elementId, activation: value.activation, ...(role === undefined ? {} : { role }),
  };
}

/**
 * A command's verdict as Product 2 records it: the kernel's outcome; the chain having ended before it arrived, with
 * the instance's final status (`null` when the ended chain's state could not be read, and still `running` after a halt,
 * which the result does not name); no chain the host can describe holding the instance at that address
 * (`processUnknown`), never started, no longer retained or the address of another one, which says nothing about the
 * instance's fate; or the chain having no room for the command at that moment, or moving on to a new Run each time it was
 * sent (`notTaken`, `code` names what was full or is `host.chain.movedOn` or `host.worker.inputSkipped`), and remembering no commit of it. A chain that
 * does remember one gives no verdict but owes an answer, which is thrown as a lost one, as when it cannot be asked. `notTaken` speaks of this
 * submission: an earlier one whose answer was lost may have committed in a chain whose memory of it yielded. A refusal that
 * came while an earlier transmission of the command may still be taken is thrown as a lost answer too.
 */
export type EngineCommandResult =
  | Readonly<{ kind: "semantic"; commandId: string; outcome: string; code: string | null }>
  | Readonly<{
      kind: "processClosed";
      commandId: string;
      receipt: Readonly<{ processInstanceId: string; status: string | null }>;
    }>
  | Readonly<{ kind: "processUnknown"; commandId: string; processInstanceId: string }>
  | Readonly<{
      kind: "notTaken";
      commandId: string;
      code: string;
      /** There only where the chain takes no input before a service that it waits for answers. */
      waitsForService?: true;
    }>;

/**
 * Submits one command stimulus to the chain behind `locator`, under the name of its content: sent again, by a caller who
 * never got the answer or by a second one, it is told the first answer, its instance ended since or not. So it is asked
 * nothing beforehand, and every input the engine API sends an instance goes through here. That holds for as long as the
 * chain remembers the input: its memory is bounded (`input-ledger.ts`), and one that yielded is judged as a new one when a
 * later call sends it, so its refusal is no proof that an earlier submission did not commit. A locator of another instance
 * than `processInstanceId` sends nothing: an instance's address derives from its identity, so no chain need be asked. A
 * lost answer is thrown, and so is one still owed; a command the chain had no room for is `notTaken`. From
 * `sendBeforeEpochMs` on nothing is sent any more (`ProcessHost.command`), `Infinity` for a caller nobody takes over from
 * or whose successor reckons with a late arrival; it says at the call which of the two it is.
 *
 * Under an identifier over the bound (`command-identifier.ts`) nothing is sent, and the chain is not asked either whether it
 * took such a command from an earlier version: that refusal too is no proof that none committed.
 */
export async function submitCommand(
  host: EngineHost,
  locator: EngineProcessLocator,
  processInstanceId: string,
  stimulus: Readonly<{ commandId: string } & Record<string, JsonValue>>,
  sendBeforeEpochMs: number,
): Promise<EngineCommandResult> {
  const workflowId = engineProcessLocatorWorkflowId(locator);
  const unknown = { kind: "processUnknown", commandId: stimulus.commandId, processInstanceId } as const;
  if (workflowId !== engineProcessWorkflowId(host.population.population, processInstanceId)) return unknown;
  const refusal = commandIdentifierRefusal(stimulus.commandId);
  if (refusal !== null) return { kind: "semantic", commandId: stimulus.commandId, outcome: "rejected", code: refusal.code };
  let result;
  try {
    result = await host.processes.command(workflowId, stimulus, inputUpdateId("command", stimulus), sendBeforeEpochMs);
  } catch (error) {
    if (error instanceof NotTakenError) return { kind: "notTaken", commandId: stimulus.commandId, code: error.code, ...(error.waitsForService ? { waitsForService: true } : {}) };
    throw error;
  }
  if (result.outcome === "rejected" && result.code === workflowClosed) {
    return closed(host, workflowId, stimulus.commandId, processInstanceId);
  }
  if (result.outcome === "rejected" && result.code === workflowUnknown) return unknown;
  return { kind: "semantic", commandId: stimulus.commandId, outcome: result.outcome, code: result.code };
}

/** The receipt of a command that found the chain ended, with the final status its last state records. */
export async function closed(host: EngineHost, workflowId: string, commandId: string, processInstanceId: string):
  Promise<Extract<EngineCommandResult, { kind: "processClosed" }>> {
  let observed: unknown = null;
  try {
    observed = member(await host.processes.observation(workflowId), "status");
  } catch (error) {
    reportUnanswered(host, error);
  }
  return { kind: "processClosed", commandId, receipt: { processInstanceId, status: typeof observed === "string" ? observed : null } };
}
