/** The order in which the engine is asked for pending versions: by process and version, and a called process before its caller. */
import type { DefinitionVersionRegistrar } from "@bpmn-lean/platform-engine-gateway";

import { DefinitionCallsUnfitError, PendingVersionUnreadableError, versionReplacedCode } from "./contracts.js";
import type {
  DefinitionEngineRegistrationRepository, DefinitionMetadata, DefinitionNumberRepository, DefinitionRepository, PendingDefinitionReference, PendingProcesses, StoredProcesses, UnfitCall,
} from "./contracts.js";
import { readPendingVersion, type EngineAnswer } from "./definition-engine-registration.js";

/** How long the engine has to tell whether it has a version that a later one passed. */
const recordAskedMs = 5_000;

export type RegistrationOrderOwners = Readonly<{
  definitions: Pick<DefinitionRepository, "get"> & Pick<DefinitionEngineRegistrationRepository, "listPendingEngineRegistrations" | "pendingProcesses"> &
    Pick<DefinitionNumberRepository, "storedNumbers">;
  engine: Pick<DefinitionVersionRegistrar, "recordedVersion">;
  /** Asks the engine for one version (`registerRetainedDefinitionVersion`). */
  ask: (definition: DefinitionMetadata) => Promise<EngineAnswer>;
  record: (definition: DefinitionMetadata, answer: EngineAnswer) => Promise<void>;
}>;

/**
 * Registers the pending versions of one process in version order, those up to `through` where it is given, and answers the calls that
 * keep a version of them back. The engine makes the version it takes last a process's current one, so a version is asked for only after
 * every earlier one was answered; a failure that is no answer is thrown, and stops there.
 *
 * A version kept back by what it calls holds up no later one: its sender may have sent that very one to be rid of the call. Once a later
 * one is registered the earlier can come no more, as it would take its place, so it ends as refused (`versionReplacedCode`), and only
 * then. `beforeEach` is told each version before its turn.
 */
export async function registerInVersionOrder(
  { definitions, engine, ask, record }: RegistrationOrderOwners, processId: string, through?: number, beforeEach: (version: PendingDefinitionReference) => void = () => undefined,
): Promise<ReadonlyMap<number, DefinitionCallsUnfitError>> {
  const kept = new Map<number, Readonly<{ definition: DefinitionMetadata; error: DefinitionCallsUnfitError }>>();
  const pending = (await definitions.listPendingEngineRegistrations(processId)).filter(({ version }) => version === null || through === undefined || version <= through);
  const [first] = pending;
  if (first === undefined) return new Map();
  const readable = async (reference: PendingDefinitionReference): Promise<DefinitionMetadata> =>
    await readPendingVersion(definitions, reference).catch((error: unknown) => { throw new PendingVersionUnreadableError(error); });
  // One of no usable number comes first; it may be the version of any place, so nothing of its process is asked for.
  if (first.version === null) {
    beforeEach(first);
    await readable(first);
  }
  const waiting = await definitions.pendingProcesses();
  const { all, refused } = await definitions.storedNumbers(processId);
  const open = new Set(waiting.filter((other) => other.processId === processId).map(({ version }) => version));
  let newest = Math.max(0, ...[...all].filter((version) => !refused.has(version) && !open.has(version)));
  for (const reference of pending) {
    beforeEach(reference);
    const definition = await readable(reference);
    const { version } = definition;
    if (version < newest) {
      await record(definition, await answerOfPassed(engine, ask, definition));
      continue;
    }
    try {
      const unfit = pendingCall(waiting, processId, version);
      if (unfit !== null) throw new DefinitionCallsUnfitError(definition, unfit);
      const answer = await ask(definition);
      await record(definition, answer);
      if (answer.registration.state === "registered") newest = version;
    } catch (error: unknown) {
      if (!(error instanceof DefinitionCallsUnfitError)) throw error;
      kept.set(version, { definition, error });
    }
  }
  for (const [version, { definition }] of kept) {
    if (version > newest) continue;
    kept.delete(version);
    await record(definition, await answerOfPassed(engine, ask, definition));
  }
  return new Map([...kept].map(([version, { error }]) => [version, error]));
}

/** What to record for a version that a later registered one passed: the engine's own answer where it has one, as after a lost one. */
async function answerOfPassed(
  engine: RegistrationOrderOwners["engine"], ask: RegistrationOrderOwners["ask"], definition: DefinitionMetadata,
): Promise<EngineAnswer> {
  const { processId, version, semanticProfile, sourceOverlay, source } = definition;
  const recorded = await engine.recordedVersion({ processId, version, semanticProfile, sourceOverlay, sourceSha256: source.sha256 }, Date.now() + recordAskedMs);
  return recorded === null ? { registration: { state: "refused", code: versionReplacedCode }, registered: null } : await ask(definition);
}

/** The pending version that a pending one waits for, `null` where it calls none. Two that call each other wait for neither. */
export function pendingCall(waiting: readonly PendingProcesses[], processId: string, version: number): Extract<UnfitCall, { kind: "pending" }> | null {
  const own = waiting.find((one) => one.processId === processId && one.version === version);
  if (own === undefined) return null;
  for (const called of own.called) {
    const by = declaring(waiting, processId, called).find((one) => !leadsBack(waiting, one, own.declared));
    if (by !== undefined) return { kind: "pending", called, by: { processId: by.processId, version: by.version } };
  }
  return null;
}

/** The pending version that declares `called`, of a process other than `processId`: what a caller of it waits for. */
export function pendingDeclaring(waiting: readonly PendingProcesses[], processId: string, called: string): PendingDefinitionReference | null {
  const by = declaring(waiting, processId, called)[0];
  return by === undefined ? null : { processId: by.processId, version: by.version };
}

const declaring = (waiting: readonly PendingProcesses[], processId: string, called: string): readonly PendingProcesses[] =>
  waiting.filter((one) => one.processId !== processId && one.declared.includes(called));

/** Whether `from` calls one of `declared`, itself or through other pending versions. */
function leadsBack(waiting: readonly PendingProcesses[], from: PendingProcesses, declared: readonly string[]): boolean {
  const seen = new Set<StoredProcesses>([from]);
  for (const one of seen) {
    if (one.called.some((called) => declared.includes(called))) return true;
    for (const next of waiting) if (next.declared.some((name) => one.called.includes(name))) seen.add(next);
  }
  return false;
}
