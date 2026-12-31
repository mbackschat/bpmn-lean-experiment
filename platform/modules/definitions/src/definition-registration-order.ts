/** The order in which the engine is asked for pending versions: by process and version, and a called process before its caller. */
import { DamagedEntryKind, DiagnosedFailure, FailureDiagnosis, UndecodableValueError } from "@bpmn-lean/platform-contracts";
import type { DefinitionVersionRegistrar } from "@bpmn-lean/platform-engine-gateway";

import { DefinitionCallsUnfitError, PendingVersionUnreadableError, versionReplacedCode } from "./contracts.js";
import type {
  CallRefusal, DefinitionEngineRegistrationRepository, DefinitionMetadata, DefinitionNumberRepository, DefinitionReference, DefinitionRepository, PendingDefinitionReference, StoredFileProcess,
} from "./contracts.js";
import { damagedEntry } from "./damaged-entries.js";
import { readPendingVersion, type EngineAnswer } from "./definition-engine-registration.js";
import { PendingVersions } from "./pending-versions.js";
import { heldBackWords, replacedByWords } from "./pending-version-words.js";

/** How long the engine has to tell whether it has a version that a later one passed. */
const recordAskedMs = 5_000;

export type RegistrationOrderOwners = Readonly<{
  definitions: Pick<DefinitionRepository, "get"> & Pick<DefinitionEngineRegistrationRepository, "listPendingEngineRegistrations" | "pendingProcesses" | "replacingFile"> &
    Pick<DefinitionNumberRepository, "storedNumbers">;
  engine: Pick<DefinitionVersionRegistrar, "recordedVersion">;
  /** Asks the engine for one version (`registerRetainedDefinitionVersion`). */
  ask: (definition: DefinitionMetadata) => Promise<EngineAnswer>;
  record: (definition: DefinitionMetadata, answer: EngineAnswer) => Promise<void>;
  /** Told where the reason that keeps a version back is another one than when it was last asked for; `null` while it waits for another version. */
  keepBack: (definition: DefinitionMetadata, refusal: CallRefusal | null) => Promise<void>;
}>;

/**
 * Registers the pending versions of one process in version order, those up to `through` where it is given, and answers the calls that
 * keep a version of them back. The engine makes the version it takes last a process's current one, so a version is asked for only after
 * every earlier one was answered; a failure that is no answer is thrown, and stops there. So does a version whose record cannot be read.
 *
 * A version kept back by what it calls holds up no later one: its sender may have sent that very one to be rid of the call. Once a later
 * one is registered the earlier can come no more, as it would take its place, so it ends as refused (`versionReplacedCode`), and only
 * then. So it is with a file of another process saved later that has brought one of its processes into force: the order of saving counts
 * for every process of a file (`replacingFile`). `beforeEach` is told each version before its turn.
 */
export async function registerInVersionOrder(
  { definitions, engine, ask, record, keepBack }: RegistrationOrderOwners, processId: string, through?: number, beforeEach: (version: PendingDefinitionReference) => void = () => undefined,
): Promise<ReadonlyMap<number, DefinitionCallsUnfitError>> {
  const kept = new Map<number, Readonly<{ definition: DefinitionMetadata; error: DefinitionCallsUnfitError }>>();
  const pending = (await definitions.listPendingEngineRegistrations(processId)).filter(({ version }) => version === null || through === undefined || version <= through);
  const [first] = pending;
  if (first === undefined) return new Map();
  const readable = async (reference: PendingDefinitionReference): Promise<DefinitionMetadata> =>
    await readPendingVersion(definitions, reference).catch((error: unknown) => {
      // A store that fails is asked again; only what it holds keeps the process back.
      throw error instanceof UndecodableValueError
        ? new PendingVersionUnreadableError(damagedEntry(DamagedEntryKind.DefinitionVersion, { process_id: reference.processId, version: reference.version }, error)) : error;
    });
  // One of no usable number comes first; it may be the version of any place, so nothing of its process is asked for.
  if (first.version === null) {
    beforeEach(first);
    await readable(first);
  }
  const pendingOnes = await definitions.pendingProcesses();
  const waiting = new PendingVersions(pendingOnes);
  const { all, refused } = await definitions.storedNumbers(processId);
  const own = pendingOnes.filter((other) => other.processId === processId);
  const open = new Set(own.map(({ version }) => version));
  let newest = Math.max(0, ...[...all].filter((version) => !refused.has(version) && !open.has(version)));
  for (const reference of pending) {
    beforeEach(reference);
    const definition = await readable(reference);
    const { version } = definition;
    const damaged = waiting.unreadable(processId, version);
    if (damaged !== null) throw new PendingVersionUnreadableError(damaged);
    const declared = waiting.declaredBy(processId, version);
    const by = version < newest ? { processId, file: { processId, version: newest } } : await definitions.replacingFile(definition, declared);
    if (by !== null) {
      await record(definition, await answerOfPassed(engine, ask, definition, declared, by));
      continue;
    }
    try {
      const unfit = waiting.waitsFor(processId, version);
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
    await record(definition, await answerOfPassed(engine, ask, definition, [processId], { processId, file: { processId, version: newest } }));
  }
  const left = new Map<number, DefinitionCallsUnfitError>();
  for (const [version, { definition, error }] of kept) {
    const refusal = error.unfit.kind === "pending" ? null : withHeldBack(error.unfit, own.find((one) => one.version === version)?.called ?? [], processId, waiting);
    const last = waiting.refusal(processId, version);
    if (last?.code !== refusal?.code || last?.evidence !== refusal?.evidence) await keepBack(definition, refusal);
    left.set(version, refusal === null ? error : new DefinitionCallsUnfitError(definition, { kind: "refused", ...refusal }));
  }
  return left;
}

export type HeldBackFailure = DiagnosedFailure & Readonly<{ cause: DefinitionCallsUnfitError }>;

/** What the operator is told once for each reason that keeps a version back: nobody else learns of it unless somebody opens its page. */
export const heldBackFailure = (definition: DefinitionReference, refusal: CallRefusal): HeldBackFailure =>
  new DiagnosedFailure(FailureDiagnosis.EngineCallsUnfit, { cause: new DefinitionCallsUnfitError(definition, { kind: "refused", ...refusal }) }) as HeldBackFailure;

/** `refusal` with each called process of which a version is held back itself: the engine, which never had that one, cannot name it. */
function withHeldBack({ code, evidence }: CallRefusal, called: readonly string[], processId: string, waiting: PendingVersions): CallRefusal {
  const words = called.flatMap((each) => {
    const by = waiting.heldBack(processId, each);
    return by === null ? [] : [heldBackWords(each, by)];
  });
  return { code, evidence: words.reduce((all, one) => `${all} ${one}`, evidence) };
}

/** What to record for a version that the later registered one `by` passed: the engine's own answer where it has one, as after a lost one. */
async function answerOfPassed(
  engine: RegistrationOrderOwners["engine"], ask: RegistrationOrderOwners["ask"], definition: DefinitionMetadata, declared: readonly string[], by: StoredFileProcess,
): Promise<EngineAnswer> {
  const { processId, version, semanticProfile, sourceOverlay, source } = definition;
  const recorded = await engine.recordedVersion({ processId, version, semanticProfile, sourceOverlay, sourceSha256: source.sha256 }, Date.now() + recordAskedMs);
  return recorded === null ? { registration: { state: "refused", code: versionReplacedCode, evidence: replacedByWords(processId, declared, by) }, registered: null } : await ask(definition);
}
