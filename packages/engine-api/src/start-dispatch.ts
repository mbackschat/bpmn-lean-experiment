/**
 * The mechanism every start shares: a prepared start is the exact program, Workflow ID and start stimulus, bound by
 * an intent digest; dispatch recomputes it, starts the chain at most once under its Workflow ID, and a retry after a
 * lost response is recognized by the intent the chain retains in its memo.
 */
import { populationIdentityForms, stimulusFromJson } from "@bpmn-lean/kernel";
import {
  CapacityBound,
  canonicalBytes,
  canonicalJson,
  capacityCode,
  chainCapacity,
  populationStarted,
  sendingBefore,
  workflowType,
  ChainState,
  type ProcessDescription,
} from "@bpmn-lean/temporal-host/host";

import {
  member,
  sameIdentity,
  sha256Hex,
  type EngineDefinitionIdentity,
  type EngineFailure,
  type EngineIntent,
  type JsonValue,
} from "./common.js";
import type { CompiledDefinition } from "./definition.js";
import { engineProcessLocatorWorkflowId, type EngineProcessLocator } from "./process-locator.js";
import { engineHostRefusal, engineHostRefusalCodes, engineRequestLoopCode, compilationLimitCodes } from "./definition.js";
import { engineDefinitionNotDeployedCode, engineDeploymentScope, programCapacityRefusal, programChanged, programSha256, scopeIssuedBy, type EngineDeploymentScope, type RunnableProgram } from "./definition-deployment.js";
import { engineDeploymentRequestId, engineHostConfig, engineProcessWorkflowId, reportUnanswered, type EngineHost } from "./host.js";

export type PreparedStart = Readonly<{
  compiled: CompiledDefinition;
  /** What the start sends (`RunnableProgram`). */
  program: JsonValue;
  /** The digest the version registers under: its document's. */
  programSha256: string;
  workflowId: string;
  processInstanceId: string;
  stimulus: JsonValue;
  intent: EngineIntent;
  /** The name of who asked stands in the stimulus (`startedBy`), and the intent tells it from the same name as a value of the caller's own. */
  namesStarter: boolean;
}>;

/** What the host retains of a start: the intent, the definition identity and the semantic instance identity. */
export type EngineStartMemo = Readonly<{
  intent: EngineIntent;
  definition: EngineDefinitionIdentity;
  processInstanceId: string;
}>;

/**
 * The refusal of a program or start stimulus past its byte bound (`host.capacity.program`, `host.capacity.start`),
 * refused here before any Workflow starts; the Workflow measures both again at its start.
 */
export function startCapacityRefusal(program: JsonValue, stimulus: JsonValue): EngineFailure | null {
  const oversized = programCapacityRefusal(program);
  if (oversized !== null) return oversized;
  if (canonicalBytes(stimulus) > chainCapacity.startBytes) {
    const code = capacityCode(CapacityBound.Start);
    return { code, evidence: `The start exceeds the host's ${String(chainCapacity.startBytes)}-byte bound (${code}).` };
  }
  return null;
}

/** A caller's start under an identity in a form the engine gives to instances it starts itself. */
export const engineInstanceIdentityReservedCode = "process-instance-identity-reserved";

/**
 * The prepared start, or why it cannot be dispatched: its identity has a form the engine keeps for its own instances,
 * the deployment does not serve what the program needs, the program or the start exceeds its byte bound, or the stimulus
 * is not one the kernel's codec reads. Only a caller's start comes here; the engine starts its own through the population.
 * `namesStarter` is what `startedBy` tells of the values in `stimulus`.
 */
export function prepareStart(
  host: EngineHost,
  protocol: string,
  compiled: CompiledDefinition,
  { program, requirements }: RunnableProgram,
  workflowId: string,
  processInstanceId: string,
  stimulus: JsonValue,
  namesStarter: boolean,
): PreparedStart | EngineFailure {
  const reserved = populationIdentityForms.find((form) => processInstanceId.startsWith(form));
  if (reserved !== undefined) {
    return {
      code: engineInstanceIdentityReservedCode,
      evidence: `An identity beginning with ${reserved} belongs to an instance the engine starts itself.`,
    };
  }
  const refusal = engineHostRefusal(requirements, host.served);
  if (refusal !== null) {
    return { code: refusal, evidence: `The deployment does not serve what the definition requires (${refusal}).` };
  }
  const oversized = startCapacityRefusal(program, stimulus);
  if (oversized !== null) return oversized;
  const decoded = stimulusFromJson(stimulus);
  if (!decoded.ok) return { code: "stimulus.malformed", evidence: decoded.refusal };
  const digest = programSha256(compiled);
  const content = {
    protocol,
    workflowId,
    workflowType,
    taskQueue: host.taskQueue,
    definition: compiled.compilation.definition,
    programSha256: digest,
    stimulus,
    // A caller may give the same name as a value of its own, and the stimulus does not tell who put it there.
    ...(namesStarter ? { namesStarter } : {}),
  };
  return {
    compiled,
    program,
    programSha256: digest,
    workflowId,
    processInstanceId,
    stimulus,
    intent: { protocol, intentSha256: sha256Hex(canonicalJson(content)) },
    namesStarter,
  };
}

export function startMemo(prepared: PreparedStart): EngineStartMemo {
  return {
    intent: prepared.intent,
    definition: prepared.compiled.compilation.definition,
    processInstanceId: prepared.processInstanceId,
  };
}

export function sameIntent(left: EngineIntent, right: EngineIntent): boolean {
  return left.protocol === right.protocol && left.intentSha256 === right.intentSha256;
}

/** The start memo a description carries, `null` when it carries none in the engine's form. */
export function retainedMemo(memo: JsonValue | Readonly<Record<string, JsonValue>> | null): EngineStartMemo | null {
  const intent = member(memo, "intent");
  const definition = member(memo, "definition");
  const processInstanceId = member(memo, "processInstanceId");
  if (typeof member(intent, "protocol") !== "string" || typeof member(intent, "intentSha256") !== "string" ||
      member(definition, "ref") === undefined || typeof processInstanceId !== "string") {
    return null;
  }
  return memo as unknown as EngineStartMemo;
}

export enum StartDispatchKind {
  Started = "started",
  Rejected = "rejected",
  IntegrityFailure = "integrityFailure",
}

/**
 * What the engine made of a start that it took and that committed nothing: the kernel's outcome, or the host's under a bound,
 * and the code. No instance of it runs or ever ran, and its address is used up.
 */
export type EngineStartVerdict = Readonly<{ outcome: string; code: string | null }>;

/** `verdict` stands only where the engine took the start, `null` where its chain does not tell the verdict; every other refusal sent nothing. */
export type StartRefusal = Readonly<{
  kind: StartDispatchKind.Rejected | StartDispatchKind.IntegrityFailure;
  failure: EngineFailure;
  verdict?: EngineStartVerdict | null;
}>;

/** The verdict of `refusal` as the starts of both kinds pass it on. */
export const takenVerdict = ({ verdict }: StartRefusal): Readonly<{ verdict?: EngineStartVerdict | null }> => verdict === undefined ? {} : { verdict };

/**
 * `found` stands where the address held this very start already, so that the request began nothing: it repeats one whose answer or record
 * was lost, whoever sent that. `provesStarter` stands beside it where the start holds the name of who asks now, so that it was theirs.
 */
export type FoundStart = Readonly<{ found?: true; provesStarter?: true }>;

export const foundStart = ({ found, provesStarter }: FoundStart): FoundStart =>
  ({ ...(found === undefined ? {} : { found }), ...(provesStarter === undefined ? {} : { provesStarter }) });

export type StartDispatch = (Readonly<{ kind: StartDispatchKind.Started }> & FoundStart) | StartRefusal;

export enum EngineStartReadinessStatus {
  Ready = "ready",
  /** What this deployment serves, reads or finds registered keeps the start back, and nothing about the version or the request does. */
  Undecided = "undecided",
  Rejected = "rejected",
  IntegrityFailure = "integrityFailure",
}

/**
 * What a stored start came to before anything of it was sent. A caller sends a stored start once only, and cannot tell a
 * failure of that sending from a lost start; so everything that can fail without having sent it is answered here, and
 * `send` does nothing but send. An `undecided` start may be asked for again for as long as its caller likes: other
 * settings of the deployment, a release whose parser reads the source or the registration's arrival make it ready, and one
 * that needs a request loop waits for engine support, as no setting serves it. The other refusals no later asking lifts,
 * except one of an engine that compiles the version to its registered program again.
 */
export type EngineStartReadiness<Answer> =
  | Readonly<{ status: EngineStartReadinessStatus.Ready; send: () => Promise<Answer> }>
  | Readonly<{ status: Exclude<EngineStartReadinessStatus, EngineStartReadinessStatus.Ready>; failure: EngineFailure }>;

const undecidedStartCodes: ReadonlySet<string> =
  new Set([...Object.values(engineHostRefusalCodes), engineRequestLoopCode, ...compilationLimitCodes, engineDefinitionNotDeployedCode]);

/** The one place that tells which refusals of a stored start end it. */
export function unreadyStart(kind: "rejected" | "integrityFailure", failure: EngineFailure): EngineStartReadiness<never> {
  if (undecidedStartCodes.has(failure.code)) return { status: EngineStartReadinessStatus.Undecided, failure };
  return { status: kind === "rejected" ? EngineStartReadinessStatus.Rejected : EngineStartReadinessStatus.IntegrityFailure, failure };
}

/**
 * The prepared start under `deployment`, the one its definition version registered, so the population's commands reach its
 * waits; a deployment of another version, one not read from this host, or a program other than the registered one is
 * refused. `send` makes the start its first request of the host. A Workflow ID already
 * taken by a chain with the same intent is this start, retried, answering that start's own verdict; with another intent it
 * is a different start holding the address. A start the kernel did not commit is rejected with the kernel's code. A retry
 * racing a start that is not confirmed yet throws, as a lost response does, for a later description to settle; so does one
 * whose taken address shows no chain, since evidence that is missing says nothing about who holds it.
 *
 * Whoever goes on in the caller's place only looks for a start that may have been sent. One cut off with the caller's time
 * would then be missing for good, and a late one is found, so `send` ends with no caller's time.
 */
export async function sendableStart(host: EngineHost, prepared: PreparedStart, deployment: EngineDeploymentScope):
  Promise<StartRefusal | Readonly<{ send: () => Promise<StartDispatch> }>> {
  if (!scopeIssuedBy(host, deployment) ||
      deployment.deploymentRequestId !== engineDeploymentRequestId(prepared.compiled.compilation.definition)) {
    return {
      kind: StartDispatchKind.IntegrityFailure,
      failure: {
        code: "startDeploymentMismatch",
        evidence: "The deployment is not the one this host read for the start's definition version.",
      },
    };
  }
  const changed = await programChanged(host, deployment, prepared.compiled, prepared.programSha256);
  return changed === null ? { send: async () => await sendingBefore(Infinity, () => sendStart(host, prepared, deployment)) }
    : { kind: StartDispatchKind.Rejected, failure: changed };
}

/** The code of a start refused because a chain with another intent, or none of the engine's, has its Workflow ID. */
export const engineStartAddressTakenCode = "startAddressTaken";

async function sendStart(host: EngineHost, prepared: PreparedStart, deployment: EngineDeploymentScope): Promise<StartDispatch> {
  const result = await host.processes.start({
    workflowId: prepared.workflowId,
    program: prepared.program,
    config: engineHostConfig,
    start: prepared.stimulus,
    population: { population: deployment.population, deploymentId: deployment.deploymentId },
    memo: startMemo(prepared) as unknown as Readonly<Record<string, JsonValue>>,
  });
  if (result.outcome === "committed") return { kind: StartDispatchKind.Started };
  if (result.code !== "workflow-already-started") {
    return {
      kind: StartDispatchKind.Rejected,
      failure: { code: result.code ?? result.outcome, evidence: `The kernel's verdict on the start was ${result.outcome}.` },
      verdict: { outcome: result.outcome, code: result.code },
    };
  }
  const described = await host.processes.describe(prepared.workflowId);
  if (described === null) {
    throw new Error(`${prepared.workflowId} is taken and shows no Workflow, so the start is not confirmed yet.`);
  }
  if (!holdsStart(host, described, prepared.intent)) {
    return {
      kind: StartDispatchKind.IntegrityFailure,
      failure: { code: engineStartAddressTakenCode, evidence: "Another start already holds this process instance's host address." },
    };
  }
  const verdict = await retainedStartVerdict(host, described);
  switch (verdict) {
    case EngineStartDescriptionStatus.Matching:
      return { kind: StartDispatchKind.Started, found: true, ...(prepared.namesStarter ? { provesStarter: true } : {}) };
    case EngineStartDescriptionStatus.NotCommitted:
      return {
        kind: StartDispatchKind.Rejected,
        failure: { code: "startNotCommitted", evidence: "The retained start did not commit." },
        verdict: await engineStartVerdict(host, prepared.workflowId),
      };
    case EngineStartDescriptionStatus.Pending:
      throw new Error(`The start retained under ${prepared.workflowId} is not confirmed yet.`);
  }
}

/**
 * What the host retains of a start under its Workflow ID. A retained start with the expected intent is `matching` only
 * once it committed and its chain answered for it (`HostSnapshot.startAnswered`); before that it is `pending`, for good if
 * its Workflow failed or was terminated in between, and `notCommitted` once its chain ended without committing. It is
 * `failing` while the engine fails to carry the instance on, five times in a row or more, which hides whether it committed:
 * the chain answers nobody then. That ends with the first attempt that succeeds.
 */
export enum EngineStartDescriptionStatus {
  Matching = "matching",
  Pending = "pending",
  Failing = "failing",
  NotCommitted = "notCommitted",
  Missing = "missing",
  Divergent = "divergent",
  Unavailable = "unavailable",
}

/** Whether the chain `described` is one the engine runs for the start `expected`, which no chain is for `null`. */
function holdsStart(host: EngineHost, described: ProcessDescription, expected: EngineIntent | null): boolean {
  const retained = retainedMemo(described.memo);
  return described.workflowType === workflowType && described.taskQueue === host.taskQueue && retained !== null &&
    expected !== null && sameIntent(retained.intent, expected);
}

/**
 * The verdict on a retained start, read from its chain rather than from the chain's presence: a committed start leaves
 * a committed view and is confirmed once the chain answered for it; without a view, a running chain's start has no
 * verdict yet (its first Workflow task may still run) and an ended chain's start did not commit. It is a Query, which
 * writes nothing, so a caller may ask as often as it likes; a closed chain answers it from its whole history.
 */
async function retainedStartVerdict(
  host: EngineHost,
  described: ProcessDescription,
): Promise<EngineStartDescriptionStatus.Matching | EngineStartDescriptionStatus.Pending | EngineStartDescriptionStatus.NotCommitted> {
  const { workflowId, firstRunId } = described;
  const snapshot = await host.processes.hostView(workflowId);
  if (snapshot.firstRunId !== firstRunId) throw new Error(`another instance took ${workflowId} while its start was checked`);
  if (snapshot.view !== null) return snapshot.startAnswered ? EngineStartDescriptionStatus.Matching : EngineStartDescriptionStatus.Pending;
  return described.chain === ChainState.Running ? EngineStartDescriptionStatus.Pending : EngineStartDescriptionStatus.NotCommitted;
}

/**
 * Compares what the host retained under `workflowId` with the expected intent; transport failures are `unavailable`. A caller that
 * knows no intent, because the engine told it none, passes `null` and learns whether the address is free: `divergent` is any chain there.
 */
export async function describeStart(
  host: EngineHost,
  workflowId: string,
  expected: EngineIntent | null,
): Promise<EngineStartDescriptionStatus> {
  let described;
  try {
    described = await host.processes.describe(workflowId);
  } catch (error) {
    reportUnanswered(host, error);
    return EngineStartDescriptionStatus.Unavailable;
  }
  if (described === null) return EngineStartDescriptionStatus.Missing;
  if (!holdsStart(host, described, expected)) return EngineStartDescriptionStatus.Divergent;
  if (described.failing !== null) return EngineStartDescriptionStatus.Failing;
  try {
    return await retainedStartVerdict(host, described);
  } catch (error) {
    reportUnanswered(host, error);
    return EngineStartDescriptionStatus.Unavailable;
  }
}

/**
 * The definition of the start that holds `workflowId`, for a caller whose own start does not; `null` when the chain there retains
 * none, is gone, or did not answer.
 */
export async function engineStartAddressHolder(host: EngineHost, workflowId: string): Promise<EngineDefinitionIdentity | null> {
  try {
    const described = await host.processes.describe(workflowId);
    return described === null ? null : retainedMemo(described.memo)?.definition ?? null;
  } catch (error) {
    reportUnanswered(host, error);
    return null;
  }
}

/**
 * The verdict on the start under `workflowId`, whose description is `notCommitted`; `null` when the chain does not tell it, is gone,
 * or did not answer.
 */
export async function engineStartVerdict(host: EngineHost, workflowId: string): Promise<EngineStartVerdict | null> {
  try {
    const answer = await host.processes.startVerdict(workflowId);
    return answer === null ? null : { outcome: answer.outcome, code: answer.code };
  } catch (error) {
    reportUnanswered(host, error);
    return null;
  }
}

/**
 * What the chain the population started for `processInstanceId` says of its start, `missing` when Temporal retains none
 * or another start holds the address.
 */
export async function populationInstanceStart(host: EngineHost, processInstanceId: string): Promise<
  EngineStartDescriptionStatus.Matching | EngineStartDescriptionStatus.Pending |
  EngineStartDescriptionStatus.NotCommitted | EngineStartDescriptionStatus.Missing
> {
  const described = await host.processes.describe(engineProcessWorkflowId(host.population.population, processInstanceId));
  return described !== null && populationStarted(described.memo)?.processInstanceId === processInstanceId
    ? retainedStartVerdict(host, described)
    : EngineStartDescriptionStatus.Missing;
}

/** What the instance at `locator` runs: the version its starter named, or the deployment by which the population started it; `null` where neither is kept. */
export async function instanceDeployment(host: EngineHost, locator: EngineProcessLocator): Promise<EngineDefinitionIdentity | number | null> {
  const memo = (await host.processes.describe(engineProcessLocatorWorkflowId(locator)))?.memo ?? null;
  return retainedMemo(memo)?.definition ?? populationStarted(memo)?.deploymentId ?? null;
}

/** The instance the chain with `memo` hosts, whoever started it; `null` for a chain neither the engine nor its population started. */
export function retainedInstanceId(memo: Readonly<Record<string, JsonValue>> | null): string | null {
  return retainedMemo(memo)?.processInstanceId ?? populationStarted(memo)?.processInstanceId ?? null;
}

/**
 * Whether the chain with `memo` hosts `processInstanceId` as an instance of `definition`. A caller's start retains the
 * definition itself. A start the population made retains the deployment it runs, which is compared with the one
 * `definition` registered as.
 */
export async function retainedStartRuns(host: EngineHost, memo: Readonly<Record<string, JsonValue>> | null,
  definition: EngineDefinitionIdentity, processInstanceId: string): Promise<boolean> {
  if (retainedInstanceId(memo) !== processInstanceId) return false;
  const retained = retainedMemo(memo);
  if (retained !== null) return sameIdentity(retained.definition, definition);
  const started = populationStarted(memo);
  const registered = await engineDeploymentScope(host, definition);
  return started !== null && !("code" in registered) &&
    started.population === registered.population && started.deploymentId === registered.deploymentId;
}
