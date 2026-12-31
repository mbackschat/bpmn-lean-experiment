/**
 * Engine deployment of a definition version: the version's admitted program registers with the deployment's population,
 * which numbers it and versions its keys as the kernel deploys (`Kernel.Population.deploy`). Every engine start of the
 * version runs under the deployment the registration answered, and a publication reaches only registered deployments'
 * instances. The registration is keyed by the version's whole definition identity, so a repeated registration answers as
 * the first, once that one is recorded, also to an engine that compiles the version to another program since: the version
 * keeps the program it registered, and a fresh start is refused (`engineProgramChangedCode`).
 */
import { openCalls, type KernelJson } from "@bpmn-lean/bpmn-source";
import { decodeProgram, elementHeader, hostRequirements, programProcessOf, type Program } from "@bpmn-lean/kernel";
import {
  CapacityBound,
  NotTakenError,
  canonicalBytes,
  canonicalJson,
  capacityCode,
  chainCapacity,
  calledOvertakenCode,
  deploymentLostCode,
  deploymentRequestConflictCode,
  populationCapacity,
  processKeyBoundCode,
  registrationRefusedForGood,
  sendingBefore,
  type AssembledFor,
  type DeploymentAnswer,
  type PopulationHost,
  type PopulationScope,
} from "@bpmn-lean/temporal-host/host";

import {
  calledProcessMissingCode, callerProgram, callsOthers, declaredProcesses, engineBoundCalls, identifierRefusal, kibibytes, sharesOf, toldOfCopies, type CallerProgram,
  type EngineBoundCall, type EngineProcessVersion, type EngineUnboundCall, type UnboundCaller,
} from "./caller-program.js";
import {
  member,
  overlayIdentity,
  requireBytes,
  requireWireString,
  sameJson,
  sha256Hex,
  snapshotOverlay,
  snapshotProfile,
  snapshotResources,
  type EngineDefinitionIdentity,
  type EngineFailure,
  type EngineLimits,
  type EngineProfile,
  type EngineResourceIdentity,
  type EngineResourceSelection,
  type EngineSourceOverlaySelection,
  type JsonValue,
} from "./common.js";
import {
  admissionWaitMs,
  admissionRejection,
  admitDefinition,
  atVersion,
  compilationLimitCodes,
  compiledDefinition,
  engineAdmissionNoVerdictCode,
  programCapabilities,
  readDefinition,
  rejected,
  storedCompilationFailure,
  withProgram,
  type CompiledDefinition,
  type EngineDefinitionCompilationRequest,
  EngineDefinitionCompilationStatus,
  type EngineAcceptedDefinitionCompilation,
  type EngineDefinitionCompilationResult,
  type EngineHostRequirements,
  type EngineRejectedDefinitionCompilation,
  type ReadDefinition,
} from "./definition.js";
import type { EngineCorrelatedChannel } from "./definition-capabilities.js";
import type { EngineCalledDefinition } from "./open-waits.js";
import { engineDeploymentRequestId, reportUnanswered, type EngineHost } from "./host.js";

/** A start or publication naming a definition version no registration holds (the kernel's selector refusal). */
export const engineDefinitionNotDeployedCode = "definition-not-deployed";

/**
 * The refusal of a fresh start whose compiled program is not the one its version registered. A version compiles
 * otherwise after an update of the engine or of its profile, while called instances, Schedules and Messages run the
 * registered program for good; the version keeps meaning one program, so the changed one needs a version of its own.
 */
export const engineProgramChangedCode = "host.deployment.programChanged";

export enum EngineDeploymentStatus {
  Registered = "registered",
  /**
   * The population refuses the version for good: with the kernel's code (`deployment.messageStartName`), which the
   * request's record keeps, or for its content or its identity, as it would every sending of it.
   */
  Refused = "refused",
  /**
   * This sending was refused, or the stored source not read, for the settings it came with or for what the population
   * held at that moment, and no record tells what became of the version: an earlier sending may be registering, or still
   * arrive and be taken. So it is no verdict to store. The same registration may be made again, once its cause is gone.
   */
  Undecided = "undecided",
  /**
   * This engine makes no program it can register of the stored source, and the population holds no record of the version.
   * An engine that compiled it otherwise may have sent it before, and that sending may still arrive, so this is no
   * verdict on the version either; but no repeat to this engine ends it.
   */
  Unproducible = "unproducible",
  /**
   * The version calls processes of other deployments and has no program with the ones the population holds now: one is missing, is
   * lost or does not fit, or they are refused together. It says nothing of the version, since the next deployment of a called process
   * can change it, so the same registration may be made again then.
   */
  CalledUnfit = "calledUnfit",
  /**
   * The population did not take the registration at that moment, for want of room or because it calls a process of another deployment
   * and others were registered between each of its tries (`calledOvertakenCode`); the same registration may be made again.
   */
  NotTaken = "notTaken",
  /**
   * The population holds a later version of the same process, or another file under this number, as two platforms or a store put back
   * twice can give it. So this one, which was kept back when that one was deployed, registers no more.
   */
  Passed = "passed",
  /** The bytes of the source, of its overlay or of a DMN file are not those the version was stored or registered with. */
  IntegrityFailure = "integrityFailure",
}

export enum EngineDeploymentIntegrityCode {
  CompilationRejected = "definitionCompilationRejected",
  IdentityDrift = "definitionIdentityDrift",
  /** The population holds the version with other DMN files, which its identity does not tell. */
  DecisionFilesDrift = "definitionDecisionFilesDrift",
}

export type EngineDeploymentRequest = Readonly<{
  host: EngineHost;
  bytes: Uint8Array;
  sourceOverlay?: EngineSourceOverlaySelection | null;
  /** The DMN files the version was deployed with. */
  resources?: readonly EngineResourceSelection[];
  sourceId: string;
  expectedSha256: string;
  profile: EngineProfile;
  expectedProcessId: string;
  /** The deployed version the platform stored the definition under. */
  version: number;
  limits: EngineLimits;
}>;

/**
 * `deploymentId` is the population's deploy ordinal, `versions` each key's kernel version, `deployedAtMs` its time. `calls` tells which
 * versions of other deployments' processes the version calls for good, `null` where the program it registered is lost.
 */
export type EngineDeploymentResult =
  | Readonly<{
      status: EngineDeploymentStatus.Registered;
      deploymentId: number;
      versions: readonly (readonly [string, number])[];
      deployedAtMs: number;
      calls: readonly EngineBoundCall[] | null;
    }>
  | Readonly<{
      status: EngineDeploymentStatus.Refused | EngineDeploymentStatus.Undecided | EngineDeploymentStatus.Unproducible |
        EngineDeploymentStatus.CalledUnfit | EngineDeploymentStatus.IntegrityFailure;
      failure: EngineFailure;
    }>
  | Readonly<{ status: EngineDeploymentStatus.NotTaken; code: string }>
  | Readonly<{ status: EngineDeploymentStatus.Passed; by: number }>;

/**
 * Recompiles the stored version, checks it is what the platform stored, and registers it with the population. A version
 * this engine cannot register is looked up by the identity it was stored with, since an engine that compiled it otherwise
 * may have registered it. That identity does not name the DMN files, so a record answers only for the files it was made with.
 *
 * The registration's digest is that of the version's own program, whatever processes of other deployments it was assembled with: so it
 * tells whether the engine still makes of the document what it registered, and a repeated registration is the version there is,
 * with the called processes it was given then. Only another version of the document takes newer ones.
 */
export async function registerEngineDeployment(request: EngineDeploymentRequest): Promise<EngineDeploymentResult> {
  const { host } = request;
  const { answer, callsOthers: calls } = await registration(request);
  return answer.status !== EngineDeploymentStatus.Registered ? answer : { ...answer, calls: calls ? await callsOf(host, answer) : [] };
}

/** What a registered deployment calls in others. An answer that does not come is thrown, since the registration can be asked for again. */
async function callsOf(host: EngineHost, { deploymentId, versions }: RegisteredAnswer): Promise<readonly EngineBoundCall[] | null> {
  const registered = await host.population.registered(deploymentId);
  if (registered === null) return null;
  return await engineBoundCalls({ deploymentId, versions, program: registered.program as KernelJson }, async (id): Promise<EngineProcessVersion["deployedAs"]> => {
    const ref = (await engineDeployedVersion(host, id, Infinity))?.registered?.definition.ref;
    return ref === undefined ? null : { definitionKey: ref.definitionKey, version: ref.version!, sha256: ref.sha256 };
  });
}

type RegisteredAnswer = Omit<Extract<EngineDeploymentResult, { status: EngineDeploymentStatus.Registered }>, "calls">;
type Registered = RegisteredAnswer | Exclude<EngineDeploymentResult, { status: EngineDeploymentStatus.Registered }>;

/** The registration's answer, and whether its document can name processes of other deployments, which a document that is not read may. */
async function registration(request: EngineDeploymentRequest): Promise<Readonly<{ answer: Registered; callsOthers: boolean }>> {
  const { host } = request;
  const stored = snapshot(request);
  // Before the compiler or a record may answer: a record names the artifacts by their digests alone.
  const damaged = damagedArtifact(stored);
  if (damaged !== null) return { answer: damaged, callsOthers: false };
  const read = await readStored(stored, host);
  if ("status" in read) {
    const { profile, sourceOverlay } = stored;
    const record = await host.population.deployment(engineDeploymentRequestId({
      ref: { definitionKey: stored.expectedProcessId, version: stored.version, sha256: stored.expectedSha256 },
      profile: profile.id, sourceOverlay: overlayIdentity(sourceOverlay) }));
    return { answer: record === null ? read : await decidedWith(host, record.answer, stored.resources), callsOthers: true };
  }
  const own: Registration = { host, compiled: read.compiled, files: stored.resources };
  try {
    const calls = callsOthers(read.read.program);
    return { answer: calls ? await registerCaller(own, read.read) : await register(own, read.read.program), callsOthers: calls };
  } catch (error) {
    if (error instanceof NotTakenError) return { answer: { status: EngineDeploymentStatus.NotTaken, code: error.code }, callsOthers: false };
    throw error;
  }
}

/** A version to register, compiled from its own document, with the DMN files it was sent with. */
type Registration = Readonly<{ host: EngineHost; compiled: CompiledDefinition; files: readonly EngineResourceIdentity[] }>;

/**
 * How often a caller is assembled before its registration is given back as not taken. Its population tells it that it was overtaken
 * only in its turn, when what overtook it is registered, so a further try fails only for yet another deployment made during the
 * reading and the two admissions of this one.
 */
const callerTries = 3;

/** Registers a version whose Calls name processes of other deployments, unless it is registered: then its record answers for good. */
async function registerCaller(own: Registration, read: ReadDefinition): Promise<Registered> {
  const { host, compiled, files } = own;
  const record = await host.population.deployment(engineDeploymentRequestId(compiled.compilation.definition));
  if (record !== null) return record.digest === programSha256(compiled) ? decided(record.answer) : await decidedWith(host, record.answer, files);
  for (let tries = 1; ; tries += 1) {
    const caller = await callerProgram(host, read.program, read.decoded);
    // Read from the same moment as the versions this one would take, which the population compares in its turn: no later version slips in between.
    const by = await passedBy(own, caller.follows);
    if (by !== null) return { status: EngineDeploymentStatus.Passed, by };
    if ("unbound" in caller) {
      const defects = ownDefects(caller);
      return defects.length > 0 ? { status: EngineDeploymentStatus.Unproducible, failure: together(defects) }
        : { status: EngineDeploymentStatus.CalledUnfit, failure: together(caller.unbound) };
    }
    const { program, assembledFor } = caller;
    const rejection = await callerRejection(host, read, caller);
    if (rejection !== null) {
      const { code, evidence } = rejection.diagnostics[0];
      return { status: compilationLimitCodes.has(code) ? EngineDeploymentStatus.Undecided : EngineDeploymentStatus.CalledUnfit, failure: { code, evidence } };
    }
    const result = await register(own, program, assembledFor);
    if (tries === callerTries || result.status !== EngineDeploymentStatus.NotTaken || result.code !== calledOvertakenCode) return result;
  }
}

/** The Calls that no deployment of another file can bind. */
const ownDefects = ({ unbound }: UnboundCaller): readonly EngineUnboundCall[] => unbound.filter(({ curedBy }) => curedBy.length === 0);

/** Several failures as one, under the code of the first. */
function together(failures: readonly EngineFailure[]): EngineFailure {
  const [{ code, evidence }, ...rest] = failures as readonly [EngineFailure, ...EngineFailure[]];
  return { code, evidence: rest.reduce((words, next) => `${words} ${next.evidence}`, evidence) };
}

/**
 * The number that the deployment `follows` was made under, where it is a later version of the same process than `own`, or another
 * file under the number of `own`; `null` for any other, and for `own` itself, which another sending of it may just have registered.
 */
async function passedBy({ host, compiled }: Registration, follows: number | null): Promise<number | null> {
  const newest = follows === null ? undefined : (await engineDeployedVersion(host, follows, Infinity))?.registered?.definition;
  const { definition } = compiled.compilation;
  if (newest === undefined || newest.ref.definitionKey !== definition.ref.definitionKey || newest.ref.version! < definition.ref.version!) return null;
  return engineDeploymentRequestId(newest) === engineDeploymentRequestId(definition) ? null : newest.ref.version!;
}

/** Why a document assembled with the processes it calls is no program to register, told by the names of those processes; `null` admits it. */
async function callerRejection(host: EngineHost, read: ReadDefinition, { program, assembledFor: { deploymentId, versions } }: CallerProgram):
  Promise<EngineRejectedDefinitionCompilation | null> {
  const registered = { deploymentId, versions, program: program as KernelJson };
  const oversized = programCapacityRefusal(program);
  if (oversized !== null) {
    return rejected(read.source, oversized.code, null, `${sharesOf(registered)}${decisionTablesShare(program)}`);
  }
  const assembled = withProgram(read, program);
  const unnamed = identifierRefusal(registered, assembled.decoded);
  if (unnamed !== null) return rejected(read.source, unnamed.code, null, unnamed.evidence);
  const rejection = await admissionRejection(assembled, admissionWaitMs, (error) => { reportUnanswered(host, error); });
  return rejection === null ? null
    : { ...rejection, diagnostics: toldOfCopies(registered, rejection.diagnostics) };
}

/** Sends the registration of a version with `program`, its own or the one assembled for `assembledFor`. */
async function register({ host, compiled, files }: Registration, program: JsonValue, assembledFor?: AssembledFor): Promise<Registered> {
  const deploymentRequestId = engineDeploymentRequestId(compiled.compilation.definition);
  const answer = await host.population.registerDeployment({
    deploymentRequestId,
    label: deploymentLabel(compiled),
    digest: programSha256(compiled),
    program,
    ...(assembledFor === undefined ? {} : { assembledFor }),
  });
  // A registration names no settings of the population's, so the recorded answer stands though this sending named others.
  // Nor does the refusal of another digest than the recorded one judge the version, which the identifier names completely.
  const conflicting = "refused" in answer && answer.refused === deploymentRequestConflictCode;
  const registered = !("refused" in answer) ? answer
    : conflicting ? (await host.population.deployment(deploymentRequestId))?.answer ?? null : answer.earlier ?? null;
  if (registered !== null) {
    return conflicting ? await decidedWith(host, registered, files) : decided(registered);
  }
  const code = (answer as { readonly refused: string }).refused;
  if (code === calledOvertakenCode) return { status: EngineDeploymentStatus.NotTaken, code };
  return !conflicting && registrationRefusedForGood(code) ? decided({ refused: code })
    : { status: EngineDeploymentStatus.Undecided, failure: { code,
        evidence: `The population refused this sending of the registration (${code}), which decides nothing about the version.` } };
}

const otherFilesEvidence =
  "The version is registered with other DMN files than the ones sent, and it keeps those. Changed files need a new version.";

/** What a record of the version answers to a sending with `files`, whose digests their bytes were found to have. */
async function decidedWith(host: EngineHost, answer: DeploymentAnswer, files: readonly EngineResourceIdentity[]): Promise<Registered> {
  return "deploymentId" in answer && await otherDecisionFiles(host, answer.deploymentId, files)
    ? { status: EngineDeploymentStatus.IntegrityFailure, failure: { code: EngineDeploymentIntegrityCode.DecisionFilesDrift, evidence: otherFilesEvidence } }
    : decided(answer);
}

/**
 * Whether `deploymentId` registered other DMN files than `files`, which the version's identity does not tell. Their names
 * tell nothing. `null` for a deployment that Temporal no longer holds, which tells nothing either; a start compares the
 * program all the same.
 */
async function otherDecisionFiles(host: EngineHost, deploymentId: number, files: readonly EngineResourceIdentity[]): Promise<boolean | null> {
  const registered = await host.population.registered(deploymentId);
  if (registered === null) return null;
  const digests = (member(registered.program, "decisionResources") as readonly JsonValue[]).map((resource) => member(resource, "sourceSha256") as string);
  return !sameJson(digests.sort(), files.map(({ sha256 }) => sha256).sort());
}

/**
 * What the engine registered as `deploymentId`: the definition version it was named and the digests of its DMN files in ascending
 * order, `null` where its label names no version, and the Run that a Temporal put back to an older state does not give to another
 * one (`LabelledDeployment`).
 */
export type EngineDeployedVersion = Readonly<{
  deploymentId: number; runId: string; registered: Readonly<{ definition: EngineDefinitionIdentity; decisionFiles: readonly string[] }> | null;
}>;

/** The label a version registers with. Its request identifier and its digest say the same, but nobody can read a version out of them. */
function deploymentLabel({ compilation: { definition, resources } }: CompiledDefinition): JsonValue {
  return { definition, decisionFiles: resources.map(({ sha256 }) => sha256).sort() };
}

/** How many deployments the engine takes in all. Its ordinals tell how many it took: it gives none twice, a refused registration can take one too. */
export const engineDeploymentCapacity: number = populationCapacity.deployments;

/** The ordinals of all the engine's registered deployments in deploy order. A question without an answer is thrown. */
export async function engineDeploymentIds(host: EngineHost, sendBeforeEpochMs: number): Promise<readonly number[]> {
  return await sendingBefore(sendBeforeEpochMs, () => host.population.deploymentIds());
}

/** What is behind such an ordinal, `null` where its Workflow is lost. A question without an answer is thrown. */
export async function engineDeployedVersion(host: EngineHost, deploymentId: number, sendBeforeEpochMs: number): Promise<EngineDeployedVersion | null> {
  const held = await sendingBefore(sendBeforeEpochMs, () => host.population.labelled(deploymentId));
  if (held === null) return null;
  const { label, runId } = held;
  const [definition, decisionFiles] = [member(label, "definition"), member(label, "decisionFiles")];
  const ref = member(definition, "ref");
  if (typeof member(ref, "definitionKey") !== "string" || !Number.isSafeInteger(member(ref, "version")) || typeof member(ref, "sha256") !== "string" ||
      typeof member(definition, "profile") !== "string" || !Array.isArray(decisionFiles)) return { deploymentId, runId, registered: null };
  return { deploymentId, runId, registered: { definition: definition as EngineDefinitionIdentity, decisionFiles: decisionFiles as readonly string[] } };
}

/**
 * What the engine recorded for `definition`, which needs neither the deployment's label nor its Workflow: the ordinal it registered
 * the version under, or `null` for one it refused. Without a record the answer is `null`. A registration of the same version is
 * answered by this record for good, whatever DMN files it brings. A question without an answer is thrown.
 */
export async function engineRecordedVersion(host: EngineHost, definition: EngineDefinitionIdentity, sendBeforeEpochMs: number):
  Promise<Readonly<{ deploymentId: number | null }> | null> {
  const record = await sendingBefore(sendBeforeEpochMs, () => host.population.deployment(engineDeploymentRequestId(definition)));
  return record === null ? null : { deploymentId: "deploymentId" in record.answer ? record.answer.deploymentId : null };
}

/** The result of a registration the population decided. */
function decided(answer: DeploymentAnswer): Registered {
  if ("refused" in answer) {
    return { status: EngineDeploymentStatus.Refused, failure: { code: answer.refused, evidence: `The population refused the deployment (${answer.refused}).` } };
  }
  const { deploymentId, versions, deployedAtMs } = answer;
  return { status: EngineDeploymentStatus.Registered, deploymentId, versions, deployedAtMs };
}

/**
 * The refusal of a program past the host's byte bound (`host.capacity.program`). A deployment asks it before kernel
 * admission, whose work grows faster than the program does: a program no population takes is not worth admitting, and its
 * size is the refusal it gets whatever admission would say of it.
 */
export function programCapacityRefusal(program: JsonValue): EngineFailure | null {
  if (canonicalBytes(program) <= chainCapacity.programBytes) return null;
  const code = capacityCode(CapacityBound.Program);
  return { code, evidence: `The program exceeds the host's ${String(chainCapacity.programBytes)}-byte bound (${code}).${decisionTablesShare(program)}` };
}

function decisionTablesShare(program: JsonValue): string {
  const files = member(program, "decisionResources");
  return Array.isArray(files) && files.length > 0 ? ` Its decision tables take ${kibibytes(canonicalBytes(files as JsonValue))} KiB of ${kibibytes(canonicalBytes(program))}.` : "";
}

/** The code of a registration not taken because another deployment changed what the version calls at each try (`callerTries`). */
export const engineCalledOvertakenCode: string = calledOvertakenCode;

/** What a document that can be deployed compiles to. `unbound` says why it cannot register now: one entry for each process that stands for none of its Calls. */
export type EngineDeployableCompilation =
  | EngineAcceptedDefinitionCompilation & Readonly<{ unbound: readonly EngineUnboundCall[] }>
  | EngineRejectedDefinitionCompilation;

/**
 * Compiles a document for deployment to `host`'s population as its registration will, which `compileBpmnDefinition` does not: a program
 * over the host's byte bound is refused before admission (`programCapacityRefusal`), and one that calls processes of other deployments
 * is compiled with the newest of each. Where one of its Calls is bound to nothing, the document's own refusals come first, and without
 * any it is accepted as `unbound`: a called process that is on its way can still make it a version.
 */
export async function compileDefinitionForDeployment(
  request: EngineDefinitionCompilationRequest & Readonly<{ host: EngineHost }>,
): Promise<EngineDeployableCompilation> {
  const { host } = request;
  const read = await readDefinition(request);
  if (!("decoded" in read)) return read;
  const oversized = programCapacityRefusal(read.program);
  if (oversized !== null) return rejected(read.source, oversized.code, null, oversized.evidence);
  // The population refuses these only at the registration, for good: the version would be stored and its number used up.
  const unnamed = processKeyRefusal(read.decoded) ?? identifierRefusal({ deploymentId: 0, versions: [], program: read.program as KernelJson }, read.decoded);
  if (unnamed !== null) return rejected(read.source, unnamed.code, null, unnamed.evidence);
  const accepted = (unbound: readonly EngineUnboundCall[]): EngineDeployableCompilation => ({ ...compiledDefinition(read).compilation, unbound });
  const own = async (): Promise<EngineRejectedDefinitionCompilation | null> =>
    await admissionRejection(read, admissionWaitMs, (error) => { reportUnanswered(host, error); });
  if (!callsOthers(read.program)) return await own() ?? accepted([]);
  const caller = await callerProgram(host, read.program, read.decoded);
  if (!("unbound" in caller)) return await callerRejection(host, read, caller) ?? accepted([]);
  const rejection = await own();
  const [first, ...rest] = (rejection?.diagnostics ?? []).filter(({ code, element }) =>
    code !== calledProcessMissingCode || !openCalls(read.program as KernelJson).some((open) => open.element === element));
  if (first === undefined && ownDefects(caller).length > 0) {
    const { code, evidence } = together(ownDefects(caller));
    return rejected(read.source, code, null, evidence);
  }
  return rejection === null || first === undefined ? accepted(caller.unbound)
    : { ...rejection, diagnostics: [first, ...rest, ...caller.unbound.map(({ code, evidence }) => ({ code, element: null, evidence }))] };
}

/** The refusal of a document one of whose processes has an identifier that no population takes; it is ASCII, so its bytes are its characters. */
function processKeyRefusal(decoded: Program): EngineFailure | null {
  const long = declaredProcesses(decoded).find((key) => key.length > populationCapacity.processKeyBytes);
  return long === undefined ? null : { code: processKeyBoundCode,
    evidence: `The process identifier ${long} has ${String(long.length)} characters. The engine takes at most ${String(populationCapacity.processKeyBytes)}.` };
}

/** How long an operation waits for an admission whose answer it can do without: classifying a refusal, and whatever is asked of a stored version. */
const dispensableWaitMs = 5_000;

export type EngineStoredCompilationRequest = EngineDefinitionCompilationRequest & Readonly<{ host: EngineHost }>;

/**
 * Compiles a stored version for an operation of it. An admission that does not finish keeps none back, since the version's
 * registration decides afterwards, and a program registers only after a verdict, the Worker's own: nothing starts that is not registered
 * with this very program, because each start compares the registration and its digest (`registeredDeployment`,
 * `sendableStart`). A Message to the version's instances starts nothing and needs the registration alone. So no clock
 * decides whether a deployed version runs, and one that cannot run is told by its true cause. The Worker has the program
 * of each Run judged again, and a refusal then decides (docs/TEMPORAL-PROCESS-LIFECYCLE-SPEC.md, "Verdict before the Workflow").
 *
 * A document that calls processes of other deployments is no program admission accepts by itself. It is not asked, for the same
 * reason: the version's registration decided on the assembled program. Its host requirements are then those of the document alone.
 */
export async function compileStoredProgram(request: EngineStoredCompilationRequest):
  Promise<CompiledDefinition | EngineRejectedDefinitionCompilation> {
  const { host } = request;
  const read = await readDefinition(request);
  if (!("decoded" in read)) return read;
  if (callsOthers(read.program)) return compiledDefinition(read);
  const admitted = await admitDefinition(read, dispensableWaitMs, (error) => { reportUnanswered(host, error); });
  return "program" in admitted || admitted.diagnostics[0].code !== engineAdmissionNoVerdictCode ? admitted : compiledDefinition(read);
}

/** `compileBpmnDefinition` for a stored version (`compileStoredProgram`). */
export async function compileStoredBpmnDefinition(request: EngineStoredCompilationRequest): Promise<EngineDefinitionCompilationResult> {
  const compiled = await compileStoredProgram(request);
  return "program" in compiled ? compiled.compilation : compiled;
}

/** A definition version's registered deployment with the registration that answered it and the digest of the program it runs. */
export type EngineRegisteredDeployment =
  Extract<DeploymentAnswer, { readonly deploymentId: number }> & Readonly<{ deploymentRequestId: string; programSha256: string }>;

/**
 * The registered deployment of `definition`, or `definition-not-deployed` when no registration holds it or the
 * population refused it. It is for operations that run the registered program or only name it; a fresh start, which sends
 * a compiled program, needs `registeredDeployment`.
 */
export async function engineDeployment(host: EngineHost, definition: EngineDefinitionIdentity):
  Promise<EngineRegisteredDeployment | EngineFailure> {
  const record = await host.population.deployment(engineDeploymentRequestId(definition));
  return record === null || "refused" in record.answer
    ? { code: engineDefinitionNotDeployedCode, evidence: "No population registration holds the definition version." }
    : { ...record.answer, deploymentRequestId: record.deploymentRequestId, programSha256: record.digest };
}

/** The digest a program registers under, which every comparison with the registration uses. */
export function programSha256(compiled: CompiledDefinition): string {
  return sha256Hex(canonicalJson(compiled.program.ofDocument));
}

/**
 * Why a start of `compiled` may not run under a deployment: it registered another program, because other DMN files were sent
 * than the version has, or because the engine compiles the same ones otherwise since. The two digests decide; the registration
 * is read only to tell which it was. Where it cannot be read the refusal is as definite and names neither, and a read that
 * failed is reported.
 */
export async function programChanged(host: EngineHost, registered: Readonly<{ deploymentId: number; programSha256: string }>,
  compiled: CompiledDefinition, compiledSha256 = programSha256(compiled)): Promise<EngineFailure | null> {
  if (registered.programSha256 === compiledSha256) return null;
  const otherFiles = await otherDecisionFiles(host, registered.deploymentId, compiled.compilation.resources)
    .catch((error: unknown) => { reportUnanswered(host, error); return null; });
  const why = otherFiles === null
    ? "The program of this request is not the one the definition version registered, so the engine refused it. Why cannot be told, " +
      "because the registered program cannot be read."
    : "The engine now compiles the definition version to another program than the registered one, so it refused this request.";
  return {
    code: engineProgramChangedCode,
    evidence: otherFiles ? otherFilesEvidence : `${why} Deploy the document again and start the new version. ` +
      "What the version started or scheduled before keeps running the registered program.",
  };
}

/**
 * Whether the engine holds `version` with another program than `compiled`, as after an update of its reader: then its instances run
 * that one, and a fresh start is refused (`programChanged`). `null` where the engine holds no such version.
 */
export async function registeredOtherwise(host: EngineHost, compiled: CompiledDefinition, version: number): Promise<boolean | null> {
  const deployment = await engineDeployment(host, atVersion(compiled, version).compilation.definition);
  return "code" in deployment ? null : deployment.programSha256 !== programSha256(compiled);
}

/** The registered deployment a fresh operation of `compiled` runs under, or the refusal of an unregistered or changed program. */
export async function registeredDeployment(host: EngineHost, compiled: CompiledDefinition):
  Promise<EngineRegisteredDeployment | EngineFailure> {
  const deployment = await engineDeployment(host, compiled.compilation.definition);
  return "code" in deployment ? deployment : await programChanged(host, deployment, compiled) ?? deployment;
}

/** A program that may be sent to run, with what it needs from its host. */
export type RunnableProgram = Readonly<{ program: JsonValue; requirements: EngineHostRequirements }>;

/**
 * What a fresh operation of `compiled` runs. A document that calls no process of another deployment registers the very program it
 * compiles to, which a start compares by its digest, so nothing is read for it. Any other runs the program its version registered:
 * assembled anew it could hold newer called processes than the version, and only that program tells what those need.
 */
export async function runnableProgram(host: EngineHost, compiled: CompiledDefinition): Promise<RunnableProgram | EngineFailure> {
  const { ofDocument } = compiled.program;
  if (!callsOthers(ofDocument)) return { program: ofDocument, requirements: compiled.compilation.hostRequirements };
  const deployment = await registeredDeployment(host, compiled);
  if ("code" in deployment) return deployment;
  return await registeredProgram(host, deployment.deploymentId) ?? {
    code: deploymentLostCode, evidence: "The program the version registered can no longer be read, because Temporal no longer holds " +
      "its deployment's Workflow or holds it closed in a state that answers nothing. Deploy the document again and use the new version.",
  };
}

/** The program `deploymentId` registered, `null` where Temporal no longer answers for its Workflow. */
export async function registeredProgram(host: EngineHost, deploymentId: number): Promise<RunnableProgram | null> {
  const registered = await host.population.registered(deploymentId);
  if (registered === null) return null;
  return { program: registered.program, requirements: hostRequirements(decodedRegistered(registered.program)) };
}

function decodedRegistered(registered: JsonValue): Program {
  const program = decodeProgram(registered);
  if (!program.ok) throw new TypeError(`a registered program decodes: ${program.refusal}`);
  return program.value;
}

/** The channels on which one process of a version waits, `null` for the process that the version starts. */
export type EngineProcessCorrelatedChannels = Readonly<{ definition: EngineCalledDefinition | null; channels: readonly EngineCorrelatedChannel[] }>;

/**
 * The channels on which instances of the registered version `definition` can wait for a correlated Message, for each of its processes
 * apart, since two files can give one element ID each; `null` where the version is not registered or Temporal no longer answers for
 * its program.
 */
export async function registeredCorrelatedChannels(host: EngineHost, definition: EngineDefinitionIdentity):
  Promise<readonly EngineProcessCorrelatedChannels[] | null> {
  const deployment = await engineDeployment(host, definition);
  const registered = "code" in deployment ? null : await host.population.registered(deployment.deploymentId);
  if (registered === null) return null;
  const program = decodedRegistered(registered.program);
  const placed = program.elements.map((element) => ({ element, process: programProcessOf(program, elementHeader(element)) }));
  return [null, ...program.processes].map((process) => ({
    definition: process?.definition ?? null,
    // An element belongs to one process whole, with what it encloses, so the kernel answers for each as for a program of its own.
    channels: programCapabilities({ ...program, elements: placed.filter((one) => one.process === process).map(({ element }) => element) }).correlatedChannels,
  }));
}

/**
 * The registered deployment a start runs under, with the registration it was read from (`engineDeploymentRequestId`) and
 * the digest of the program that registered. The dispatch compares both with the start it sends: two versions of the same
 * bytes register the same digest, so the digest alone does not name the version. A registration is never withdrawn or
 * replaced, so one read before a start is stored or dispatched serves that start whenever it is sent, by the process and
 * the host that read it: a scope is not stored, copied or handed to another host.
 */
export type EngineDeploymentScope = PopulationScope & Readonly<{ deploymentRequestId: string; programSha256: string }>;

/**
 * The population each scope was read from. Deployment numbers count within one population, and two of them may have the
 * same name in different stores, so nothing a scope says of itself tells whether its number means the same in another.
 */
const scopeIssuers = new WeakMap<EngineDeploymentScope, PopulationHost>();

export function deploymentScope(host: EngineHost, deployment: EngineRegisteredDeployment): EngineDeploymentScope {
  const scope = Object.freeze({
    population: host.population.population,
    deploymentId: deployment.deploymentId,
    deploymentRequestId: deployment.deploymentRequestId,
    programSha256: deployment.programSha256,
  });
  scopeIssuers.set(scope, host.population);
  return scope;
}

/** Whether `scope` is the very object this process read from `host`'s population; a copy of one is not. */
export function scopeIssuedBy(host: EngineHost, scope: EngineDeploymentScope): boolean {
  return scopeIssuers.get(scope) === host.population;
}

/** The deployment a stored start of `definition` runs under, or `definition-not-deployed`; its dispatch compares the program. */
export async function engineDeploymentScope(host: EngineHost, definition: EngineDefinitionIdentity):
  Promise<EngineDeploymentScope | EngineFailure> {
  const deployment = await engineDeployment(host, definition);
  return "code" in deployment ? deployment : deploymentScope(host, deployment);
}

type Failed = Extract<EngineDeploymentResult, { readonly failure: EngineFailure }>;

type StoredVersion = Omit<EngineDeploymentRequest, "host" | "sourceOverlay" | "resources"> &
  Readonly<{ sourceOverlay: EngineSourceOverlaySelection | null; resources: readonly EngineResourceSelection[] }>;

/** The request's own copy, taken before anything is awaited, since the caller may use its objects and buffers again. */
function snapshot(request: EngineDeploymentRequest): StoredVersion {
  return {
    bytes: requireBytes(request.bytes, "bytes"),
    sourceOverlay: snapshotOverlay(request.sourceOverlay),
    resources: snapshotResources(request.resources),
    sourceId: requireWireString(request.sourceId, "sourceId"),
    expectedSha256: requireWireString(request.expectedSha256, "expectedSha256"),
    profile: snapshotProfile(request.profile),
    expectedProcessId: requireWireString(request.expectedProcessId, "expectedProcessId"),
    version: request.version,
    limits: { maxBytes: request.limits.maxBytes },
  };
}

/** The failure of a source, an overlay or a DMN file whose bytes do not have the digest it was stored with, or `null`. */
function damagedArtifact({ bytes, expectedSha256, sourceOverlay, resources }: StoredVersion): Failed | null {
  const artifacts = [["source", bytes, expectedSha256] as const,
    ...sourceOverlay === null ? [] : [["source overlay", sourceOverlay.bytes, sourceOverlay.sha256] as const],
    ...resources.map((resource) => [`DMN file ${resource.name}`, resource.bytes, resource.sha256] as const)];
  for (const [name, content, expected] of artifacts) {
    const actual = sha256Hex(content);
    if (actual !== expected) {
      return { status: EngineDeploymentStatus.IntegrityFailure, failure: { code: EngineDeploymentIntegrityCode.CompilationRejected,
        evidence: `The bytes of the stored ${name} have the digest ${actual}, not the ${expected} they were stored with.` } };
    }
  }
  return null;
}

/**
 * The stored version, read and compiled from its own document alone. One whose Calls name processes of other deployments is no
 * program admission accepts, so it is not admitted here but once it is assembled.
 */
async function readStored(stored: StoredVersion, host: EngineHost): Promise<Readonly<{ read: ReadDefinition; compiled: CompiledDefinition }> | Failed> {
  const { sourceId, expectedSha256, profile, expectedProcessId, version } = stored;
  const read = await readDefinition(stored);
  if (!("decoded" in read)) return notCompiled(read);
  const oversized = programCapacityRefusal(read.program);
  if (oversized !== null) return unproducible(oversized.code, oversized.evidence);
  const admitted = callsOthers(read.program) ? compiledDefinition(read)
    : await admitDefinition(read, admissionWaitMs, (error) => { reportUnanswered(host, error); });
  if (!("program" in admitted)) return notCompiled(admitted);
  const compiled = atVersion(admitted, version);
  const { source, definition } = compiled.compilation;
  if (source.id !== sourceId || source.sha256 !== expectedSha256 || definition.ref.definitionKey !== expectedProcessId ||
      definition.profile !== profile.id) {
    return unproducible(EngineDeploymentIntegrityCode.IdentityDrift,
      "Compiled source and definition identity did not match the stored definition version.");
  }
  return { read, compiled };
}

/** What a stored version that did not compile is for its registration: a limit of this engine's judges nothing. */
function notCompiled(rejection: EngineRejectedDefinitionCompilation): Failed {
  const failure = storedCompilationFailure(rejection, EngineDeploymentIntegrityCode.CompilationRejected);
  return { status: compilationLimitCodes.has(failure.code) ? EngineDeploymentStatus.Undecided : EngineDeploymentStatus.Unproducible, failure };
}

function unproducible(code: string, evidence: string): Failed {
  return { status: EngineDeploymentStatus.Unproducible, failure: { code, evidence } };
}
