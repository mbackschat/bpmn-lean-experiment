/**
 * Compilation: the kernel reader turns exact BPMN bytes into the kernel IL under the profile's options, kernel admission
 * accepts or refuses it with a stable code, and the accepted definition publishes what a host needs before any instance
 * runs (`Kernel.Host.hostRequirements`, `definitionCapabilities`). The program itself stays inside Product 1.
 */
import { ReadRefusalCode, declaredSourceEncoding, kernelProfileOptions, readKernelProgram, shortened, type HistoryTimeToLive, type KernelRead } from "@bpmn-lean/bpmn-source";
import {
  capabilitiesJson,
  decodeProgram,
  definitionCapabilities,
  elementStart,
  hostRequirements,
  programElement,
  rootStarts,
  type Program,
} from "@bpmn-lean/kernel";
import type { AdmissionRefusal } from "@bpmn-lean/kernel/admission";
import { programAdmission, type AdmissionReporter } from "@bpmn-lean/temporal-host/admission";
import { admissionNoVerdictCode } from "@bpmn-lean/temporal-host/host";

import {
  ordinal,
  overlayIdentity,
  requireBytes,
  requireWireString,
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
  type EngineSourceIdentity,
  type EngineSourceOverlaySelection,
  type JsonValue,
} from "./common.js";
import { callRemedy, calledElsewhere, calledProcessMissingCode, declaredProcesses, olderOwnVersion } from "./caller-program.js";
import { engineDefinitionCapabilitiesFromJson, type EngineDefinitionCapabilities } from "./definition-capabilities.js";
import { definitionUserTasks, type EngineDefinitionUserTask } from "./definition-user-tasks.js";
import { decisionRefusals, firstPlaces, resourcesRefusal, taskRemedy, type RefusedPlaces } from "./definition-resources.js";
import { starterNotices } from "./starter-variable.js";

/** `Kernel.Host.Requirements`: what a program needs from its host. */
export type EngineHostRequirements = ReturnType<typeof hostRequirements>;

/**
 * One refusal: its stable code, the BPMN element concerned and the text for the author. A refusal in a DMN file has no element,
 * since a caller looks one up in the BPMN source; its evidence names the file, the decision and the rule or column.
 */
export type EngineDiagnostic = Readonly<{ code: string; element: string | null; evidence: string }>;

/**
 * Something an accepted source holds that the engine does not execute and its author must be told: a stable code, the id
 * of the BPMN element concerned and the id of what the notice is about (`ReaderNotice`). It is no refusal.
 */
export type EngineDefinitionNotice = Readonly<{ code: string; element: string; detail: string }>;

export enum EngineDefinitionCompilationStatus {
  Accepted = "accepted",
  Rejected = "rejected",
}

export type EngineDefinitionCompilationRequest = Readonly<{
  bytes: Uint8Array;
  sourceId: string;
  /** When given, a source with another digest is refused before parsing. */
  expectedSha256?: string;
  profile: EngineProfile;
  sourceOverlay?: EngineSourceOverlaySelection | null;
  /** The DMN files deployed with the source, in any order; their names end in `.dmn` or `.dmn11.xml`. None when absent. */
  resources?: readonly EngineResourceSelection[];
  /** `maxBytes` bounds the source and its DMN files together. */
  limits: EngineLimits;
}>;

/** A DMN file of an accepted compilation with the ids of its decisions, by which Business Rule Tasks name them, in the file's order. */
export type EngineDecisionFile = EngineResourceIdentity & Readonly<{ decisions: readonly string[] }>;

export type EngineAcceptedDefinitionCompilation = Readonly<{
  status: EngineDefinitionCompilationStatus.Accepted;
  source: EngineSourceIdentity;
  definition: EngineDefinitionIdentity;
  /** The DMN files read with the source, in the order of their names; a caller stores them with the version, since `definition` does not name them. */
  resources: readonly EngineDecisionFile[];
  hostRequirements: EngineHostRequirements;
  capabilities: EngineDefinitionCapabilities;
  userTasks: readonly EngineDefinitionUserTask[];
  /** Its Start Events that a publication without a payload never starts. */
  startsNeedingPayload: readonly string[];
  /** Empty when the engine executes everything it accepted. */
  notices: readonly EngineDefinitionNotice[];
  /** What the process says of the days that the history of an ended instance is kept. The engine keeps and deletes nothing by it: that is its caller's part. */
  historyTimeToLive: HistoryTimeToLive;
  /** The keys of the processes that its deployment gives a version to: its own first, then the other ones of the document. */
  declaredProcesses: readonly string[];
  /** The keys of the processes that the document calls and does not contain. */
  calledElsewhere: readonly string[];
}>;

export type EngineRejectedDefinitionCompilation = Readonly<{
  status: EngineDefinitionCompilationStatus.Rejected;
  source: EngineSourceIdentity;
  /**
   * Every refusal admission reports, one per check and element, in admission's order; the first is the deciding one. A refusal
   * of the DMN files is there once for each refused part, up to `engineRefusedPlaceLimit`, in the order of the files' names, so
   * its first part need not be the one that decided.
   */
  diagnostics: readonly [EngineDiagnostic, ...EngineDiagnostic[]];
  /**
   * Whether every admission check ran and `diagnostics` names all it found: false when a refusal skipped a check that reads
   * its guarantee, when the DMN files have more refused parts than an answer lists, or when reading or decoding refused, which
   * stop at their first refusal.
   */
  complete: boolean;
}>;

export type EngineDefinitionCompilationResult = EngineAcceptedDefinitionCompilation | EngineRejectedDefinitionCompilation;

/**
 * The program a document compiles to by itself. What a version runs is the program it registered, which holds processes of other
 * deployments where the document calls some, so this one is compared and assembled but not sent to run (`runnableProgram`). It is an
 * interface, which no JSON value is, so that the compiler refuses it where a program is sent.
 */
export interface DocumentProgram { readonly ofDocument: JsonValue }

/** An accepted compilation of a document, together with its program; internal to Product 1. */
export type CompiledDefinition = Readonly<{
  compilation: EngineAcceptedDefinitionCompilation;
  program: DocumentProgram;
}>;

/** Compiles one source of its own; a stored version compiles through `compileStoredBpmnDefinition`. */
export async function compileBpmnDefinition(
  request: EngineDefinitionCompilationRequest,
): Promise<EngineDefinitionCompilationResult> {
  const read = await readDefinition(request);
  const compiled = "decoded" in read ? await admitDefinition(read, admissionWaitMs, () => undefined) : read;
  return "program" in compiled ? compiled.compilation : compiled;
}

/** A source the reader read and the kernel decoded, before admission. */
export type ReadDefinition = Readonly<{
  source: EngineSourceIdentity;
  profile: EngineProfile;
  overlay: ReturnType<typeof snapshotOverlay>;
  /** In the order in which the program holds their tables. */
  resources: readonly EngineResourceIdentity[];
  refusedTimesToLive: Extract<KernelRead, { kind: "read" }>["refusedTimesToLive"];
  program: JsonValue;
  decoded: Program;
  notices: readonly EngineDefinitionNotice[];
  historyTimeToLive: HistoryTimeToLive;
}>;

/** The answer for a source whose admission did not finish (`AdmissionUnfinished`): it accepts nothing and judges nothing. */
export const engineAdmissionNoVerdictCode = admissionNoVerdictCode;

/**
 * How long the compilation of a document may wait for its admission: two runs and a second more, so of two extreme models
 * sent at once both get their run and their own answer. A third at the same moment is not reached. Of the 30 s in which the
 * platform answers a request, 9 are left for all else it does with one, at most 5 of them for a Call into another deployment.
 */
export const admissionWaitMs = 21_000;

/**
 * The refusals that say nothing about a stored version, which was compiled under the limits it was deployed with: the byte
 * limit of a source with its DMN files and their number, the end of an admission, and every failure of the parser. The
 * parser read the very same bytes when the version was deployed, so it fails on them only in another release: the version is
 * kept and waits for a release that reads it.
 */
export const compilationLimitCodes: ReadonlySet<string> =
  new Set([ReadRefusalCode.SourceTooLarge, ReadRefusalCode.ParserFailure, engineAdmissionNoVerdictCode]);

/** Why a stored version did not compile: the limit's own code when a limit kept it from compiling, else `otherwise`. */
export function storedCompilationFailure({ diagnostics: [{ code, evidence }] }: EngineRejectedDefinitionCompilation, otherwise: string): EngineFailure {
  return { code: compilationLimitCodes.has(code) ? code : otherwise, evidence };
}

/** Reads and decodes one source; a refusal is one diagnostic with the reader's or the decoder's code. */
export async function readDefinition(
  request: EngineDefinitionCompilationRequest,
): Promise<ReadDefinition | EngineRejectedDefinitionCompilation> {
  const bytes = requireBytes(request.bytes, "bytes");
  const sourceId = requireWireString(request.sourceId, "sourceId");
  const profile = snapshotProfile(request.profile);
  const overlay = snapshotOverlay(request.sourceOverlay);
  const selected = snapshotResources(request.resources);
  const limits = { maxBytes: request.limits.maxBytes };
  const unread: EngineSourceIdentity = {
    id: sourceId,
    sha256: sha256Hex(bytes),
    byteLength: bytes.byteLength,
    declaredEncoding: declaredSourceEncoding(bytes),
    decodedAs: null,
  };
  const unreadable = resourcesRefusal(selected, bytes.byteLength, limits.maxBytes, ReadRefusalCode.SourceTooLarge);
  if (unreadable !== null) return rejected(unread, unreadable.code, null, unreadable.evidence);
  const read = await readKernelProgram({
    bytes,
    ...(request.expectedSha256 === undefined ? {} : { expectedSha256: request.expectedSha256 }),
    overlay,
    profile: profile.id,
    limits,
    decisions: selected,
  }, kernelProfileOptions(profile.relations));
  if (read.kind === "refused") return rejected(unread, read.code, read.element, read.evidence);
  // The reader decodes only UTF-8 and refuses every other declared encoding.
  const source: EngineSourceIdentity = { ...unread, decodedAs: "UTF-8" };
  // The reader's output is plain JSON; a round trip drops nothing and detaches it from the reader.
  const programJson = JSON.parse(JSON.stringify(read.program)) as JsonValue;
  const decoded = decodeProgram(programJson);
  if (!decoded.ok) return rejected(source, "kernel.decode", null, decoded.refusal);
  return { source, profile, overlay, resources: selected.map(({ name, sha256 }) => ({ name, sha256 })),
    refusedTimesToLive: read.refusedTimesToLive, program: programJson, decoded: decoded.value,
    notices: [...read.notices, ...starterNotices(decoded.value)], historyTimeToLive: read.historyTimeToLive };
}

/** What the author of a model can do about its Messages, where the code alone does not tell it. */
const messageRemedies: ReadonlyMap<string, string> = new Map([
  ["message.unspecified", "the element names no Message, so choose one for it in the modeler, or create one and give it a name"],
  ["message.unnamed", "the Message of the element has no name, by which it is addressed, so give it one in the modeler"],
  ["start.messageNameExpression", "the Message begins the process, when there is no variable yet to compute its name from, so give it a fixed name without an expression"],
]);

/** What the author of a model can do about a refusal of its Messages, `null` where the code alone tells it. */
function messageRemedy(program: Program, code: string): string | null {
  if (code !== "message.duplicateName") return messageRemedies.get(code) ?? null;
  const starts = programCapabilities(program).starts.flatMap(({ startEventId, trigger }) =>
    trigger.kind === "message" && trigger.messageName !== null ? [{ startEventId, name: trigger.messageName }] : []);
  // The kernel names no element of the two. All Start Events of the process wait in one place, so two of them with one name are such a pair.
  const pair = starts.flatMap((first, index) => starts.slice(index + 1).filter(({ name }) => name === first.name).map((second) => ({ first, second })))[0];
  const which = pair === undefined
    ? "two Events that wait in one place have Messages of the same name: two Start Events of one process, two Event Sub-Processes side by side, " +
      "an Event Sub-Process and a boundary Event of the Sub-Process around it, two boundary Events of one step, a Receive Task and its own boundary Event, " +
      "or two Events behind one Event-Based Gateway; so"
    : `the Start Events \`${pair.first.startEventId}\` and \`${pair.second.startEventId}\` have Messages of the same name \`${pair.first.name}\`, so`;
  return `${which} nobody could tell which one a Message means; give each Message its own name, or keep only one of the Events`;
}

/**
 * One admission refusal as a diagnostic: a refusal of a pair names its other elements, and one about a property its
 * expanded name, only in the evidence, so the diagnostic's shape stays one element.
 */
function admissionDiagnostic(program: Program, json: JsonValue, refusal: AdmissionRefusal): EngineDiagnostic {
  const older = refusal.code === calledProcessMissingCode && refusal.element !== null ? olderOwnVersion(json, program, refusal.element) : null;
  if (older !== null) return { code: refusal.code, element: refusal.element, evidence: older };
  const named = refusal.related.length === 0 ? "" : `; elements ${JSON.stringify([refusal.element, ...refusal.related])}`;
  const property = refusal.property === null ? ""
    : `; property ${refusal.property.namespace === null ? "" : `{${refusal.property.namespace}}`}${refusal.property.localName}`;
  const help = taskRemedy(program, refusal.code, refusal.element) ?? callRemedy(json, refusal.code, refusal.element) ?? messageRemedy(program, refusal.code);
  return { code: refusal.code, element: refusal.element,
    evidence: `Kernel admission refused the definition: ${refusal.code}${named}${property}${help === null ? "" : `; ${help}`}.` };
}

/** The code of the one deployment fact a DMN file can record, which names no element (`refusedTimesToLive`). */
const refusedTimeToLiveCode = "deployment.historyTimeToLive";

/** The refusals as diagnostics, where one about the DMN files says which part of which file, and whether every part is named. */
function admissionDiagnostics(read: ReadDefinition, refusals: readonly AdmissionRefusal[]):
  Readonly<{ diagnostics: EngineDiagnostic[]; complete: boolean }> {
  const none: RefusedPlaces = { places: [], complete: true };
  const inFiles = refusals.some(({ element }) => element === null)
    ? firstPlaces(decisionRefusals(read.decoded, read.resources.map(({ name }) => name))) : none;
  const times = firstPlaces(read.refusedTimesToLive.map((refused) => ({ code: refusedTimeToLiveCode, ...refused })));
  const answers = refusals.map((refusal) => {
    const { places, complete } = refusal.element !== null ? none : refusal.code === refusedTimeToLiveCode ? times
      : refusal.code === inFiles.places[0]?.code ? inFiles : none;
    const located = [...places].sort((left, right) => ordinal(left.file, right.file)).map(({ code, file, evidence }): EngineDiagnostic =>
      ({ code, element: null, evidence: `Kernel admission refused the definition: ${code}; ${shortened(file)}: ${evidence}.` }));
    return { diagnostics: located.length > 0 ? located : [admissionDiagnostic(read.decoded, read.program, refusal)], complete };
  });
  return { diagnostics: answers.flatMap(({ diagnostics }) => diagnostics), complete: answers.every(({ complete }) => complete) };
}

/** Admits a decoded source: its compilation, or why it has none (`admissionRejection`). */
export async function admitDefinition(read: ReadDefinition, waitMs: number, report: AdmissionReporter):
  Promise<CompiledDefinition | EngineRejectedDefinitionCompilation> {
  return await admissionRejection(read, waitMs, report) ?? compiledDefinition(read);
}

/**
 * Why a decoded source is not admitted: every refusal the kernel reports, each naming its refused element, or after `waitMs` at the
 * latest `host.admission.noVerdict`, whose cause `report` is told. `null` admits it.
 */
export async function admissionRejection(read: ReadDefinition, waitMs: number, report: AdmissionReporter):
  Promise<EngineRejectedDefinitionCompilation | null> {
  const verdict = await programAdmission.admit(read.program, waitMs, report);
  if (verdict === "undecodable") throw new TypeError("the admission could not read a program that was decoded here");
  if ("unfinished" in verdict) return rejected(read.source, engineAdmissionNoVerdictCode, null, verdict.unfinished.evidence);
  const { diagnostics: [first, ...rest], complete } = admissionDiagnostics(read, verdict.refusals);
  if (first === undefined) return null;
  return { status: EngineDefinitionCompilationStatus.Rejected, source: read.source, diagnostics: [first, ...rest],
    complete: complete && verdict.skipped.length === 0 };
}

/** The Start Events of the process that store what their Message brings: a publication without a payload is refused there (`message-payload-required`). */
function startsNeedingPayload(program: Program): readonly string[] {
  const begunByMessage = new Set(programCapabilities(program).starts.flatMap(({ startEventId, trigger }) => trigger.kind === "message" ? [startEventId] : []));
  return rootStarts(program).flatMap(([publicId, id]) => {
    const element = programElement(program, id);
    const start = element === null ? null : elementStart(element);
    return begunByMessage.has(publicId) && start !== null && (start[1].subscription?.outputs.length ?? 0) > 0 ? [publicId] : [];
  });
}

export function programCapabilities(program: Program): EngineDefinitionCapabilities {
  return engineDefinitionCapabilitiesFromJson(capabilitiesJson(definitionCapabilities(program)));
}

/** What a source compiles to, for a caller that knows it is admitted or lets its registration decide. */
export function compiledDefinition({ source, profile, overlay, resources, program, decoded, notices, historyTimeToLive }: ReadDefinition): CompiledDefinition {
  return {
    program: { ofDocument: program },
    compilation: {
      status: EngineDefinitionCompilationStatus.Accepted,
      source,
      definition: {
        ref: { definitionKey: decoded.identity.processId, version: null, sha256: source.sha256 },
        profile: profile.id,
        sourceOverlay: overlayIdentity(overlay),
      },
      resources: decoded.decisionResources.map(({ decisions }, index) => ({ ...resources[index]!, decisions: decisions.map(({ id }) => id) }))
        .sort((left, right) => ordinal(left.name, right.name)),
      hostRequirements: hostRequirements(decoded),
      capabilities: programCapabilities(decoded),
      userTasks: definitionUserTasks(decoded),
      startsNeedingPayload: startsNeedingPayload(decoded),
      notices,
      historyTimeToLive,
      declaredProcesses: declaredProcesses(decoded),
      calledElsewhere: calledElsewhere(program),
    },
  };
}

/** What the reading of a source tells: the notices to its author, the User Tasks they are about, and the keys of its processes, its own first. */
export type EngineDefinitionReading = Readonly<{
  notices: readonly EngineDefinitionNotice[]; userTasks: readonly EngineDefinitionUserTask[]; declaredProcesses: readonly string[];
  /** What the source compiles to, admitted or not, for a comparison with a registration (`registeredOtherwise`). */
  compiled: CompiledDefinition;
}>;

/**
 * The notices of a source, from its reading alone, or the reader's refusal. Admission is not asked, because it adds none and
 * a busy or slow one would keep them back; so what is told here says nothing about whether the source is admitted.
 */
export async function readDefinitionNotices(request: EngineDefinitionCompilationRequest): Promise<EngineDefinitionReading | EngineRejectedDefinitionCompilation> {
  const read = await readDefinition(request);
  return "decoded" in read ? { notices: read.notices, userTasks: definitionUserTasks(read.decoded), declaredProcesses: declaredProcesses(read.decoded), compiled: compiledDefinition(read) } : read;
}

/** `read` with `program` in place of its document's own, assembled with processes of other deployments, for its admission. */
export function withProgram(read: ReadDefinition, program: JsonValue): ReadDefinition {
  const decoded = decodeProgram(program);
  if (!decoded.ok) throw new TypeError(`an assembled program does not decode: ${decoded.refusal}`);
  return { ...read, program, decoded: decoded.value };
}

/** The one coded refusal of a stage that stops at its first, so the report is not complete. */
export function rejected(source: EngineSourceIdentity, code: string, element: string | null, evidence: string):
  EngineRejectedDefinitionCompilation {
  return { status: EngineDefinitionCompilationStatus.Rejected, source, diagnostics: [{ code, element, evidence }], complete: false };
}

/** The compiled definition as the deployed `version` the platform stored it under. */
export function atVersion(compiled: CompiledDefinition, version: number): CompiledDefinition {
  if (!Number.isSafeInteger(version) || version <= 0) throw new RangeError("version must be a positive safe integer");
  const { compilation } = compiled;
  return {
    program: compiled.program,
    compilation: {
      ...compilation,
      definition: { ...compilation.definition, ref: { ...compilation.definition.ref, version } },
    },
  };
}

/** The host capability names, one per `EngineHostRequirements` flag, in the order refusals are reported. */
export type EngineHostCapability = "timers" | "messages" | "effects" | "userTasks" | "calls";

/** What a deployment's Workers serve; a program needing an unserved capability is refused before it starts. */
export type EngineServedRequirements = Readonly<Record<EngineHostCapability, boolean>>;

/**
 * The host refusal table: the stable code for each requirement a deployment does not serve. `maxConcurrentWaits` has
 * no entry: the Temporal host derives its Continue-As-New budget from it and bounds nothing.
 */
export const engineHostRefusalCodes: Readonly<Record<EngineHostCapability, string>> = {
  timers: "host.timers",
  messages: "host.messages",
  effects: "host.effects",
  userTasks: "host.userTasks",
  calls: "host.calls",
};

/**
 * The refusal of a program that can ask its host inside a transaction (`requests`, an execution listener): no deployment
 * serves it, since the Temporal host runs no request loop until PLAN H3, so it is no capability an operator configures.
 */
export const engineRequestLoopCode = "host.requestLoop";

/** The first requirement `served` lacks, as its refusal code; `null` when the deployment can host the program. */
export function engineHostRefusal(requirements: EngineHostRequirements, served: EngineServedRequirements): string | null {
  if (requirements.requests) return engineRequestLoopCode;
  const unserved = (Object.keys(engineHostRefusalCodes) as EngineHostCapability[])
    .find((capability) => requirements[capability] && !served[capability]);
  return unserved === undefined ? null : engineHostRefusalCodes[unserved];
}
