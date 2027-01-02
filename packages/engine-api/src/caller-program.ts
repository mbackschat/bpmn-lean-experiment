/**
 * The program a version registers with whose Calls name processes of other deployments
 * ([deployments](../../../docs/kernel/semantics/POPULATION-SEMANTICS-SPEC.md#deployments)): its own document's, assembled with the
 * newest registered version of each (`programWithCalled`). It is right only for the population as it was read, so it goes with
 * what it was assembled for, which the population compares when the registration's turn comes (`AssembledFor`).
 */
import {
  CallBindingKind, UnboundCause, boundCalls, callAt, carriedId, openCalls, programWithCalled, type KernelJson, type MessageHolder, type OpenCall, type ProcessVersion, type RegisteredProgram, type UnboundCall,
} from "@bpmn-lean/bpmn-source";
import { elementEnvelope, elementHeader, nameWithinBound, publishedNameCharacters, publishedNames, publishedReferences, type Program } from "@bpmn-lean/kernel";
import { CapacityBound, canonicalBytes, capacityCode, chainCapacity, populationCapacity, type AssembledFor } from "@bpmn-lean/temporal-host/host";

import type { EngineFailure, JsonValue } from "./common.js";
import type { EngineHost } from "./host.js";

/**
 * Why a Call is not bound to the newest process of another file although there is one, or was one: what the engine cannot carry into
 * one program, and not a missing process ([#94](https://github.com/mbackschat/bpmn-lean-experiment/issues/94)).
 */
export const EngineCallRefusalCode = {
  Binding: "host.call.binding",
  Options: "host.call.options",
  Namespace: "host.call.namespace",
  MessageId: "host.call.messageId",
  DeploymentLost: "host.call.deploymentLost",
} as const;

export type EngineCallRefusalCode = typeof EngineCallRefusalCode[keyof typeof EngineCallRefusalCode];

/** The kernel's refusal of a Call no carried process answers: the one refusal assembly with other deployments can lift. */
export const calledProcessMissingCode = "work.call.calledProcessMissing";

/** The kernel's refusal of a program in which a called process calls the deploying one again. */
const rootProcessCalledCode = "work.call.rootProcess";

/** The kernel's refusal of a Business Rule Task in a copy, whose decision tables stay with the deployment it came from. */
const ruleOfCopyCode = "work.rule.acrossDeployments";

/** The keys of the processes that the program of a document names and does not contain, each once. */
export const calledElsewhere = (program: JsonValue): readonly string[] => [...new Set(openCalls(program as KernelJson).map(({ key }) => key))];
/** The keys of the processes that a document's deployment gives a version to, its own first. */
export const declaredProcesses = ({ identity, processes }: Program): readonly string[] =>
  [...new Set([identity.processId, ...processes.map(({ definition }) => definition.key)])];
export const callsOthers = (program: JsonValue): boolean => calledElsewhere(program).length > 0;

/** Why a Call is bound to nothing. Only a newer version of one of the processes `curedBy` can end that, and none can where there are none. */
export type EngineUnboundCall = EngineFailure & Readonly<{ curedBy: readonly string[] }>;

/** Why a document has no program with the processes it calls, told once for each of them. */
export type UnboundCaller = Readonly<{ unbound: readonly [EngineUnboundCall, ...EngineUnboundCall[]] }>;
export type CallerProgram = Readonly<{ program: JsonValue; assembledFor: AssembledFor }>;

/**
 * The program that `own`, decoded as `decoded`, registers with now, or why Calls are bound to nothing. `follows` is the deployment that
 * holds the newest version of its process at the same moment, `null` without any.
 */
export async function callerProgram(host: EngineHost, own: JsonValue, decoded: Program): Promise<(CallerProgram | UnboundCaller) & Readonly<{ follows: number | null }>> {
  const ownKeys = declaredProcesses(decoded);
  const calledKeys = calledElsewhere(own);
  const { ordinals, newest } = await host.population.newestVersions([...new Set([...ownKeys, ...calledKeys])]);
  const newestOf = (key: string) => newest.find(([held]) => held === key);
  const follows = newestOf(decoded.identity.processId)?.[2] ?? null;
  const versions = ownKeys.map((key) => [key, (newestOf(key)?.[1] ?? 0) + 1] as const);
  const found = calledKeys.map(newestOf).filter((each) => each !== undefined);
  const registered = await Promise.all([...new Set(found.map(([, , deploymentId]) => deploymentId))].map(async (deploymentId): Promise<RegisteredProgram | null> => {
    const [deployment, given] = await Promise.all([host.population.registered(deploymentId), host.population.registeredVersions(deploymentId)]);
    return deployment === null || given === null ? null : { deploymentId, versions: given, program: deployment.program as KernelJson };
  }));
  const lost = found.filter(([, , deploymentId]) => !registered.some((each) => each?.deploymentId === deploymentId));
  const assembledFor = { deploymentId: ordinals + 1, versions, called: found.map(([key, , deploymentId]) => [key, deploymentId] as const) };
  const bound = programWithCalled(own as KernelJson, assembledFor, registered.filter((each) => each !== null), lost.map(([key]) => key));
  if ("program" in bound) return { program: bound.program as JsonValue, assembledFor, follows };
  const [first, ...rest] = bound.unbound;
  const told = (unbound: UnboundCall): EngineUnboundCall => ({ ...unboundCall(decoded.identity.processId, unbound, newestOf(unbound.call.key)?.[1]), curedBy: curedBy(unbound) });
  return { unbound: [told(first), ...rest.map(told)], follows };
}

/** The processes of which a newer version can bind the Call. */
function curedBy(unbound: UnboundCall): readonly string[] {
  if (unbound.cause === UnboundCause.Binding) return [];
  if (unbound.cause !== UnboundCause.Message) return [unbound.call.key];
  return [...new Set([unbound.held, unbound.met].flatMap(({ process, through }) => [...process === null ? [] : [process.key], ...through]))];
}

/** The refusal of a Call that names no newest version: only the document can end it, whatever is deployed. */
function fixedBinding(caller: string, { key, binding }: OpenCall): EngineFailure {
  return { code: EngineCallRefusalCode.Binding, evidence: binding === CallBindingKind.Deployment
    ? `\`${caller}\` calls \`${key}\` in its own deployment, but the file does not contain it. Put both into one file, or set the binding to \`latest\`.`
    : `\`${caller}\` calls a fixed version of \`${key}\`. The engine can only call the newest one of another file. Set the binding to \`latest\`.` };
}

function unboundCall(caller: string, bound: UnboundCall, newest: number | undefined): EngineFailure {
  if (bound.cause === UnboundCause.Message) return { code: EngineCallRefusalCode.MessageId, evidence: messageClash(caller, bound) };
  const called = `\`${bound.call.key}\``;
  const found = bound.found === null ? called : `${called} version ${String(bound.found.version)}`;
  switch (bound.cause) {
    case UnboundCause.Missing:
      return { code: calledProcessMissingCode, evidence: `\`${caller}\` calls the process ${called}, which is not deployed. Deploy ${called} first, then \`${caller}\` again.` };
    case UnboundCause.Lost:
      return { code: EngineCallRefusalCode.DeploymentLost, evidence: `The engine no longer has ${called} version ${String(newest)}. Deploy ${called} again, then \`${caller}\`.` };
    case UnboundCause.Binding:
      return fixedBinding(caller, bound.call);
    case UnboundCause.Namespace: {
      const which = bound.found === null ? "" : ` (version ${String(bound.found.version)})`;
      const namespace = bound.found?.namespace ?? null;
      const byPrefix = namespace === null ? "" : `add \`xmlns:called="${namespace}"\` to the \`definitions\` of the file and write \`calledElement="called:${bound.call.key}"\`, or `;
      return { code: EngineCallRefusalCode.Namespace, evidence: `The newest process ${called}${which} is in ${namespaceWords(namespace)}; ` +
        `\`${caller}\` calls the one in ${namespaceWords(bound.call.namespace)}. To call this one, ${byPrefix}give both files the same \`targetNamespace\` and deploy ${called} first.` };
    }
    case UnboundCause.Options:
      return { code: EngineCallRefusalCode.Options, evidence: `${found} was deployed with other profile options than \`${caller}\` has now. Deploy ${called} again with the profile of \`${caller}\`, then \`${caller}\`.` };
  }
}

const namespaceWords = (namespace: string | null): string => namespace === null ? "no namespace" : `the namespace ${namespace}`;

/** What to do about the refusal `code` of the element `id` of `own` that concerns what a Call passes or begins, or `null`. */
export function callRemedy(own: JsonValue, code: string, id: string | null): string | null {
  const call = id === null ? null : callAt(own as KernelJson, id);
  const called = call === null ? "the called process" : `\`${call.key}\``;
  switch (code) {
    case "work.call.propagateAll":
      return `\`variables="all"\` is not supported; name each variable that ${called} needs or returns, as in ` +
        `\`<camunda:in source="orderId" target="orderId"/>\`, and with \`<camunda:out .../>\` for the way back`;
    case "work.call.calledWithoutNoneStart":
      return `${called} has no Start Event without a trigger, and a Call begins there; add one to ${called} beside the others, ` +
        `deploy ${called} if it has a file of its own, then deploy this file again`;
    case "expression.juel.engineContext":
      return "`execution`, `task`, `externalTask` and `authenticatedUserId` are objects of CIB Seven that this engine does not have; use a variable that holds the value" +
        (call === null ? "" : ". To pass a business key, start the instance with the key in a variable too, such as `orderId`, and write `<camunda:in businessKey=\"${orderId}\"/>`");
    default:
      return null;
  }
}

/**
 * Why admission finds no process for the Call `element` of a document that declares a process of the called key itself: the Call names
 * an older version of it. `null` for any other Call.
 */
export function olderOwnVersion(own: JsonValue, decoded: Program, element: string): string | null {
  const call = callAt(own as KernelJson, element);
  if (call === null || call.fixed === null || !declaredProcesses(decoded).includes(call.key) || openCalls(own as KernelJson).some((open) => open.element === element)) return null;
  const [caller, called] = [`\`${decoded.identity.processId}\``, `\`${call.key}\``];
  const names = call.binding === CallBindingKind.VersionTag ? `calls ${called} with the tag \`${call.fixed}\`` : `calls version ${call.fixed} of ${called}`;
  return `${caller} ${names}, and its own file contains a newer ${called}. An older version is not available to a caller that carries a newer one. ` +
    "Set the binding to `latest` to call the one in the file.";
}

/** A process of the engine by its key and the engine's own number, with the identity that the deployment declaring it was registered under. */
export type EngineProcessVersion = Readonly<{
  key: string;
  version: number;
  /** `null` where the engine cannot tell it: the deployment's Workflow is lost, or its label names no version. */
  deployedAs: Readonly<{ definitionKey: string; version: number; sha256: string }> | null;
}>;

/** A Call of a registered version, or of a process it carries. `within` marks one that stays within one deployment (`BoundCall`). */
export type EngineBoundCall = Readonly<{ caller: EngineProcessVersion; element: string; called: EngineProcessVersion; within: boolean }>;

/** Which versions a registered program calls (`boundCalls`). `deployedAs` tells the identity behind a deployment's number. */
export async function engineBoundCalls(
  registered: RegisteredProgram, deployedAs: (deploymentId: number) => Promise<EngineProcessVersion["deployedAs"]>,
): Promise<readonly EngineBoundCall[]> {
  const calls = boundCalls(registered);
  const deployments = [...new Set(calls.flatMap(({ caller, called }) => [caller.deploymentId, called.deploymentId]))];
  const identities = new Map(await Promise.all(deployments.map(async (deploymentId) => [deploymentId, await deployedAs(deploymentId)] as const)));
  const told = ({ key, version, deploymentId }: ProcessVersion): EngineProcessVersion => ({ key, version, deployedAs: identities.get(deploymentId) ?? null });
  return calls.map(({ caller, element, called, within }) => ({ caller: told(caller), element, called: told(called), within }));
}

/** The longest identifier an element of a process may have that another file calls, whatever number its deployment takes: its copy's ends in that number. */
const calledIdentifierLength = chainCapacity.elementIdentifierBytes - carriedId("", populationCapacity.deployments).length;

/**
 * The refusal of a program one of whose identifiers no population takes (`PopulationPort.publishedWithinBound`), with the process it
 * stands in. An identifier is ASCII, so its bytes are its characters.
 */
export function identifierRefusal({ deploymentId, versions, program }: RegisteredProgram, decoded: Program): EngineFailure | null {
  const { elements, flows } = decoded;
  const code = capacityCode(CapacityBound.ElementIdentifier);
  const long = [
    ...elements.flatMap((element) => [elementHeader(element).id, ...(elementEnvelope(element)?.boundaries ?? []).map(({ id }) => id)]), ...flows.map(({ id }) => id),
    ...publishedReferences(decoded),
  ].find((id) => id.length > chainCapacity.elementIdentifierBytes);
  if (long === undefined) {
    const name = publishedNames(decoded).find((text) => !nameWithinBound(text));
    return name === undefined ? null : { code, evidence: `The name ${name} of a Message or Signal has ${String([...name].length)} characters. The engine takes at most ${String(publishedNameCharacters)}.` };
  }
  const root = (program as { readonly identity: { readonly processId: string } }).identity.processId;
  const [, author, from] = /^(.*)@(\d+)$/u.exec(long) ?? [];
  const process = author === undefined ? undefined : boundCalls({ deploymentId, versions, program }).find(({ called, within }) => !within && called.deploymentId === Number(from))?.called;
  return { code, evidence: author === undefined || process === undefined
    ? `The identifier ${long} has ${String(long.length)} characters. The engine takes at most ${String(chainCapacity.elementIdentifierBytes)}.`
    : `The identifier ${author} in the file of \`${process.key}\` version ${String(process.version)} has ${String(author.length)} characters. In a file that others call it can have at most ` +
      `${String(calledIdentifierLength)}. Shorten it, deploy \`${process.key}\` again, then \`${root}\`.` };
}

/** A size in words, in whole KiB and never less than it is. */
export const kibibytes = (bytes: number): string => String(Math.ceil(bytes / 1_024));

/**
 * What the caller and each process it calls add to a program that is too large, since the author of the caller need not know how large
 * the others are. The parts of a copy are known by the identifiers they carry (`carriedId`); all else is the caller's own.
 */
export function sharesOf(registered: RegisteredProgram): string {
  const program = registered.program as unknown as { readonly identity: { readonly processId: string }; readonly elements: readonly JsonValue[]; readonly flows: readonly JsonValue[] };
  const root = program.identity.processId;
  const copied = new Map<number, number>();
  for (const part of [...program.elements, ...program.flows]) {
    const [, from] = /@(\d+)$/u.exec(identifierOf(part)) ?? [];
    if (from !== undefined) copied.set(Number(from), (copied.get(Number(from)) ?? 0) + canonicalBytes(part));
  }
  const whole = canonicalBytes(registered.program as JsonValue);
  const own = whole - [...copied.values()].reduce((sum, bytes) => sum + bytes, 0);
  const told = new Set<number>();
  const shares = boundCalls(registered).flatMap(({ caller, called, within }) => {
    if (within || told.has(called.deploymentId)) return [];
    told.add(called.deploymentId);
    const through = caller.deploymentId === registered.deploymentId ? "" : ` (called by \`${caller.key}\`)`;
    return [` \`${called.key}\` version ${String(called.version)}${through}: ${kibibytes(copied.get(called.deploymentId) ?? 0)} KiB.`];
  });
  return `\`${root}\` and the processes it calls need ${kibibytes(whole)} KiB; the engine takes ${kibibytes(chainCapacity.programBytes)} KiB. ` +
    `\`${root}\`: ${kibibytes(own)} KiB.${shares.join("")} Split a process, or call fewer.`;
}

/** The identifier of a flow, or of an element, which its kind stands around. */
function identifierOf(part: JsonValue): string {
  const [first] = Object.values(part as Readonly<Record<string, string | { readonly header: { readonly id: string } }>>);
  return typeof first === "string" ? (part as { readonly id: string }).id : first!.header.id;
}

/**
 * What admission says of an assembled program in the names of its authors: a refusal inside a copy names the process and version it is a
 * copy of, where the kernel names the element by the program's own identifier (`carriedId`), and a called process that calls the
 * deploying one again is told by the way that leads to it.
 */
export function toldOfCopies<Told extends Readonly<{ code: string; element: string | null; evidence: string }>>(
  { deploymentId, versions, program }: RegisteredProgram, diagnostics: readonly [Told, ...Told[]],
): readonly [Told, ...Told[]] {
  const calls = boundCalls({ deploymentId, versions, program });
  const root = (program as { readonly identity: { readonly processId: string } }).identity.processId;
  const names = ({ key, version }: ProcessVersion): string => `\`${key}\` version ${String(version)}`;
  const copies = new Map(calls.filter(({ within }) => !within).map(({ called }) => [called.deploymentId, called]));
  const wayTo = ({ key, deploymentId: to }: ProcessVersion): readonly ProcessVersion[] => {
    const by = calls.find(({ called }) => called.key === key && called.deploymentId === to)?.caller;
    const self = calls.find(({ called }) => called.key === key && called.deploymentId === to)?.called;
    return self === undefined ? [] : [...by === undefined || by.deploymentId === deploymentId ? [] : wayTo(by), self];
  };
  const told = (diagnostic: Told): Told => {
    const [, author, from] = /^(.*)@(\d+)$/u.exec(diagnostic.element ?? "") ?? [];
    const process = from === undefined ? undefined : copies.get(Number(from));
    if (author === undefined || process === undefined) return diagnostic;
    if (diagnostic.code === rootProcessCalledCode) {
      const way = wayTo(process).map(names).reduce((path, next) => `${path}, which calls ${next}`);
      return { ...diagnostic, element: null, evidence: `\`${root}\` calls ${way}, and \`${process.key}\` calls \`${root}\`. ` +
        `The engine cannot run a process that is called again by a process it calls, also when an older version of \`${root}\` is meant. Remove one of the calls.` };
    }
    if (diagnostic.code === ruleOfCopyCode) {
      const way = wayTo(process);
      const together = new Intl.ListFormat("en").format([root, ...way.map(({ key }) => key)].map((key) => `\`${key}\``));
      return { ...diagnostic, element: null, evidence: `\`${root}\` calls ${way.map(names).reduce((path, next) => `${path}, which calls ${next}`)}. ` +
        `The Business Rule Task ${author} in the file of \`${process.key}\` needs a decision table, and the engine cannot use one that was deployed with another file than \`${root}\`. ` +
        `Put ${together} into one BPMN file and deploy it with the DMN files.` };
    }
    const evidence = [...copies].reduce((text, [id, copy]) => text.replaceAll(`@${String(id)}`, ` of ${names(copy)}`), diagnostic.evidence);
    return { ...diagnostic, element: null, evidence: `In ${names(process)}, which \`${root}\` calls, element ${author}: ${evidence}` };
  };
  const [first, ...rest] = diagnostics;
  return [told(first), ...rest.map(told)];
}

/**
 * Both Messages of one id, each with the process that waits for it, and what to do. Two versions of one process mean that a Message
 * was renamed and that a process deployed in between still has the older version: no file is wrong then, and deploying the ones in
 * between again brings the newer version. Anything else needs an id of its own in one file.
 */
function messageClash(caller: string, { messageId, held, met }: Extract<UnboundCall, { readonly cause: UnboundCause.Message }>): string {
  const told = ({ name, process }: MessageHolder): string => `${name === null ? "one" : `"${name}"`} in ${
    process === null ? `\`${caller}\`` : `\`${process.key}\` version ${String(process.version)}`}`;
  const namespaces = held.name !== null && held.name === met.name ? ", which are in different namespaces" : "";
  const clash = `\`${caller}\` and the processes it calls use the id ${messageId} for two different Messages: ${told(held)} and ${told(met)}${namespaces}.`;
  const deployedAgain = (keys: readonly string[]): string => keys.map((key) => `\`${key}\` again, then `).join("");
  if (held.process === null || met.process === null) return `${clash} Give the Message in \`${caller}\` an id of its own.`;
  if (held.process.key === met.process.key) {
    const [older] = held.process.deploymentId < met.process.deploymentId ? [held] : [met];
    return `${clash} \`${older.through[0]!}\` still has the older version. Deploy ${deployedAgain(older.through)}\`${caller}\`.`;
  }
  return `${clash} Give the Message in \`${met.process.key}\` an id of its own. Deploy \`${met.process.key}\`, then ${deployedAgain(met.through)}\`${caller}\`.`;
}
