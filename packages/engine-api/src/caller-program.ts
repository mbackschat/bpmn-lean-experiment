/**
 * The program a version registers with whose Calls name processes of other deployments
 * ([deployments](../../../docs/kernel/semantics/POPULATION-SEMANTICS-SPEC.md#deployments)): its own document's, assembled with the
 * newest registered version of each (`programWithCalled`). It is right only for the population as it was read, so it goes with
 * what it was assembled for, which the population compares when the registration's turn comes (`AssembledFor`).
 */
import {
  CallBindingKind, UnboundCause, boundCalls, callAt, openCalls, programWithCalled, type BoundProgram, type KernelJson, type MessageHolder, type OpenCall, type ProcessVersion, type RegisteredProgram,
} from "@bpmn-lean/bpmn-source";
import type { Program } from "@bpmn-lean/kernel";
import type { AssembledFor } from "@bpmn-lean/temporal-host/host";

import type { EngineFailure, JsonValue } from "./common.js";
import type { EngineHost } from "./host.js";

/**
 * The refusal of a document one of whose Calls only another registered deployment's process answers, where the engine binds no
 * such process: a host restriction ([#94](https://github.com/mbackschat/bpmn-lean-experiment/issues/94)), not a missing process.
 */
export const engineCrossDeploymentCallCode = "host.call.crossDeployment";

/** The kernel's refusal of a Call no carried process answers: the one refusal assembly with other deployments can lift. */
export const calledProcessMissingCode = "work.call.calledProcessMissing";

/** The kernel's refusal of a program in which a called process calls the deploying one again. */
const rootProcessCalledCode = "work.call.rootProcess";

/** The keys of the processes that the program of a document names and does not contain, each once. */
export const calledElsewhere = (program: JsonValue): readonly string[] => [...new Set(openCalls(program as KernelJson).map(({ key }) => key))];
/** The keys of the processes that a document's deployment gives a version to, its own first. */
export const declaredProcesses = ({ identity, processes }: Program): readonly string[] =>
  [...new Set([identity.processId, ...processes.map(({ definition }) => definition.key)])];
export const callsOthers = (program: JsonValue): boolean => calledElsewhere(program).length > 0;

/** Why a document has no program with the processes it calls; `ownDefect` where no other deployment can end that. */
export type UnboundCaller = EngineFailure & Readonly<{ ownDefect?: true }>;
export type CallerProgram = Readonly<{ program: JsonValue; assembledFor: AssembledFor }>;

/** The program that `own`, decoded as `decoded`, registers with now, or why one of its Calls is bound to nothing. */
export async function callerProgram(host: EngineHost, own: JsonValue, decoded: Program): Promise<CallerProgram | UnboundCaller> {
  const calls = openCalls(own as KernelJson);
  const fixed = calls.find(({ binding }) => binding !== CallBindingKind.Latest);
  if (fixed !== undefined) return { ...fixedBinding(decoded.identity.processId, fixed), ownDefect: true };
  const ownKeys = declaredProcesses(decoded);
  const calledKeys = calledElsewhere(own);
  const { ordinals, newest } = await host.population.newestVersions([...new Set([...ownKeys, ...calledKeys])]);
  const newestOf = (key: string) => newest.find(([held]) => held === key);
  const versions = ownKeys.map((key) => [key, (newestOf(key)?.[1] ?? 0) + 1] as const);
  const found = calledKeys.map(newestOf).filter((each) => each !== undefined);
  const registered = await Promise.all([...new Set(found.map(([, , deploymentId]) => deploymentId))].map(async (deploymentId): Promise<RegisteredProgram | null> => {
    const [deployment, given] = await Promise.all([host.population.registered(deploymentId), host.population.registeredVersions(deploymentId)]);
    return deployment === null || given === null ? null : { deploymentId, versions: given, program: deployment.program as KernelJson };
  }));
  // An older version that is still there would be taken silently in place of the newest one.
  const lost = found.find(([, , deploymentId]) => !registered.some((each) => each?.deploymentId === deploymentId));
  if (lost !== undefined) {
    return { code: engineCrossDeploymentCallCode,
      evidence: `The engine no longer has \`${lost[0]}\` version ${String(lost[1])}. Deploy \`${lost[0]}\` again, then \`${decoded.identity.processId}\`.` };
  }
  const assembledFor = { deploymentId: ordinals + 1, versions, called: found.map(([key, , deploymentId]) => [key, deploymentId] as const) };
  const bound = programWithCalled(own as KernelJson, assembledFor, registered.filter((each) => each !== null));
  return "program" in bound ? { program: bound.program as JsonValue, assembledFor } : unboundCall(decoded.identity.processId, bound);
}

type Unbound = Extract<BoundProgram, { readonly unbound: UnboundCause }>;

/** The refusal of a Call that names no newest version: only the document can end it, whatever is deployed. */
function fixedBinding(caller: string, { key, binding }: OpenCall): EngineFailure {
  return { code: engineCrossDeploymentCallCode, evidence: binding === CallBindingKind.Deployment
    ? `\`${caller}\` calls \`${key}\` in its own deployment, but the file does not contain it. Put both into one file, or set the binding to \`latest\`.`
    : `\`${caller}\` calls a fixed version of \`${key}\`. The engine can only call the newest one of another file. Set the binding to \`latest\`.` };
}

function unboundCall(caller: string, bound: Unbound): EngineFailure {
  const failure = (evidence: string): EngineFailure => ({ code: engineCrossDeploymentCallCode, evidence });
  if (bound.unbound === UnboundCause.Message) return failure(messageClash(caller, bound));
  const called = `\`${bound.call.key}\``;
  const found = bound.found === null ? called : `${called} version ${String(bound.found.version)}`;
  switch (bound.unbound) {
    case UnboundCause.Missing:
      return { code: calledProcessMissingCode, evidence: `\`${caller}\` calls the process ${called}, which is not deployed. Deploy ${called} first, then \`${caller}\` again.` };
    case UnboundCause.Binding:
      return fixedBinding(caller, bound.call);
    case UnboundCause.Namespace: {
      const which = bound.found === null ? "" : ` (version ${String(bound.found.version)})`;
      return failure(`The newest process ${called}${which} is in ${namespaceWords(bound.found?.namespace ?? null)}; ` +
        `\`${caller}\` calls the one in ${namespaceWords(bound.call.namespace)}. Give one of them another key.`);
    }
    case UnboundCause.Options:
      return failure(`${found} was deployed with other profile options than \`${caller}\` has now. Deploy ${called} again with the profile of \`${caller}\`, then \`${caller}\`.`);
  }
}

const namespaceWords = (namespace: string | null): string => namespace === null ? "no namespace" : `the namespace ${namespace}`;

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

/** A Call of a registered version, or of a process it carries, that reaches a process of another deployment. */
export type EngineBoundCall = Readonly<{ caller: EngineProcessVersion; element: string; called: EngineProcessVersion }>;

/** Which versions of other deployments' processes a registered program calls (`boundCalls`). `deployedAs` tells the identity behind a deployment's number. */
export async function engineBoundCalls(
  registered: RegisteredProgram, deployedAs: (deploymentId: number) => Promise<EngineProcessVersion["deployedAs"]>,
): Promise<readonly EngineBoundCall[]> {
  const calls = boundCalls(registered);
  const deployments = [...new Set(calls.flatMap(({ caller, called }) => [caller.deploymentId, called.deploymentId]))];
  const identities = new Map(await Promise.all(deployments.map(async (deploymentId) => [deploymentId, await deployedAs(deploymentId)] as const)));
  const told = ({ key, version, deploymentId }: ProcessVersion): EngineProcessVersion => ({ key, version, deployedAs: identities.get(deploymentId) ?? null });
  return calls.map(({ caller, element, called }) => ({ caller: told(caller), element, called: told(called) }));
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
  const copies = new Map(calls.map(({ called }) => [called.deploymentId, called]));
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
function messageClash(caller: string, { messageId, held, met }: Extract<Unbound, { readonly unbound: UnboundCause.Message }>): string {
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
