/**
 * The program a version registers with whose Calls name processes of other deployments
 * ([deployments](../../../docs/kernel/semantics/POPULATION-SEMANTICS-SPEC.md#deployments)): its own document's, assembled with the
 * newest registered version of each (`programWithCalled`). It is right only for the population as it was read, so it goes with
 * what it was assembled for, which the population compares when the registration's turn comes (`AssembledFor`).
 */
import { UnboundCause, openCalls, programWithCalled, type BoundProgram, type KernelJson, type MessageHolder, type RegisteredProgram } from "@bpmn-lean/bpmn-source";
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

/** Whether the program of a document names a process that it does not contain. */
export const callsOthers = (program: JsonValue): boolean => openCalls(program as KernelJson).length > 0;

type CallerProgram = Readonly<{ program: JsonValue; assembledFor: AssembledFor }>;

/** The program that `own`, decoded as `decoded`, registers with now, or why one of its Calls is bound to nothing. */
export async function callerProgram(host: EngineHost, own: JsonValue, decoded: Program): Promise<CallerProgram | EngineFailure> {
  const calls = openCalls(own as KernelJson);
  const ownKeys = [...new Set([decoded.identity.processId, ...decoded.processes.map(({ definition }) => definition.key)])];
  const calledKeys = [...new Set(calls.map(({ key }) => key))];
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

function unboundCall(caller: string, bound: Unbound): EngineFailure {
  const failure = (evidence: string): EngineFailure => ({ code: engineCrossDeploymentCallCode, evidence });
  if (bound.unbound === UnboundCause.Message) return failure(messageClash(caller, bound));
  const called = `\`${bound.call.key}\``;
  const found = bound.found === null ? called : `${called} version ${String(bound.found.version)}`;
  switch (bound.unbound) {
    case UnboundCause.Missing:
      return { code: calledProcessMissingCode, evidence: `\`${caller}\` calls the process ${called}, which is not deployed. Deploy ${called} first, then \`${caller}\` again.` };
    case UnboundCause.Binding:
      return failure(`The Call ${bound.call.element} of \`${caller}\` has the binding ${bound.call.binding}. The engine calls only the newest version of a process of another file. Set the binding to latest.`);
    case UnboundCause.Namespace:
      return failure(`The newest process ${found} is in another namespace than \`${caller}\` names. Give one of the two processes another key.`);
    case UnboundCause.Options:
      return failure(`${found} was deployed with other profile options than \`${caller}\` has now. Deploy ${called} again with the profile of \`${caller}\`, then \`${caller}\`.`);
  }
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
