/** Which instances a called one was reached through. Its identity names its caller, so nothing has to be stored or asked for that. */
import { Buffer } from "node:buffer";

import { instanceText } from "@bpmn-lean/kernel";

/**
 * The instances between `processInstanceId` and `hostingProcessInstanceId`, its caller first and the hosting one last. Empty for the
 * hosting instance itself and for an identity that does not lead to it: whoever starts an instance chooses its identity, which can
 * look like that of a called one.
 */
export function engineCallersWithin(hostingProcessInstanceId: string, processInstanceId: string): readonly string[] {
  return callsWithin(hostingProcessInstanceId, processInstanceId)?.map(({ caller }) => caller) ?? [];
}

/**
 * The Call Activities through which `processInstanceId` was reached, by their identifiers in the files of their authors, the one in the
 * hosting instance first. Empty for the hosting instance itself, `null` for an identity that does not lead to it.
 */
export function engineCallsWithin(hostingProcessInstanceId: string, processInstanceId: string): readonly string[] | null {
  return callsWithin(hostingProcessInstanceId, processInstanceId)?.map(({ call }) => call).toReversed() ?? null;
}

/**
 * The instances through which `processInstanceId` was called if it is a called one, its caller first. Which of them hosts it, the identity
 * does not tell: that is the nearest one that somebody started.
 */
export function engineCallersOf(processInstanceId: string): readonly string[] {
  const callers: string[] = [];
  for (let from = calledFrom(processInstanceId); from !== null; from = calledFrom(from.caller)) callers.push(from.caller);
  return callers;
}

type CalledFrom = Readonly<{ caller: string; call: string }>;

function callsWithin(hostingProcessInstanceId: string, processInstanceId: string): readonly CalledFrom[] | null {
  const calls: CalledFrom[] = [];
  for (let own = processInstanceId; own !== hostingProcessInstanceId;) {
    const from = calledFrom(own);
    if (from === null) return null;
    calls.push(from);
    own = from.caller;
  }
  return calls;
}

/** The caller and its Call in `call:<bytes>:<caller>:<bytes>:<call>:<activation>`. The kernel's own spelling of the parts decides whether it is one. */
function calledFrom(processInstanceId: string): CalledFrom | null {
  const size = /^call:([0-9]+):/u.exec(processInstanceId);
  if (size === null) return null;
  const from = size[0].length;
  const caller = Buffer.from(processInstanceId).subarray(from, from + Number(size[1])).toString();
  const rest = /^:[0-9]+:(.+):([1-9][0-9]*)$/su.exec(processInstanceId.slice(from + caller.length));
  if (rest === null) return null;
  const [, call = "", activation] = rest;
  return instanceText({ caller, call, activation: Number(activation) }) === processInstanceId ? { caller, call } : null;
}
