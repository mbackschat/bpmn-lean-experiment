/** Which instances a called one was reached through. Its identity names its caller, so nothing has to be stored or asked for that. */
import { Buffer } from "node:buffer";

import { instanceText } from "@bpmn-lean/kernel";

/**
 * The instances between `processInstanceId` and `hostingProcessInstanceId`, its caller first and the hosting one last. Empty for the
 * hosting instance itself and for an identity that does not lead to it: whoever starts an instance chooses its identity, which can
 * look like that of a called one.
 */
export function engineCallersWithin(hostingProcessInstanceId: string, processInstanceId: string): readonly string[] {
  const callers: string[] = [];
  for (let own = processInstanceId; own !== hostingProcessInstanceId;) {
    const caller = callerOf(own);
    if (caller === null) return [];
    callers.push(caller);
    own = caller;
  }
  return callers;
}

/** The caller in `call:<bytes>:<caller>:<bytes>:<call>:<activation>`. The kernel's own spelling of the parts decides whether it is one. */
function callerOf(processInstanceId: string): string | null {
  const size = /^call:([0-9]+):/u.exec(processInstanceId);
  if (size === null) return null;
  const from = size[0].length;
  const caller = Buffer.from(processInstanceId).subarray(from, from + Number(size[1])).toString();
  const rest = /^:[0-9]+:(.+):([1-9][0-9]*)$/su.exec(processInstanceId.slice(from + caller.length));
  if (rest === null) return null;
  const [, call = "", activation] = rest;
  return instanceText({ caller, call, activation: Number(activation) }) === processInstanceId ? caller : null;
}
