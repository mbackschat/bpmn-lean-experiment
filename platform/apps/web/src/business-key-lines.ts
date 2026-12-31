import type { PublicWorkTask } from "@bpmn-lean/platform-contracts";

/**
 * What a list of tasks shows of the business keys: the task's own process first, then the one that was started. An equal key is
 * shown once, and what is not known is left out without a remark, for an instance without a key and for one from before there were any.
 * No line says "caller", which would mean the immediate parent.
 */
export function businessKeyLines(keys: PublicWorkTask["businessKeys"]): readonly string[] {
  const { thisProcess: own, originalProcess: original } = keys ?? {};
  return [
    ...(own === undefined ? [] : [`This process · ${own.processId} · ${own.businessKey}`]),
    ...(original === undefined || original.businessKey === own?.businessKey ? [] : [`Original process · ${original.processId} · ${original.businessKey}`]),
  ];
}
