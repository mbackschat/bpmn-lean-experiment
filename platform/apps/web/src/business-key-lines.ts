import type { PublicEntryBusinessKeys } from "@bpmn-lean/platform-contracts";

/**
 * What a list shows of the business keys of an entry: its own process first, then those in between that explain a search's match, then
 * the one that was started. A key of the started one that equals the own is shown once, and what is not known is left out without a remark, for an instance without a key and for one from before there were any.
 * No line says "caller", which would mean the immediate parent.
 */
export function businessKeyLines(keys: PublicEntryBusinessKeys | undefined): readonly string[] {
  const { thisProcess: own, between = [], originalProcess: original } = keys ?? {};
  return [
    ...(own === undefined ? [] : [`This process · ${own.processId} · ${own.businessKey}`]),
    ...between.map(({ processId, businessKey }) => `Process in between · ${processId} · ${businessKey}`),
    ...(original === undefined || original.businessKey === own?.businessKey ? [] : [`Original process · ${original.processId} · ${original.businessKey}`]),
  ];
}
