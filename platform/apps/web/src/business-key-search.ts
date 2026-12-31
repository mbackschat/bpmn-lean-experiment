import type { ListedInstanceBusinessKeys, ProcessInstanceSearchRequest } from "@bpmn-lean/platform-contracts";

/**
 * The key to search by, `undefined` without one. It loses the spaces around it as in the start form, because one that came along with
 * a copied text would find nothing.
 */
export function typedBusinessKey(typed: string): string | undefined {
  const businessKey = typed.trim();
  if (businessKey === "" && typed !== "") throw new TypeError("The business key has only spaces. Leave the field empty to search without one.");
  return businessKey === "" ? undefined : businessKey;
}

/** What the list shows of an instance's keys. The one of a called process says why a search by it found this instance. */
export function listedBusinessKeyLines(keys: ListedInstanceBusinessKeys | undefined): readonly string[] {
  const { businessKey, called } = keys ?? {};
  return [
    ...(businessKey === undefined ? [] : [`Business key · ${businessKey}`]),
    ...(called === undefined ? [] : [`Called process · ${called.processId} · ${called.businessKey}`]),
  ];
}

/** What stands in the place of an empty list. A search by a key cannot find an instance that is there but was started without one being kept. */
export function nothingFoundText({ businessKey, processInstanceId, processId, version, sourceSha256 }: ProcessInstanceSearchRequest): string {
  if (businessKey === undefined) return "No process instances match these filters.";
  const others = [processInstanceId, processId, version, sourceSha256].some((filter) => filter !== undefined);
  return `No process instance has exactly this business key${others ? " and matches the other filters" : ""}. Capital and small letters count. Process instances started before the update have no business key here. That of a called process is found once the platform has read the steps of its instance.`;
}
