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
    ...(called === undefined ? [] : [`Matched in called process · ${called.processId} · ${called.businessKey}`]),
  ];
}

/** Why an instance may be missing among those found by a business key. */
export const missingKeyReasons = [
  "Keys from called processes appear after the platform reads their steps.",
  "Instances started before the update have no searchable business key here.",
] as const;

/** What stands beside the field, before anybody searches. */
export const businessKeySearchHelpText = "Enter the full key. Uppercase and lowercase letters matter.";

/** What stands in the place of an empty list, and why a search by a key may miss an instance that is there. */
export function nothingFound({ businessKey, processInstanceId, processId, version, sourceSha256 }: ProcessInstanceSearchRequest): Readonly<{ sentences: readonly string[]; reasons: readonly string[] }> {
  if (businessKey === undefined) {
    return { sentences: ["No process instances match these filters.",
      ...(processId === undefined ? [] : ["An instance that another process called is listed under the process that was started."])], reasons: [] };
  }
  const others = [processInstanceId, processId, version, sourceSha256].some((filter) => filter !== undefined);
  return {
    sentences: [
      `No matches found for this business key${others ? " and the other filters" : ""}.`,
      ...(processId === undefined ? [] : ["Process ID applies to the starting process. Try clearing it."]),
    ],
    reasons: [
      ...missingKeyReasons,
      "A key that ends in “…” in the task list is cut there. Search for the full key.",
    ],
  };
}
