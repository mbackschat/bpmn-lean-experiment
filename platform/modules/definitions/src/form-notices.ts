import { engineTextMaximumBytes, textFieldRoom, utf8ByteLength } from "@bpmn-lean/platform-contracts";
import type { HumanTaskCatalogV1 } from "@bpmn-lean/platform-contracts";

import type { DefinitionDiagnostic, DefinitionNotice } from "./contracts.js";

/**
 * The text fields whose own maximum no text can reach, because the engine stores less in one value. That is no reason to
 * refuse the file: such forms exist, every shorter text completes, and the form itself says how much fits.
 */
export function formNotices(catalog: HumanTaskCatalogV1 | null): readonly DefinitionNotice[] {
  return (catalog?.tasks ?? []).flatMap(({ elementId, form }) => form.fields
    .filter((field) => field.kind === "text" && field.maxLength > engineTextMaximumBytes)
    .map(({ key }) => ({ code: "platform.formTextLimited", element: elementId, detail: key })));
}

/**
 * The first part of a form that nobody could ever use, because the engine stores less than it demands: a text field by its
 * minimum, or an action by the value it submits. A choice's options cannot, since the catalog holds them to 256 bytes.
 */
export function formRefusal(catalog: HumanTaskCatalogV1 | null): DefinitionDiagnostic | null {
  const refusal = (element: string, evidence: string): DefinitionDiagnostic => ({ code: "unsupportedHumanTaskCatalog", element, evidence });
  for (const { elementId, form } of catalog?.tasks ?? []) {
    for (const field of form.fields) {
      if (field.kind !== "text" || field.minLength <= engineTextMaximumBytes) continue;
      return refusal(elementId, `The form field "${field.key}" asks for at least ${field.minLength} characters, and the engine stores at most ${engineTextMaximumBytes} bytes in one text, so nobody could ever fill it. Set its minLength to ${engineTextMaximumBytes} or less.`);
    }
    for (const { id, resolutionValue } of form.actions) {
      if (textFieldRoom(resolutionValue) >= 0) continue;
      return refusal(elementId, `The action "${id}" submits a resolutionValue of ${utf8ByteLength(resolutionValue)} bytes, and the engine stores at most ${engineTextMaximumBytes} in one text, so nobody could ever choose it. Shorten its resolutionValue.`);
    }
  }
  return null;
}
