import { engineTextMaximumBytes } from "@bpmn-lean/platform-contracts";
import type { HumanTaskCatalogV1 } from "@bpmn-lean/platform-contracts";

import type { DefinitionNotice } from "./contracts.js";

/**
 * The text fields whose own maximum no text can reach, because the engine stores less in one value. That is no reason to
 * refuse the file: such forms exist, every shorter text completes, and the form itself says how much fits.
 */
export function formNotices(catalog: HumanTaskCatalogV1 | null): readonly DefinitionNotice[] {
  return (catalog?.tasks ?? []).flatMap(({ elementId, form }) => form.fields
    .filter((field) => field.kind === "text" && field.maxLength > engineTextMaximumBytes)
    .map(({ key }) => ({ code: "platform.formTextLimited", element: elementId, detail: key })));
}
