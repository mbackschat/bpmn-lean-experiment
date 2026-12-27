import assert from "node:assert/strict";

import type { StructuredWorkCompletionBinding, WorkCompletionBinding } from "@bpmn-lean/platform-work";

import { completionBinding, publication } from "./work-repository-contract.ts";

/**
 * Every key of the stored values, in the order the reader demands. UTF-16 code units put the rocket before U+FFFD, and the
 * collation of a language puts "é" and "a" before "Z", so either order would leave the action unreadable.
 */
const keys = ["\u0000\"\\", "Z", "a", "resolution", "é", "\uFFFD", "🚀"];

/** A structured completion as the upgrade leaves it. Its values hold NUL and text that looks like the binding's own members. */
export function upgradedStructuredBinding(actionId: string): StructuredWorkCompletionBinding {
  const { actorId, task, claimGeneration } = completionBinding(actionId);
  const { processId, version, source, semanticProfile } = publication.instance.definition;
  return {
    actionId, actorId, task, claimGeneration,
    structuredCompletion: {
      catalogIdentity: { processId, version, sourceSha256: source.sha256, semanticProfile },
      resolutionActionId: "approve",
      submittedKeys: keys,
      submittedValues: keys.map((key) => ({
        key,
        value: { kind: "string", value: `\u0000,"submittedKeys":[],"submittedValues":[{"key":"other","value":\\` },
      })),
    },
  };
}

/** The stored text of `binding` as releases wrote it that did not keep the names of the submitted fields. */
export function textBeforeFieldNames(binding: WorkCompletionBinding): string {
  if (!("structuredCompletion" in binding)) assert.fail("only a structured completion was stored in another form");
  const { submittedKeys: _submittedKeys, ...structuredCompletion } = binding.structuredCompletion;
  return JSON.stringify({ ...binding, structuredCompletion });
}
