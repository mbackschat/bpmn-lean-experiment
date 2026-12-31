import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import { definitionCalledOvertakenCode } from "@bpmn-lean/platform-engine-gateway";

import {
  DefinitionArtifactIntegrityError, DefinitionCallsUnfitError, DefinitionRegistrationNotTakenError, DefinitionRegistrationUndecidedError, PendingVersionUnreadableError,
} from "./contracts.js";
import type { DefinitionReference, DefinitionVersionPendingError, PendingDefinitionReference } from "./contracts.js";

/** What the sender of a version is told that is stored and has no answer of the engine's yet: what holds it up, and what ends that. */
export function pendingVersionWords({ definition, cause }: DefinitionVersionPendingError): string {
  const saved = `Version ${String(definition.version)} of \`${definition.processId}\` is saved.`;
  const again = "It is tried again by itself; do not send the file again.";
  const which = heldVersion(definition, cause);
  if (cause instanceof DefinitionCallsUnfitError) {
    const { unfit } = cause;
    if (unfit.kind === "refused") {
      return `${saved} The engine cannot take it with the processes it calls. ${unfit.evidence} Version ${String(definition.version)} need not be sent again: the platform asks for it by itself.`;
    }
    const version = unfit.by.version === null ? "a version" : `version ${String(unfit.by.version)}`;
    const file = unfit.by.processId === unfit.called ? "" : `, in the file of \`${unfit.by.processId}\``;
    return `${saved} It calls the process \`${unfit.called}\`, of which the engine has not taken ${version}${file} yet, and waits for it. ${again} ` +
      `The page of version ${String(definition.version)} tells how it stands.`;
  }
  if (cause instanceof DefinitionRegistrationNotTakenError) {
    const reason = cause.code === definitionCalledOvertakenCode ? "because other files were deployed at the same time" : "because it has no room for it at the moment";
    return `${saved} The engine has not taken ${which} yet, ${reason}. ${again}`;
  }
  const isPopulationGone = cause instanceof DiagnosedFailure && cause.diagnosis === FailureDiagnosis.EnginePopulationGone;
  if (isPopulationGone || cause instanceof DefinitionRegistrationUndecidedError || cause instanceof DefinitionArtifactIntegrityError || cause instanceof PendingVersionUnreadableError) {
    return `${saved} The engine has not taken ${which} yet, and waiting alone does not change that: whoever operates this platform has to look at its log. Do not send the file again.`;
  }
  return `${saved} Whether the engine has taken it is not known yet. ${again}`;
}

/** A version of a called process that no caller waits for, since the engine refused it for its own calls. */
export function heldBackWords(called: string, by: PendingDefinitionReference): string {
  const version = by.version === null ? "A version" : `Version ${String(by.version)}`;
  const which = by.processId === called ? `${version} of \`${called}\`` : `${version} of the file of \`${by.processId}\`, which contains \`${called}\`,`;
  return `${which} is saved but not in use, because the engine cannot take it with the processes it calls. The page of that version tells why.`;
}

/** The version that the engine was asked for, where that is an earlier one that the saved version comes after. */
function heldVersion(definition: DefinitionReference, cause: unknown): string {
  if (cause instanceof PendingVersionUnreadableError) return "an earlier version";
  const asked = (cause as Readonly<{ definition?: DefinitionReference }> | null)?.definition?.version ?? definition.version;
  return asked === definition.version ? "it" : `version ${String(asked)}, which comes first,`;
}
