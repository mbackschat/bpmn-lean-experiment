import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import { definitionCalledOvertakenCode, notTakenNeedsOperator } from "@bpmn-lean/platform-engine-gateway";

import {
  DefinitionArtifactIntegrityError, DefinitionCallsUnfitError, DefinitionRegistrationNotTakenError, DefinitionRegistrationUndecidedError, PendingVersionUnreadableError,
} from "./contracts.js";
import type { DefinitionReference, DefinitionVersionPendingError, PendingDefinitionReference, StoredFileProcess } from "./contracts.js";

/** What the sender of a version is told that is stored and has no answer of the engine's yet: what holds it up, and what ends that. */
export function pendingVersionWords({ definition, cause }: DefinitionVersionPendingError): string {
  const saved = `Version ${String(definition.version)} of \`${definition.processId}\` is saved.`;
  const again = "It is tried again by itself; do not send the file again. This can take up to five minutes.";
  const needsOperator = "waiting alone does not change that: whoever operates this platform has to look at its log. Do not send the file again.";
  const which = heldVersion(definition, cause);
  if (cause instanceof DefinitionCallsUnfitError) {
    const { unfit } = cause;
    if (unfit.kind === "refused") {
      return `${saved} The engine cannot take it with the processes it calls. ${unfit.evidence} Version ${String(definition.version)} need not be sent again: the platform asks for it by itself. This can take up to five minutes.`;
    }
    const version = unfit.by.version === null ? "a version" : `version ${String(unfit.by.version)}`;
    const file = unfit.by.processId === unfit.called ? "" : `, in the file of \`${unfit.by.processId}\``;
    return `${saved} It calls the process \`${unfit.called}\`, of which the engine has not taken ${version}${file} yet, and waits for it` +
      `${isStartersFull(unfit.failure) ? `. ${startersFullWords(unfit.failure)}` : isForOperator(unfit.failure) ? `, and ${needsOperator}` : `. ${again}`} ` +
      `The page of version ${String(definition.version)} tells how it stands.`;
  }
  if (cause instanceof DefinitionRegistrationNotTakenError && !isForOperator(cause)) {
    const reason = cause.code === definitionCalledOvertakenCode ? "because other files were deployed at the same time" : "because it could not take it at the moment";
    return `${saved} The engine has not taken ${which} yet, ${reason}. ${again}`;
  }
  if (hidesProcess(cause)) return `${saved} No version that waits comes into use at the moment, because the platform cannot read which process one of them belongs to, and ${needsOperator}`;
  if (isStartersFull(cause)) return `${saved} The engine has not taken ${which} yet. ${startersFullWords(cause)}`;
  if (isForOperator(cause)) return `${saved} The engine has not taken ${which} yet, and ${needsOperator}`;
  return `${saved} Whether the engine has taken it is not known yet. ${again}`;
}

type StartersFullError = DefinitionRegistrationUndecidedError & Readonly<{ startersFull: string }>;

/** Whether as many processes begin with a Message name of the version as the engine takes, which another version of one of them ends. */
const isStartersFull = (cause: unknown): cause is StartersFullError => cause instanceof DefinitionRegistrationUndecidedError && cause.startersFull !== null;

const startersFullWords = ({ definition: { processId }, startersFull }: StartersFullError): string =>
  `${startersFull} Deploy a new version of one of them that does not begin with it; the version that waits is then taken by itself, which can take up to five minutes. ` +
  `A new version of \`${processId}\` would wait too. To go on at once, deploy the model under another process ID and give the Message another name there.`;

/** Whether a waiting version does not tell its process, which then may be that of any other version. */
const hidesProcess = (cause: unknown): boolean => cause instanceof DiagnosedFailure && cause.diagnosis === FailureDiagnosis.WaitingVersionNameless;

/** Whether no repetition ends what kept the engine from taking a version. */
const isForOperator = (cause: unknown): boolean => (cause instanceof DiagnosedFailure && cause.diagnosis === FailureDiagnosis.EnginePopulationGone) || hidesProcess(cause) ||
  (cause instanceof DefinitionRegistrationNotTakenError && notTakenNeedsOperator(cause.code)) ||
  cause instanceof DefinitionRegistrationUndecidedError || cause instanceof DefinitionArtifactIntegrityError || cause instanceof PendingVersionUnreadableError;

/**
 * Why a pending version of `processId` came into use no more: which later file brought one of its processes into force. That ends the
 * whole file, so one with other processes besides is told how to use those without putting the replaced one back.
 */
export function replacedByWords(processId: string, declared: readonly string[], { processId: name, file }: StoredFileProcess): string {
  const later = `Version ${String(file.version)} of \`${file.processId}\`, which was sent later${file.processId === name ? "" : ` and contains \`${name}\``}, is in use already.`;
  return file.processId === processId || declared.length < 2 ? later : `${later} To use the other processes of this file, send it again without \`${name}\`.`;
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
