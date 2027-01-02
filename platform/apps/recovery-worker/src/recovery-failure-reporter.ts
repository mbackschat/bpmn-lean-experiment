import { createHash } from "node:crypto";

import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import { decodeDefinitionsRecoveryCandidateKey, DefinitionsRecoveryFamily, PostgresqlDefinitionsRecoveryFailureCode, startGivenUp } from "@bpmn-lean/platform-definitions";
import { createFailureReporter, writeFailureLine, writeToStderr } from "@bpmn-lean/platform-failure-log";
import type { FailureReporter, FailureReporterOptions } from "@bpmn-lean/platform-failure-log";
import { decodeOperateRecoveryCandidateKey, PostgresqlOperateRecoveryFailureCode } from "@bpmn-lean/platform-operate";
import { isUnrecoverableKey, RecoveryItemGivenUpError, RecoveryItemLeftBehindError, unrecoverableKeyReason } from "@bpmn-lean/platform-recovery-runtime";
import { workCompletionIntegrityReason } from "@bpmn-lean/platform-work";

import { InstanceDeletionFailedError, InstanceEntriesDisagreeError, LeftoverStep } from "./deletion-turn.js";
import { RecoveryWorkerFamily } from "./family-loops.js";

/** What the worker's log tells failures of: each recovery family, and the engine's reads, which serve every family. */
export type RecoveryFailureFamily = RecoveryWorkerFamily | "engine";

const event = "recoveryFailure";

/**
 * Tells failures as `createFailureReporter` does, but every item that is given up for good, and every instance that cannot be read, in a
 * line of its own. Each is told only once, so a line held back would never be told, and there are no more lines than such items. So is an
 * item that was left behind and waits, and an ended instance that could not be deleted, each time, since their pause is long and grows. One whose
 * entries disagree comes here once a day at most.
 */
export function createRecoveryFailureReporter(options: FailureReporterOptions = {}): FailureReporter<RecoveryFailureFamily> {
  const report = createFailureReporter<RecoveryFailureFamily>(event, options);
  return (family, error) => {
    const writeLine = options.writeLine ?? writeToStderr;
    if (error instanceof DiagnosedFailure && (error.diagnosis === FailureDiagnosis.InstanceEndsAttempts || error.diagnosis === FailureDiagnosis.InstanceReadingFails)) {
      writeFailureLine({ event, family }, error, writeLine);
      return;
    }
    if (family !== "engine" && error instanceof RecoveryItemLeftBehindError) {
      writeFailureLine({ event, family, claims: error.claims, ...identityOf(family, error.itemKey) }, new DiagnosedFailure(FailureDiagnosis.ItemEndsAttempts), writeLine);
      return;
    }
    if (family !== "engine" && error instanceof InstanceEntriesDisagreeError) {
      writeFailureLine({ event, family, step: error.step, ...instanceOf(error.key) }, new DiagnosedFailure(FailureDiagnosis.InstanceEntriesDisagree), writeLine);
      return;
    }
    if (family !== "engine" && error instanceof InstanceDeletionFailedError) {
      writeFailureLine({ event, family, step: error.step, ...error.tries === null ? {} : { tries: error.tries }, ...error.step === LeftoverStep.Message || error.step === LeftoverStep.Signal ? digestOf(Buffer.from(error.key, "hex")) : instanceOf(error.key) }, new DiagnosedFailure(FailureDiagnosis.InstanceDeletionFails, { cause: error.cause }), writeLine);
      return;
    }
    if (family === "engine" || !(error instanceof RecoveryItemGivenUpError)) {
      report(family, error);
      return;
    }
    writeFailureLine({ event, family, reason: listedReason(error.reason), ...identityOf(family, error.itemKey) }, error, writeLine);
  };
}

const reasons: ReadonlySet<string> = new Set([
  ...Object.values(PostgresqlDefinitionsRecoveryFailureCode), startGivenUp.reason, ...Object.values(PostgresqlOperateRecoveryFailureCode),
  workCompletionIntegrityReason, unrecoverableKeyReason,
]);

/** Checked against the list, as the log's error codes are, so that a reason made from a stored value could not get into the log. */
function listedReason(reason: string): string {
  return reasons.has(reason) ? reason : "unlisted";
}

const instanceOf = (key: string) => identityOf(RecoveryWorkerFamily.InstancesReading, Buffer.from(key, "hex"));

/** The Process instance where the item is one. Any other key may hold what a user chose, so its digest stands for it. */
function identityOf(family: RecoveryWorkerFamily, itemKey: Uint8Array): Readonly<{ processInstanceId: string } | { itemKeySha256: string }> {
  try {
    const processInstanceId = isUnrecoverableKey(itemKey) ? null : processInstanceIdOf(family, itemKey);
    if (processInstanceId !== null) return { processInstanceId };
  } catch {
    // The digest finds the item's row all the same.
  }
  return digestOf(itemKey);
}

const digestOf = (itemKey: Uint8Array) => ({ itemKeySha256: createHash("sha256").update(itemKey).digest("hex") });

function processInstanceIdOf(family: RecoveryWorkerFamily, itemKey: Uint8Array): string | null {
  switch (family) {
    case RecoveryWorkerFamily.DefinitionsConfirmedRegistration:
      return definitionsInstance(DefinitionsRecoveryFamily.ConfirmedRegistration, itemKey);
    case RecoveryWorkerFamily.DefinitionsDirectStart:
      return definitionsInstance(DefinitionsRecoveryFamily.DirectStart, itemKey);
    case RecoveryWorkerFamily.OperateStepStatistics:
    case RecoveryWorkerFamily.InstancesReading:
      return decodeOperateRecoveryCandidateKey(itemKey);
    case RecoveryWorkerFamily.DefinitionsEngineRegistration:
    case RecoveryWorkerFamily.DefinitionsSchedule:
    case RecoveryWorkerFamily.DefinitionsMessageStart:
    case RecoveryWorkerFamily.DefinitionsTimerStart:
    case RecoveryWorkerFamily.DefinitionsHistoryDays:
    case RecoveryWorkerFamily.OperateIncidentAction:
    case RecoveryWorkerFamily.OperateIncidentAudit:
    case RecoveryWorkerFamily.OperateEnginePopulation:
    case RecoveryWorkerFamily.OperateInstanceSearch:
    case RecoveryWorkerFamily.OperateSentMessages:
    case RecoveryWorkerFamily.OperateHistoryDeletion:
    case RecoveryWorkerFamily.OperateInstanceDeletion:
    case RecoveryWorkerFamily.WorkAudit:
    case RecoveryWorkerFamily.WorkCompletion:
    case RecoveryWorkerFamily.InstancesLook:
    case RecoveryWorkerFamily.ActionsHistoryCheck:
      return null;
  }
}

function definitionsInstance(family: DefinitionsRecoveryFamily, itemKey: Uint8Array): string | null {
  const candidate = decodeDefinitionsRecoveryCandidateKey(family, itemKey);
  return "processInstanceId" in candidate ? candidate.processInstanceId : null;
}
