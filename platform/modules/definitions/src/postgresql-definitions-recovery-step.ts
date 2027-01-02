import type { PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import type { RecoveryCause, RecoveryGivenUp } from "@bpmn-lean/platform-recovery-runtime";

export const PostgresqlDefinitionsRecoveryStepKind = {
  Complete: "complete",
  Intermediate: "intermediate",
  Undecided: "undecided",
  Fail: "fail",
} as const;

export type PostgresqlDefinitionsRecoveryStepKind =
  typeof PostgresqlDefinitionsRecoveryStepKind[
    keyof typeof PostgresqlDefinitionsRecoveryStepKind
  ];

export const PostgresqlDefinitionsRecoveryFailureCode = {
  StoredCorruption: "storedCorruption",
  MissingArtifact: "missingArtifact",
  HostIntegrityFailure: "hostIntegrityFailure",
} as const;

export type PostgresqlDefinitionsRecoveryFailureCode =
  typeof PostgresqlDefinitionsRecoveryFailureCode[
    keyof typeof PostgresqlDefinitionsRecoveryFailureCode
  ];

/** Why a start is given up whose row ends as `integrityFailure`, since the engine refused it, or as `addressTaken`, since the engine holds another one in its place. */
export const startGivenUp = { reason: "startIntegrityFailure" } as const satisfies RecoveryGivenUp;

export const PostgresqlDefinitionsRecoveryFailureEvidence = {
  StoredRow: "storedRow",
  RetainedIntent: "retainedIntent",
  Artifact: "artifact",
  HostResult: "hostResult",
  Lifecycle: "lifecycle",
} as const;

export type PostgresqlDefinitionsRecoveryFailureEvidence =
  typeof PostgresqlDefinitionsRecoveryFailureEvidence[
    keyof typeof PostgresqlDefinitionsRecoveryFailureEvidence
  ];

export const PostgresqlDefinitionsRecoveryIntermediateResult = {
  Applied: "applied",
  LeaseLost: "leaseLost",
} as const;

export type PostgresqlDefinitionsRecoveryIntermediateResult =
  typeof PostgresqlDefinitionsRecoveryIntermediateResult[
    keyof typeof PostgresqlDefinitionsRecoveryIntermediateResult
  ];

export type PostgresqlDefinitionsRecoveryStepResult =
  | Readonly<{
      kind: typeof PostgresqlDefinitionsRecoveryStepKind.Complete;
      apply: (session: PostgresqlSession) => Promise<RecoveryGivenUp | void>;
      cause: RecoveryCause;
    }>
  | Readonly<{
      kind: typeof PostgresqlDefinitionsRecoveryStepKind.Undecided;
      apply: (session: PostgresqlSession) => Promise<void>;
      cause: RecoveryCause;
    }>
  | Readonly<{
      kind: typeof PostgresqlDefinitionsRecoveryStepKind.Intermediate;
      applyWhileOwned: (
        session: PostgresqlSession,
      ) => Promise<PostgresqlDefinitionsRecoveryIntermediateResult>;
      continue: () => Promise<PostgresqlDefinitionsRecoveryStepResult>;
    }>
  | Readonly<{
      kind: typeof PostgresqlDefinitionsRecoveryStepKind.Fail;
      code: PostgresqlDefinitionsRecoveryFailureCode;
      evidence: PostgresqlDefinitionsRecoveryFailureEvidence;
      cause: RecoveryCause;
    }>;

export function completeWithoutDatabaseChange(): PostgresqlDefinitionsRecoveryStepResult {
  return {
    kind: PostgresqlDefinitionsRecoveryStepKind.Complete,
    apply: async () => undefined,
    cause: null,
  };
}

/**
 * The row stays open: the engine gave no answer, cannot tell yet or cannot take it now, or something the row is judged by is
 * absent, which proves nothing about it. Each of these can last for hours or months, so the row is asked for after ever longer
 * pauses. `cause` is `null` where nothing failed.
 */
export function undecided(
  cause: RecoveryCause = null,
  apply: (session: PostgresqlSession) => Promise<void> = async () => undefined,
): PostgresqlDefinitionsRecoveryStepResult {
  return { kind: PostgresqlDefinitionsRecoveryStepKind.Undecided, apply, cause };
}

export function failRecovery(
  code: PostgresqlDefinitionsRecoveryFailureCode,
  evidence: PostgresqlDefinitionsRecoveryFailureEvidence,
  cause: RecoveryCause,
): PostgresqlDefinitionsRecoveryStepResult {
  return { kind: PostgresqlDefinitionsRecoveryStepKind.Fail, code, evidence, cause };
}

/** Distinguishes retained-value decoding from driver or connectivity failures. */
export class PostgresqlDefinitionsRecoveryStoredValueError extends Error {
  constructor(cause: unknown) {
    super("stored Definitions recovery value is invalid", { cause });
    this.name = "PostgresqlDefinitionsRecoveryStoredValueError";
  }
}
