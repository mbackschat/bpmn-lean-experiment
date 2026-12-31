import type { PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import type { RecoveryCause, RecoveryGivenUp } from "@bpmn-lean/platform-recovery-runtime";

export const PostgresqlDefinitionsRecoveryStepKind = {
  Complete: "complete",
  Intermediate: "intermediate",
  Undecided: "undecided",
  Retry: "retry",
  Fail: "fail",
} as const;

export type PostgresqlDefinitionsRecoveryStepKind =
  typeof PostgresqlDefinitionsRecoveryStepKind[
    keyof typeof PostgresqlDefinitionsRecoveryStepKind
  ];

export const PostgresqlDefinitionsRecoveryRetryReason = {
  HostUnavailable: "hostUnavailable",
  StartPending: "startPending",
  EvidenceMissing: "evidenceMissing",
} as const;

export type PostgresqlDefinitionsRecoveryRetryReason =
  typeof PostgresqlDefinitionsRecoveryRetryReason[
    keyof typeof PostgresqlDefinitionsRecoveryRetryReason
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
      kind: typeof PostgresqlDefinitionsRecoveryStepKind.Retry;
      reason: PostgresqlDefinitionsRecoveryRetryReason;
      cause: RecoveryCause;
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

/** The host knows nothing of a start that may have been sent, so the row stays `indeterminate` and is asked for later. */
export function undecidedStart(
  apply: (session: PostgresqlSession) => Promise<void> = async () => undefined,
): PostgresqlDefinitionsRecoveryStepResult {
  return { kind: PostgresqlDefinitionsRecoveryStepKind.Undecided, apply, cause: null };
}

/** What the engine deployment serves, reads or holds keeps a stored start from being sent, so the row stays as it is and waits. That can last for months, so it is asked for after ever longer pauses. */
export function unreadyStart(cause: RecoveryCause = null): PostgresqlDefinitionsRecoveryStepResult {
  return { kind: PostgresqlDefinitionsRecoveryStepKind.Undecided, apply: async () => undefined, cause };
}

/** `cause` is `null` where the host answered that it cannot tell. */
export function retryHostUnavailable(cause: RecoveryCause): PostgresqlDefinitionsRecoveryStepResult {
  return {
    kind: PostgresqlDefinitionsRecoveryStepKind.Retry,
    reason: PostgresqlDefinitionsRecoveryRetryReason.HostUnavailable,
    cause,
  };
}

/** The host retains the start, which has no verdict yet: its dispatcher records it, or a later pass does. */
export function retryStartPending(): PostgresqlDefinitionsRecoveryStepResult {
  return {
    kind: PostgresqlDefinitionsRecoveryStepKind.Retry,
    reason: PostgresqlDefinitionsRecoveryRetryReason.StartPending,
    cause: null,
  };
}

/** Something the row must be judged by is absent for now, which proves nothing about the row. */
export function retryEvidenceMissing(): PostgresqlDefinitionsRecoveryStepResult {
  return {
    kind: PostgresqlDefinitionsRecoveryStepKind.Retry,
    reason: PostgresqlDefinitionsRecoveryRetryReason.EvidenceMissing,
    cause: null,
  };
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
