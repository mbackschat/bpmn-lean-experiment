import type { PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import { RecoveryItemRefusedError, RecoveryRaceLostError } from "@bpmn-lean/platform-recovery-runtime";
import type { RecoveryCause } from "@bpmn-lean/platform-recovery-runtime";

export const PostgresqlOperateRecoveryStepKind = {
  Complete: "complete",
  /** The engine can tell no more of the instance for now, and may never: it is asked again, less and less often. */
  Undecided: "undecided",
  Retry: "retry",
  Fail: "fail",
} as const;

export type PostgresqlOperateRecoveryStepKind = typeof PostgresqlOperateRecoveryStepKind[
  keyof typeof PostgresqlOperateRecoveryStepKind
];

export const PostgresqlOperateRecoveryRetryReason = {
  GatewayUnavailable: "gatewayUnavailable",
  ProducerNotReady: "producerNotReady",
  ExecutionAuthorityNotReady: "executionAuthorityNotReady",
} as const;

export type PostgresqlOperateRecoveryRetryReason =
  typeof PostgresqlOperateRecoveryRetryReason[
    keyof typeof PostgresqlOperateRecoveryRetryReason
  ];

export const PostgresqlOperateRecoveryFailureCode = {
  StoredCorruption: "storedCorruption",
  ProducerGap: "producerGap",
  ImpossibleAuthority: "impossibleAuthority",
  DecoderDivergence: "decoderDivergence",
  ChangedOverlap: "changedOverlap",
} as const;

export type PostgresqlOperateRecoveryFailureCode =
  typeof PostgresqlOperateRecoveryFailureCode[
    keyof typeof PostgresqlOperateRecoveryFailureCode
  ];

export const PostgresqlOperateRecoveryFailureEvidence = {
  RegistrationAndProjection: "registrationAndProjection",
  ProducerResult: "producerResult",
  PreparedPage: "preparedPage",
  ExecutionAuthority: "executionAuthority",
} as const;

export type PostgresqlOperateRecoveryFailureEvidence =
  typeof PostgresqlOperateRecoveryFailureEvidence[
    keyof typeof PostgresqlOperateRecoveryFailureEvidence
  ];

export type PostgresqlOperateRecoveryStepResult = Readonly<{ cause: RecoveryCause }> & (
  | Readonly<{
      kind: typeof PostgresqlOperateRecoveryStepKind.Complete;
      apply: (session: PostgresqlSession) => Promise<void>;
    }>
  | Readonly<{
      kind: typeof PostgresqlOperateRecoveryStepKind.Undecided;
      apply?: (session: PostgresqlSession) => Promise<void>;
    }>
  | Readonly<{
      kind: typeof PostgresqlOperateRecoveryStepKind.Retry;
      reason: PostgresqlOperateRecoveryRetryReason;
    }>
  | Readonly<{
      kind: typeof PostgresqlOperateRecoveryStepKind.Fail;
      code: PostgresqlOperateRecoveryFailureCode;
      evidence: PostgresqlOperateRecoveryFailureEvidence;
    }>
);

/** Signals that the prepared cursor or identity lost its lease-fenced database image. */
export class PostgresqlOperateRecoveryFenceError extends RecoveryRaceLostError {
  constructor() {
    super("prepared Operate recovery step lost its exact database image");
    this.name = "PostgresqlOperateRecoveryFenceError";
  }
}

export function completeWithoutDatabaseChange(): PostgresqlOperateRecoveryStepResult {
  return {
    kind: PostgresqlOperateRecoveryStepKind.Complete,
    apply: async () => undefined,
    cause: null,
  };
}

/** `apply` writes what the attempt learned, if anything. */
export function undecided(
  cause: RecoveryCause,
  apply?: (session: PostgresqlSession) => Promise<void>,
): PostgresqlOperateRecoveryStepResult {
  return { kind: PostgresqlOperateRecoveryStepKind.Undecided, cause, ...(apply === undefined ? {} : { apply }) };
}

export function retry(
  reason: PostgresqlOperateRecoveryRetryReason,
  cause: RecoveryCause,
): PostgresqlOperateRecoveryStepResult {
  return { kind: PostgresqlOperateRecoveryStepKind.Retry, reason, cause };
}

export function fail(
  code: PostgresqlOperateRecoveryFailureCode,
  evidence: PostgresqlOperateRecoveryFailureEvidence,
  cause: RecoveryCause,
): PostgresqlOperateRecoveryStepResult {
  return { kind: PostgresqlOperateRecoveryStepKind.Fail, code, evidence, cause };
}

/** The error of a write that the database refused for what its data say, with `fail`'s code and evidence as the stored failure has them. */
export function refused(
  code: PostgresqlOperateRecoveryFailureCode,
  evidence: PostgresqlOperateRecoveryFailureEvidence,
  cause: unknown,
): RecoveryItemRefusedError {
  return new RecoveryItemRefusedError(code, new TextEncoder().encode(JSON.stringify([code, evidence])), cause);
}
