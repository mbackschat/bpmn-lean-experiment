import { longestBackoffMs } from "./recovery-backoff.js";
import {
  InvalidRecoveryInputError,
  recoveryBounds,
} from "./recovery-contracts.js";
import type {
  ClaimFirstInput,
  EnqueueCandidatesInput,
  FailLeaseInput,
  RecoveryLease,
  RetryLeaseInput,
} from "./recovery-contracts.js";

const canonicalUuidPattern =
  /^[0-9a-f]{8}-[0-9a-f]{4}-[1-5][0-9a-f]{3}-[89ab][0-9a-f]{3}-[0-9a-f]{12}$/u;
const textEncoder = new TextEncoder();

export function snapshotCandidates(input: EnqueueCandidatesInput): Required<EnqueueCandidatesInput> {
  validateFamily(input.family);
  if (input.candidateKeys.length > recoveryBounds.candidateCount) {
    throw new InvalidRecoveryInputError(
      "candidateKeys",
      `must contain at most ${recoveryBounds.candidateCount}`,
    );
  }
  return {
    family: input.family, candidateKeys: distinctKeys(input.candidateKeys, "candidateKeys"), sparesAbandoned: input.sparesAbandoned === true, longestWaitMs: longestWaitOf(input),
  };
}

export function snapshotClaim(input: ClaimFirstInput): Required<ClaimFirstInput> {
  validateFamily(input.family);
  validateBoundedInteger(input.itemKeys.length, "itemKeys", recoveryBounds.offeredKeys);
  validateLeaseToken(input.leaseToken);
  return {
    ...input,
    itemKeys: distinctKeys(input.itemKeys, "itemKeys"),
    longestWaitMs: longestWaitOf(input),
    ...snapshotLeaseTerms(input),
  };
}

function longestWaitOf({ longestWaitMs = longestBackoffMs }: Readonly<{ longestWaitMs?: number }>): number {
  validateBoundedInteger(longestWaitMs, "longestWaitMs", recoveryBounds.durationMs);
  return longestWaitMs;
}

/** What every lease of one Worker has alike. */
export function snapshotLeaseTerms(
  { workerId, leaseDurationMs }: Readonly<{ workerId: Uint8Array; leaseDurationMs: number }>,
): Readonly<{ workerId: Uint8Array; leaseDurationMs: number }> {
  validateBoundedInteger(leaseDurationMs, "leaseDurationMs", recoveryBounds.durationMs);
  validateByteValue(workerId, "workerId", recoveryBounds.workerIdBytes);
  return { workerId: Uint8Array.from(workerId), leaseDurationMs };
}

/** A key as text, to compare it by. */
export function keyText(key: Uint8Array): string {
  return Buffer.from(key).toString("hex");
}

function distinctKeys(keys: readonly Uint8Array[], field: string): readonly Uint8Array[] {
  const detached = keys.map((key, index) => {
    validateByteValue(key, `${field}[${index}]`, recoveryBounds.itemKeyBytes);
    return Uint8Array.from(key);
  });
  if (new Set(detached.map(keyText)).size !== detached.length) {
    throw new InvalidRecoveryInputError(field, "must not contain duplicates");
  }
  return detached;
}

export function snapshotLease(lease: RecoveryLease): RecoveryLease {
  validateFamily(lease.family);
  validateByteValue(lease.itemKey, "itemKey", recoveryBounds.itemKeyBytes);
  validateByteValue(lease.workerId, "workerId", recoveryBounds.workerIdBytes);
  validateLeaseToken(lease.leaseToken);
  validateSafeNonnegativeInteger(lease.leaseExpiresAtEpochMs, "leaseExpiresAtEpochMs");
  validateSafePositiveInteger(lease.attempt, "attempt");
  return {
    ...lease,
    itemKey: Uint8Array.from(lease.itemKey),
    workerId: Uint8Array.from(lease.workerId),
  };
}

export function snapshotRetry(input: RetryLeaseInput): RetryLeaseInput {
  validateNonnegativeBoundedInteger(
    input.retryDelayMs,
    "retryDelayMs",
    recoveryBounds.durationMs,
  );
  if (input.apply !== undefined && typeof input.apply !== "function") {
    throw new TypeError("recovery retry apply must be a function");
  }
  return input.apply === undefined
    ? { retryDelayMs: input.retryDelayMs }
    : { retryDelayMs: input.retryDelayMs, apply: input.apply };
}

export function snapshotFailure(input: FailLeaseInput): FailLeaseInput {
  validateBoundedText(
    input.failureCode,
    "failureCode",
    recoveryBounds.failureCodeBytes,
  );
  validateByteValue(
    input.failureEvidence,
    "failureEvidence",
    recoveryBounds.failureEvidenceBytes,
  );
  return {
    failureCode: input.failureCode,
    failureEvidence: Uint8Array.from(input.failureEvidence),
  };
}

export function validateFamily(family: string): void {
  validateBoundedText(family, "family", recoveryBounds.familyBytes);
}

export function validateLeaseToken(token: string): void {
  if (!canonicalUuidPattern.test(token)) {
    throw new InvalidRecoveryInputError(
      "leaseToken",
      "must be a canonical lowercase UUID",
    );
  }
}

export function validateBoundedInteger(
  value: number,
  field: string,
  maximum: number,
): void {
  if (!Number.isInteger(value) || value < 1 || value > maximum) {
    throw new InvalidRecoveryInputError(
      field,
      `must be an integer from 1 through ${maximum}`,
    );
  }
}

export function validateNonnegativeBoundedInteger(
  value: number,
  field: string,
  maximum: number,
): void {
  if (!Number.isInteger(value) || value < 0 || value > maximum) {
    throw new InvalidRecoveryInputError(
      field,
      `must be an integer from 0 through ${maximum}`,
    );
  }
}

function validateByteValue(
  value: Uint8Array,
  field: string,
  maximum: number,
): void {
  if (!(value instanceof Uint8Array) || value.byteLength < 1 || value.byteLength > maximum) {
    throw new InvalidRecoveryInputError(
      field,
      `must contain from 1 through ${maximum} bytes`,
    );
  }
}

function validateBoundedText(value: string, field: string, maximum: number): void {
  if (typeof value !== "string") {
    throw new InvalidRecoveryInputError(field, "must be a string");
  }
  if (!value.isWellFormed() || value.includes("\u0000")) {
    throw new InvalidRecoveryInputError(
      field,
      "must contain only Unicode scalar values and no U+0000",
    );
  }
  const length = textEncoder.encode(value).byteLength;
  if (length < 1 || length > maximum) {
    throw new InvalidRecoveryInputError(
      field,
      `must contain from 1 through ${maximum} UTF-8 bytes`,
    );
  }
}

function validateSafePositiveInteger(value: number, field: string): void {
  if (!Number.isSafeInteger(value) || value < 1) {
    throw new InvalidRecoveryInputError(field, "must be a positive safe integer");
  }
}

function validateSafeNonnegativeInteger(value: number, field: string): void {
  if (!Number.isSafeInteger(value) || value < 0) {
    throw new InvalidRecoveryInputError(field, "must be a non-negative safe integer");
  }
}
