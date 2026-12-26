/**
 * Why a step does not commit, transcribed from `Kernel/State/Failure.lean`. Part of `state.ts`, which re-exports it.
 */
import { assertNever, type ElementId } from "../il/types.js";
import { type HostRequest } from "./request.js";

/**
 * Why a step does not commit. Harness failures never appear here. `rolledBack` is a command whose closure could not
 * continue (no outgoing flow to take): it ends the run with the state before the command.
 */
export enum FailureTag {
  Rejected = "rejected",
  RolledBack = "rolledBack",
  SemanticFailure = "semanticFailure",
  Unsupported = "unsupported",
}

/**
 * Lean's `Halt.request`, the step needs its host to answer a request before it can commit, which is no outcome, and
 * `Halt.located`, a failure with the element it happened at.
 */
export enum HaltTag { Request = "request", Located = "located" }

/**
 * Why a semantic failure happened, which its producer states. `Model`: the model's data reaches it, so CIB's job fails
 * alike (CIB-EXT-0027). `Invariant`: admission or the kernel's own construction excludes it, so reaching it is a kernel
 * defect, which `step/jobs.ts#deferred` passes through every boundary unchanged.
 */
export enum SemanticCause {
  Model = "model",
  Invariant = "invariant",
}

/**
 * Lean's `FailureOf SemanticCause`. A semantic failure carries its `SemanticCause`, which only the step reads. A
 * rejection's `stale` says the input arrived for an open item the instance no longer has, which a host drops, where it
 * suspends the instance on any other rejected arrival (PD7); Lean's `false` is its absence. No site sets it until P2
 * classifies the arrival sites, and the record drops it.
 */
export type StepFailure =
  | { readonly tag: FailureTag.Rejected; readonly code: string; readonly stale?: true }
  | { readonly tag: FailureTag.RolledBack | FailureTag.Unsupported; readonly code: string }
  | { readonly tag: FailureTag.SemanticFailure; readonly code: string; readonly cause: SemanticCause };

/**
 * Guarded type: besides `step.ts`, its readers ask the queries below, so a stop gains a form without a change at each of
 * them. Why a step stops without committing (Lean's `Halt`, which `Failure` abbreviates): a failure; a request its host
 * must answer first, which carries no code because it is no outcome; or a failure a job's run records, at the element
 * whose micro-step raised it (`locate` in `step/jobs.ts`), CIB's latest activity of the failed command
 * (`ExecuteJobsCmd.java:112-118`).
 */
export type Failure =
  | StepFailure
  | { readonly tag: HaltTag.Request; readonly request: HostRequest }
  | { readonly tag: HaltTag.Located; readonly element: ElementId; readonly failure: StepFailure };

/**
 * A failure as a contract records it (`recorded`): without a cause, so no decoder invents one and no equality of records
 * compares one. The wire never carries a cause; `cause?: never` makes passing a step's `Failure` here a type error.
 */
export interface RecordedFailure { readonly tag: FailureTag; readonly code: string; readonly cause?: never }

/**
 * Lean's `Halt.failure?`: the failure of a stop and the element it happened at, where the stop has one; `null` for a
 * request, which is no failure.
 */
export function haltFailure(failure: Failure): readonly [ElementId | null, StepFailure] | null {
  switch (failure.tag) {
    case FailureTag.Rejected:
    case FailureTag.RolledBack:
    case FailureTag.SemanticFailure:
    case FailureTag.Unsupported:
      return [null, failure];
    case HaltTag.Located:
      return [failure.element, failure.failure];
    case HaltTag.Request:
      return null;
  }
  return assertNever(failure);
}

/** `failure` at `element`, where there is one. */
export function locatedFailure(element: ElementId | null, failure: StepFailure): Failure {
  return element === null ? failure : { tag: HaltTag.Located, element, failure };
}

/**
 * `failure` without its cause and the element it happened at, and a rejection without its `stale` flag, which no contract
 * records yet. A request is no outcome: a consumer that reaches one has no host loop to answer it, so recording it is a
 * harness failure (Lean's `Except String`).
 */
export function recorded(failure: Failure): { readonly ok: true; readonly value: RecordedFailure } | { readonly ok: false; readonly error: string } {
  const stop = haltFailure(failure)?.[1];
  return stop === undefined ? { ok: false, error: "host-request-unanswered" } : { ok: true, value: { tag: stop.tag, code: stop.code } };
}

/** Lean's `Halt.code?`: the code a failure carries; a request is no failure and carries none. */
export function haltCode(failure: Failure): string | null {
  return haltFailure(failure)?.[1].code ?? null;
}

/**
 * Lean's `Halt.rollBack`: the stop with a semantic failure turned into a rollback of the same code, as a profile that
 * rolls the operation back reads it (`entryInput` in `feature/multi-instance.ts`); any other stop unchanged.
 */
export function rollBack(failure: Failure): Failure {
  const found = haltFailure(failure);
  return found === null ? failure : locatedFailure(found[0], rolledBack(found[1]));
}

const rolledBack = (failure: StepFailure): StepFailure =>
  failure.tag === FailureTag.SemanticFailure ? { tag: FailureTag.RolledBack, code: failure.code } : failure;

/** Lean's `Except Failure α`. */
export type Result<T> =
  | { readonly ok: true; readonly value: T }
  | { readonly ok: false; readonly failure: Failure };

export function committed<T>(value: T): Result<T> { return { ok: true, value }; }

export function failed<T>(tag: Exclude<FailureTag, FailureTag.SemanticFailure>, code: string): Result<T> {
  return { ok: false, failure: { tag, code } };
}

export function semanticFailure<T>(cause: SemanticCause, code: string): Result<T> {
  return { ok: false, failure: { tag: FailureTag.SemanticFailure, code, cause } };
}

/** The step's request to its host (Lean's `.error (.request request)`). */
export function requested<T>(request: HostRequest): Result<T> { return { ok: false, failure: { tag: HaltTag.Request, request } }; }

/** An `Except` failure carried to another result type. */
export function failedWith<T>(failure: Failure): Result<T> { return { ok: false, failure }; }
