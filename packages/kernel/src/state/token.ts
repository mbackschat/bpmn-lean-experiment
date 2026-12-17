/**
 * The token stack's entries, transcribed from `Kernel/State/Token.lean`: a closure's queued work (`State.queuedTokens`,
 * `State.batchTokens`), a token on a sequence flow or a deferred begin and the request it carries, with the scope
 * occurrence each keeps busy, the reach position it holds and the flow it arrives on.
 */
import { assertNever, type ElementId, type FlowId } from "../il/types.js";
import { type Binding, noStartTrigger, type StartTrigger } from "./input.js";
import { type Continuation, flowContinuation, type OccurrenceId, type ScopeOccurrenceId } from "./occurrence.js";
import type { InstanceFailure } from "./raise.js";
import { reachKey, ReachKeyTag, type ReachEntry } from "./reach.js";

/**
 * What `Step.begin` starts: `reserved` names a subscription's reservation to begin instead of a fresh occurrence; for an
 * Event Sub-Process, `writes` are the values the start writes outward from the new occurrence (mapped Data Outputs, then
 * delivered variables; `step.ts#writeStart`), `inner` the reservation of its start Event and `handled` the Error that
 * began it; `trigger` is what fired a start Event.
 */
export interface BeginRequest {
  readonly element: ElementId;
  readonly scope: ScopeOccurrenceId;
  readonly continuation: Continuation;
  readonly incoming: FlowId | null;
  readonly reserved: OccurrenceId | null;
  readonly writes: readonly Binding[];
  readonly inner: OccurrenceId | null;
  readonly handled: InstanceFailure | null;
  readonly trigger: StartTrigger;
}

export enum TokenTag { Flow = "flow", Begin = "begin" }

/**
 * One entry of a closure's work stack (`State.queuedTokens`, `State.batchTokens`), which `step.ts` owns matching on: a token on a sequence flow
 * inside a scope occurrence, or a deferred begin, the request of a `begin` signal moved onto the stack, which `step.ts`
 * dispatches as that signal, with its journal cause, when the closure reaches it. Both carry the scope occurrence they
 * keep busy, Lean's `Token.busyScope`: a deferred begin's is the one its request begins in, `request.scope`.
 */
export type Token =
  | { readonly tag: TokenTag.Flow; readonly flow: FlowId; readonly scope: ScopeOccurrenceId }
  | { readonly tag: TokenTag.Begin; readonly request: BeginRequest; readonly scope: ScopeOccurrenceId };

/** The flow a token arrives on; a deferred begin arrives on none. */
export function tokenArrivalFlow(token: Token): FlowId | null {
  switch (token.tag) {
    case TokenTag.Flow:
      return token.flow;
    case TokenTag.Begin:
      return null;
  }
  return assertNever(token);
}

/** Lean's `Token.flowReach`: a flow token is a position of its flow in its scope occurrence; a deferred begin is none. */
export function tokenReach(token: Token): ReachEntry[] {
  switch (token.tag) {
    case TokenTag.Flow:
      return [[token.scope, reachKey(ReachKeyTag.Flow, token.flow)]];
    case TokenTag.Begin:
      return [];
  }
  return assertNever(token);
}

/** A `BeginRequest` with Lean's field defaults. */
export function beginRequest(fields: Pick<BeginRequest, "element" | "scope"> & Partial<BeginRequest>): BeginRequest {
  return {
    continuation: flowContinuation,
    incoming: null,
    reserved: null,
    writes: [],
    inner: null,
    handled: null,
    trigger: noStartTrigger,
    ...fields,
  };
}
