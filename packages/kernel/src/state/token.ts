/**
 * The token stack's entries, transcribed from `Kernel/State/Token.lean`: a closure's queued work (`State.queuedTokens`,
 * `State.batchTokens`), a token on a sequence flow, a deferred begin and the request it carries, or a deferred action, with
 * the scope occurrence each keeps busy, the reach position it holds and the flow it arrives on.
 */
import { assertNever, type ElementId, type FlowId } from "../il/types.js";
import type { Fired } from "./fired.js";
import { type Binding, type PlacementSite } from "./input.js";
import type { ItemKey } from "./items.js";
import { type Continuation, flowContinuation, type OccurrenceId, type ScopeOccurrenceId } from "./occurrence.js";
import type { InstanceFailure } from "./raise.js";
import { type ActivationRole, type Issue, type OccurrenceName, reachKey, ReachKeyTag, type ReachEntry } from "./reach.js";
/** Re-exported for `signal.ts`, as Lean's `Kernel.State.Signal` sees these modules only through this one. */
export type { Binding, Fired, InstanceFailure, ItemKey, OccurrenceId, OccurrenceName, ScopeOccurrenceId };
export type { Leave, Resume } from "./items.js";
export type { Origin, Raised } from "./raise.js";

/**
 * What `Step.begin` starts: `reserved` names a subscription's reservation to begin instead of a fresh occurrence; for an
 * Event Sub-Process, `writes` are the values the start writes outward from the new occurrence (mapped Data Outputs, then
 * delivered variables; `step.ts#writeStart`), `inner` the reservation of its start Event and `handled` the Error that
 * began it, and `locals` the values a Message delivery sets on the triggered scope (CIB-EXT-0025,
 * `DeliveryInput.triggeredScopeVariables`), which the begin installs as the new occurrence's own (`step/begin.ts#installLocals`);
 * only `fireEventStart` in `feature/subscriptions.ts` sets them. A root start's trigger carries no
 * begin: its values land before the start Event begins (`step.ts#beginRoot`).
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
  readonly locals: readonly Binding[];
}

export enum CancelTargetTag { Occurrence = "occurrence", Element = "element" }

/** Lean's `CancelTarget`: what a deferred cancel removes, one occurrence or every one of an element, named when the cancel runs. */
export type CancelTarget =
  | { readonly tag: CancelTargetTag.Occurrence; readonly occurrence: OccurrenceId }
  | { readonly tag: CancelTargetTag.Element; readonly element: ElementId };

export enum DeferredActionTag { Fire = "fire", Cancel = "cancel", Place = "place" }

/**
 * Guarded type: `step.ts` owns matching on it. Work a deferred token does when the closure reaches it (Lean's
 * `DeferredAction`): fire the open item `item`, after re-reading its condition where `recheck` asks; cancel; or place a
 * begin at `site` with its variables (`ModifyInstructionTag.Start`), below the occurrence `ancestor` where one is named,
 * whose scope occurrence is found only then, since the work before it may enter or remove one.
 */
export type DeferredAction =
  | { readonly tag: DeferredActionTag.Fire; readonly item: ItemKey; readonly fired: Fired; readonly recheck: boolean }
  | { readonly tag: DeferredActionTag.Cancel; readonly target: CancelTarget }
  | {
      readonly tag: DeferredActionTag.Place; readonly site: PlacementSite; readonly ancestor: OccurrenceName | null;
      readonly variables: readonly Binding[]; readonly locals: readonly Binding[];
    };

export enum TokenTag { Flow = "flow", Begin = "begin", Deferred = "deferred" }

/**
 * Lean's `FlowSource`: the occurrence a flow token's source left by it, by its activation and role (`feature/flow.ts`
 * `leaveSource`): an element occurrence or a Multi-Instance body, whose `take` listeners name it (R-18), since that
 * occurrence is gone by the time the token arrives.
 */
export interface FlowSource {
  readonly activation: Issue;
  readonly role: ActivationRole;
}

/**
 * One entry of a closure's work stack (`State.queuedTokens`, `State.batchTokens`), which `step.ts` owns matching on: a token on a sequence flow
 * inside a scope occurrence, with the occurrence that left by it (`source`, `feature/flow.ts` `leaveSource`), `null`
 * where an asynchronous continuation's anchor left by it, a deferred begin, the request of a `begin` signal moved onto the stack, which `step.ts`
 * dispatches as that signal, with its journal cause, when the closure reaches it, or a deferred action, which no flow
 * brings. Each carries the scope occurrence it keeps busy, Lean's `Token.busyScope`: a deferred begin's is the one its
 * request begins in, `request.scope`.
 */
export type Token =
  | { readonly tag: TokenTag.Flow; readonly flow: FlowId; readonly scope: ScopeOccurrenceId; readonly source: FlowSource | null }
  | { readonly tag: TokenTag.Begin; readonly request: BeginRequest; readonly scope: ScopeOccurrenceId }
  | { readonly tag: TokenTag.Deferred; readonly scope: ScopeOccurrenceId; readonly action: DeferredAction };

/** The flow a token arrives on; a deferred begin or action arrives on none. */
export function tokenArrivalFlow(token: Token): FlowId | null {
  switch (token.tag) {
    case TokenTag.Flow:
      return token.flow;
    case TokenTag.Begin:
    case TokenTag.Deferred:
      return null;
  }
  return assertNever(token);
}

/** Lean's `Token.flowReach`: a flow token is a position of its flow in its scope occurrence; a deferred begin or action is none. */
export function tokenReach(token: Token): ReachEntry[] {
  switch (token.tag) {
    case TokenTag.Flow:
      return [[token.scope, reachKey(ReachKeyTag.Flow, token.flow)]];
    case TokenTag.Begin:
    case TokenTag.Deferred:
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
    locals: [],
    ...fields,
  };
}
