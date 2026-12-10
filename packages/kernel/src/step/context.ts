/**
 * The `Ctx` every hook of a program reads, its queries filled from `Hooks`, transcribed from `Kernel/Step/Context.lean`:
 * the evaluator and the structured-value constructor, both fixed to the running input's issuer for the input's closure,
 * and the scope role read from the slots. `step.ts` builds one per input (`issuerContext`), the population per
 * publication, broadcast or evaluation.
 */
import { type Program } from "../il/types.js";
import { ScopeRole, type Ctx, type Hooks, unranked } from "../hooks.js";
import {
  type Answers, breadthUnitKey, compensationsHeld, instanceRunning, occurrenceOf, scopeOf, type Issuer, type ScopeOccurrenceId, type State,
} from "../state.js";
import { continuationBody } from "./commit.js";

/** `Ctx.scopeRole`: read from the slots, since the occurrences that ended there may be gone when an event arrives. */
export function scopeRole(state: State, scope: ScopeOccurrenceId): ScopeRole {
  const owned = scopeOf(state, scope)?.occurrence ?? null;
  const owner = owned === null ? null : occurrenceOf(state, owned);
  const ownedByInstance = owner !== null && continuationBody(owner.continuation) !== null;
  if (compensationsHeld(state.slots.compensation, scope)) return ScopeRole.CompensationHandler;
  if (ownedByInstance || instanceRunning((body) => scopeOf(state, body)?.occurrence ?? null, state.slots.multiInstances, scope)) {
    return ScopeRole.MultiInstanceInstance;
  }
  return ScopeRole.Ordinary;
}

/** The context every hook of `program` reads, its queries filled from `hooks`, for an unauthenticated call. */
export function context(hooks: Hooks, program: Program): Ctx { return issuerContext(hooks, program, null, []); }

/**
 * `context` for a call `issuer` makes with the script `answers` its input carries: the evaluator reads both, so
 * `Ctx.evaluate` and every law over it keep their type. The one place answers enter evaluation: it sets them on every
 * context a hook evaluates in, so no hook passes or drops them.
 */
export function issuerContext(hooks: Hooks, program: Program, issuer: Issuer | null, answers: Answers): Ctx {
  return {
    program, evaluate: (context, expression) => hooks.evaluate(issuer, { ...context, answers }, expression),
    construct: (context, nodes) => hooks.construct(issuer, { ...context, answers }, nodes), catches: hooks.catches,
    eventStart: hooks.eventStart, scopeRole, conditionChoices: [], issuer, issuerOrder: breadthUnitKey, issueRank: unranked, parkedRuns: null,
    inJob: false,
  };
}
