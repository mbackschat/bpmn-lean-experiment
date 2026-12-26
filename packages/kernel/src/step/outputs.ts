/**
 * Resolving a completion's outputs, transcribed from `Kernel/Step/Outputs.lean`: the values its feature resolved, or the
 * output parameters of the Activity or idle Scope it completes, evaluated as the completion runs (R-18). `step.ts`
 * applies it.
 */
import { assertNever, elementEnvelope, programElement } from "../il/types.js";
import {
  OutputsTag, committed, compareScopeOccurrenceId, orderedHas, ownVariables, scopeOccurrenceParent, scopeOf, visible,
  type Binding, type Occurrence, type Outputs, type Result, type State,
} from "../state.js";
import { ctxActivityScope, ctxCompletionOutputs, ctxOutputReads, ctxRequireMappingsWith, type Ctx } from "../hooks.js";

/**
 * What the completing `occurrence` writes as it leaves (`Outputs`), evaluated on the state the completion runs on: an
 * Activity's output parameters over its frame (`ctxActivityScope`) behind the values it installed and submitted
 * (`ctxCompletionOutputs`), an idle Scope's over its own variables, then the chain of its parent they are written into
 * (`ctxOutputReads`), a source without a value failing the command (`ctxRequireMappingsWith`).
 */
export function resolveOutputs(ctx: Ctx, occurrence: Occurrence, outputs: Outputs, state: State): Result<readonly Binding[]> {
  const element = programElement(ctx.program, occurrence.element);
  const mappings = (element === null ? null : elementEnvelope(element))?.outputs ?? [];
  switch (outputs.tag) {
    case OutputsTag.Values:
      return committed(outputs.writes);
    case OutputsTag.Activity:
      return ctxCompletionOutputs(ctx, state.logicalTimeMs, outputs.unconsumed, mappings,
        ctxActivityScope(ctx, state, occurrence.id, occurrence.scope), outputs.installed, outputs.values);
    case OutputsTag.Scope: {
      if (orderedHas(state.interrupted, outputs.scope, compareScopeOccurrenceId)) return committed([]);
      const parent = scopeOccurrenceParent(scopeOf(state, outputs.scope));
      const outer = parent === null ? [] : visible(state, ctx.program, parent);
      return ctxRequireMappingsWith(ctx, ctxOutputReads(ctx, state.logicalTimeMs, ownVariables(state, outputs.scope), [], outer),
        mappings);
    }
  }
  return assertNever(outputs);
}
