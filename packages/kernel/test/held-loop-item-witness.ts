/**
 * The B5 witness of the third K5b review (`held-loop-item.test.ts`), shared with the catalog profiles' control
 * (`packages/differential/test/held-loop-item-profiles.test.ts`): `T`, a loop over `items` around `TS -> U -> ERR`, `ERR`
 * throwing `C`, and the interrupting Event Sub-Process `X` of `T` catching `C` into `tag` and reading `item` through a
 * Data Input Association.
 */
import {
  activity, append, base, end, errorTrigger, escalationTrigger, eventSubProcess, flow, loop, mapping, scope, start, task, userWork,
  variable, withEventSubProcessStart, withFlows, withOptions,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

export const readsItem: Json[] = [mapping("ix", variable("item"), "dataAssociation")];

export type Variant = Readonly<{ binding: string; mode: string; kind: string }>;

/** Each binding, Error or Escalation, and loop mode. */
export const variants: readonly Variant[] = ["dataAssociations", "loopReferences"].flatMap((binding) => ["error", "escalation"].flatMap((kind) =>
  ["sequential", "parallel"].map((mode) => ({ binding, mode, kind }))));

export const named = ({ binding, mode, kind }: Variant): string => `${binding}, ${mode}, ${kind}`;

/** A loop in `mode` naming its item `item` under `binding`, with `over` merged in. */
export const looped = (binding: string, mode: string, over: Json = {}): Json =>
  loop({ mode, outputDataItem: null, ...(binding === "loopReferences" ? { inputDataItem: null, elementVariable: "item" } : {}), ...over });

/** The witness under `options`, `X` catching with `codeVariable` and reading `inputs`. */
export function witness({ binding, mode, kind }: Variant, options: Json = {}, inputs: Json[] = readsItem, codeVariable: string | null = "tag"): Json {
  const caught = (kind === "error" ? errorTrigger : escalationTrigger)({ code: "C", codeVariable });
  const thrown = kind === "error" ? { error: { payload: { code: "C", message: null } } } : { escalation: { payload: { code: "C" } } };
  const json = withFlows(append(task(scope("T", "embedded", {}, { multiInstance: looped(binding, mode) }))(base()),
    start("TS", null, [], "T"), activity("U", userWork(), {}, "T"), end("ERR", thrown, "T"),
    scope("X", eventSubProcess(caught, true), {}, { inputs }, "T")), flow("ts", "TS", "U"), flow("ue", "U", "ERR"));
  return withOptions({ ...withEventSubProcessStart(json, "X"), variables: ["items", "tag"] }, {
    branchSchedule: "declarationDepthFirst", interruptedScopeEnd: "completed", errorCatchVariables: "eventScope", localValues: "outputSet",
    multiInstanceBinding: binding, ...options,
  });
}
