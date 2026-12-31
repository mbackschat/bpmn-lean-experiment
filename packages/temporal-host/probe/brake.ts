/**
 * Part of a measurement, never merged, and of its Workflow bundle alone (`brake-bundle.ts`): makes chosen Runs cost more while they are
 * replayed, in the Workflow thread itself, as on a slower machine or with a larger state, or lets their replay fail. The plan stands
 * in the bundle's text and names Runs by their Workflow ID, `*` for all others: so many loops for each activation, or `fails`.
 */
import { workflowInfo, type WorkflowInterceptors } from "@temporalio/workflow";

const plan = new Map("__BRAKE_PLAN__".split(";").map((entry): readonly [string, string] => [entry.split("=")[0]!, entry.split("=")[1] ?? "0"]));
const loopsOfOne = 100_000;
/** Kept, so that no compiler leaves the loop out. */
export let spun = 1;

export const interceptors = (): WorkflowInterceptors => {
  let replayed = 0;
  return { internals: [{ activate(input, next) {
    const { isReplaying, jobs } = input.activation;
    if (isReplaying === true && input.batchIndex === 0 && !(jobs ?? []).some((job) => job.queryWorkflow != null)) {
      replayed += 1;
      const told = plan.get(workflowInfo().workflowId) ?? plan.get("*") ?? "0";
      if (told === "fails") {
        if (replayed === 5) throw new Error("the measurement lets this replay fail");
      } else for (let loop = Number(told) * loopsOfOne; loop > 0; loop -= 1) spun = (spun * 48_271) % 2_147_483_647;
    }
    next(input);
  } }] };
};
