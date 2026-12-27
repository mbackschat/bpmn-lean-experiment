/** Makes a failing run short enough to read: fewer steps, fewer decisions, and then the events that are left. */
import { commandIdOf, following, grouped, isDeploy, run, type Json, type Plan, type Workload } from "./host-interleavings.ts";
import { judge, type Judged, type Verdict } from "./interleaving-oracle.ts";

export interface Failing {
  readonly workload: Workload;
  readonly plan: Plan;
}

/** How many runs one shrinking may take, and how often their judging may run the kernel; it stops with what it has then. */
const shrinkRuns = 300;
const shrinkKernelRuns = 20_000;

/** Runs `failing` as its plan says and judges it; `unmet` are the decisions of the plan whose move never came. */
export async function replay({ workload, plan }: Failing): Promise<Judged & { readonly history: readonly string[]; readonly unmet: readonly string[] }> {
  const { scheduler, unmet } = following(plan);
  const outcome = await run(workload, scheduler);
  return { ...judge(workload, outcome), history: outcome.history, unmet: unmet() };
}

/** `workload` without its step `index`, `null` for a deployment, which others name by its ordinal. */
function withoutStep(workload: Workload, index: number): Workload | null {
  const steps = workload.document.steps as readonly Json[];
  if (isDeploy(steps[index]!)) return null;
  const inGroup = index >= workload.from && index < workload.to;
  const from = index < workload.from ? workload.from - 1 : workload.from;
  const to = index < workload.from || inGroup ? workload.to - 1 : workload.to;
  return grouped({ ...workload, callers: workload.callers?.filter((_, other) => other !== index) ?? null, document: { ...workload.document, steps: steps.filter((_, other) => other !== index) } }, from, to);
}

/** `list` without `count` entries from `index` on, as `failing`'s `part`. */
function withoutDecisions({ workload, plan }: Failing, part: keyof Plan, index: number, count: number): Failing {
  return { workload, plan: { ...plan, [part]: (plan[part] as readonly unknown[]).filter((_, other) => other < index || other >= index + count) } };
}

/** The smallest case found from `failing` that still gets `verdict`; `spent` names the bound that ended the search, `null` when nothing smaller does. */
export async function shrink(failing: Failing, verdict: Verdict): Promise<Failing & { readonly spent: string | null }> {
  let least = failing;
  let runs = 0;
  let kernelRuns = 0;
  let spent: string | null = null;
  /** Takes `next` for the smallest if it still gets the verdict. */
  const taken = async (next: Failing | null): Promise<boolean> => {
    if (next === null || spent !== null) return false;
    runs += 1;
    const judged = await replay(next);
    kernelRuns += judged.kernelRuns;
    if (runs === shrinkRuns) spent = `shrinkRuns, ${String(shrinkRuns)}`;
    else if (kernelRuns >= shrinkKernelRuns) spent = `shrinkKernelRuns, ${String(shrinkKernelRuns)}`;
    if (judged.verdict !== verdict) return false;
    least = next;
    return true;
  };
  for (let before: Failing | null = null; before !== least;) {
    before = least;
    // The decisions first, in halves: most of them decide nothing, and the fewer are left the more steps can go.
    for (const part of ["suggested", "lost", "repeated", "held", "ranks"] as const) {
      for (let count = least.plan[part].length; count >= 1; count = Math.floor(count / 2)) {
        for (let index = least.plan[part].length - count; index > -count; index -= count) {
          const start = Math.max(0, index);
          await taken(withoutDecisions(least, part, start, count + index - start));
        }
      }
    }
    for (let index = least.workload.document.steps.length - 1; index >= 0; index -= 1) {
      const shorter = withoutStep(least.workload, index);
      if (shorter !== null) await taken({ workload: shorter, plan: least.plan });
    }
  }
  return { ...least, spent };
}

/** `failing` for a reader: its steps, the decisions that matter, what stood against it and the events since the steps sent at once. */
export async function told(failing: Failing): Promise<string> {
  const { workload, plan } = failing;
  const { verdict, why, history } = await replay(failing);
  const steps = workload.document.steps as readonly Json[];
  const names = (from: number, to: number): string => steps.slice(from, to).map(commandIdOf).join("; ") || "nothing";
  const first = steps.slice(workload.from, workload.to).map((step) => history.indexOf(`${commandIdOf(step)} is sent`)).filter((index) => index >= 0);
  return [
    `${verdict}: ${workload.id}`, `  ${why}`,
    ...(workload.callers === null ? [] : [`  callers: ${workload.callers.slice(workload.from, workload.to).join(", ")}`]), `  registry: ${JSON.stringify(workload.registry)}`,
    `  first: ${names(0, workload.from)}`, `  at once: ${names(workload.from, workload.to)}`, `  then: ${names(workload.to, steps.length)}`,
    `  plan: ${JSON.stringify(plan)}`, "  events:",
    ...history.slice(first.length === 0 ? 0 : Math.min(...first)).map((line) => `    ${line}`),
  ].join("\n");
}
