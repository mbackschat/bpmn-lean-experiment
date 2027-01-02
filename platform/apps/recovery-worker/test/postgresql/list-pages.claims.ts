/** A claim by the writer of the product, as the server of the people makes it. */
import type { PostgresqlWorkRepository } from "@bpmn-lean/platform-work";

import { claimInput } from "../../../../modules/work/test/support/work-repository-contract.ts";
import { reviewOf } from "../support/open-lists.ts";

/** A first task that nobody has, and how often its holder has changed so far, which whoever claims it has to name. */
export type FreeTask = Readonly<{ hosting: string; generation: number }>;
export type Claim = FreeTask & Readonly<{ actionId: string; person: string }>;
/** What came of a claim: `claimed`, or why not, by one rule in every part of the trial. */
export type Claimed = Readonly<{ at: number; ms: number; outcome: string }>;

export const failureOf = (error: unknown): string => `${String(error)}${error instanceof Error && error.cause !== undefined ? ` (${String(error.cause)})` : ""}`.slice(0, 300);

export async function claimOnce(work: Pick<PostgresqlWorkRepository, "claimTask">, { actionId, person, hosting, generation }: Claim): Promise<string> {
  const task = reviewOf(hosting);
  const own = <Event extends object>(event: Event) => ({ ...event, ...task });
  const { audit: { claimed, idempotent, conflict }, ...input } = claimInput(actionId, person, generation, actionId);
  return (await work.claimTask({ ...input, task, audit: { claimed: own(claimed), idempotent: own(idempotent), conflict: own(conflict) } })).kind;
}

export async function timedClaim(work: Pick<PostgresqlWorkRepository, "claimTask">, claim: Claim): Promise<Claimed> {
  const [at, began] = [Date.now(), performance.now()];
  const outcome = await claimOnce(work, claim).catch(failureOf);
  return { at, ms: performance.now() - began, outcome };
}
