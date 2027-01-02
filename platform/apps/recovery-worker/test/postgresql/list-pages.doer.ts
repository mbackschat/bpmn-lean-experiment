/**
 * What people and programs do in the trial, as a process of its own, so that none of it waits for what the trial itself has to do: tasks are claimed and
 * done and instances started, all by the writers of the product.
 */
import { createPostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { claimInput, completionBinding } from "../../../../modules/work/test/support/work-repository-contract.ts";
import { completeAs, openLists, reviewOf } from "../support/open-lists.ts";

export type Claim = Readonly<{ actionId: string; person: string; hosting: string; activation: number }>;
export type Claimed = Readonly<{ at: number; ms: number; outcome: string }>;
/** Instances whose first task is claimed and done, tasks that are only claimed, and instances that start. */
export type DoerMessage = Readonly<{ done?: readonly string[]; claims?: readonly Claim[]; inLanes?: InLanes; starts?: readonly string[]; stop?: true }>;
/** Claims one after the other in so many lanes at the same time, without anything between them, for `forMs` at most. All of them are told together. */
export type InLanes = Readonly<{ claims: readonly Claim[]; lanes: number; forMs: number }>;
/** What came of it. The task of one of `refused` had somebody else. */
export type DoerReport = Readonly<{ isReady?: true; done: readonly string[]; refused: readonly string[]; claimed: readonly Claimed[]; started: readonly string[]; failures: readonly string[]; lanesTookMs?: number }>;

const database = createPostgresqlRuntime({
  connectionString: process.argv[2]!, applicationName: "pages-doer", maxConnections: Number(process.argv[4] ?? 16), connectionTimeoutMs: 5_000, idleTimeoutMs: 30_000, queryTimeoutMs: 5_000,
  statementTimeoutMs: 5_000, lockTimeoutMs: 2_000, idleInTransactionSessionTimeoutMs: 5_000, keepsPlans: process.argv[3] === "keepsPlans",
});
const { work, start } = openLists(database, () => performance.now());

async function claim({ actionId, person, hosting, activation }: Claim): Promise<string> {
  const task = reviewOf(hosting, activation);
  const own = <Event extends object>(event: Event) => ({ ...event, ...task });
  const { audit: { claimed, idempotent, conflict }, ...input } = claimInput(actionId, person, 0, actionId);
  return (await work.claimTask({ ...input, task, audit: { claimed: own(claimed), idempotent: own(idempotent), conflict: own(conflict) } })).kind;
}

async function finish(id: string): Promise<boolean> {
  if (await claim({ actionId: `doer-claim-${id}`, person: "doer", hosting: id, activation: 1 }) !== "claimed") return false;
  await completeAs(work, { ...completionBinding(`doer-complete-${id}`), actorId: "doer", task: reviewOf(id) }, "committed");
  return true;
}

const failureOf = (error: unknown): string => `${String(error)}${error instanceof Error && error.cause !== undefined ? ` (${String(error.cause)})` : ""}`.slice(0, 300);
const tell = (report: Partial<DoerReport>, sent: () => void = () => undefined) => {
  process.send!({ done: [], refused: [], claimed: [], started: [], failures: [], ...report } satisfies DoerReport, undefined, undefined, sent);
};
/** Runs one piece of work and tells of it, or why it failed. */
const run = (work: () => Promise<Partial<DoerReport>>): Promise<void> => work().then(tell, (error: unknown) => { tell({ failures: [failureOf(error)] }); });

async function inLanesOf({ claims, lanes, forMs }: InLanes): Promise<Partial<DoerReport>> {
  const waiting = claims[Symbol.iterator]();
  const claimed: Claimed[] = [];
  const from = performance.now();
  await Promise.all(Array.from({ length: lanes }, async () => {
    for (let next = waiting.next(); next.done !== true && performance.now() - from < forMs; next = waiting.next()) {
      const [at, began] = [Date.now(), performance.now()];
      const outcome = await claim(next.value).catch(failureOf);
      claimed.push({ at, ms: performance.now() - began, outcome });
    }
  }));
  return { claimed, lanesTookMs: performance.now() - from };
}

const underWay = new Set<Promise<void>>();
const begin = (work: () => Promise<Partial<DoerReport>>): void => {
  const piece = run(work).finally(() => { underWay.delete(piece); });
  underWay.add(piece);
};
process.on("message", ({ done = [], claims = [], inLanes, starts = [], stop }: DoerMessage) => {
  for (const id of done) begin(async () => await finish(id) ? { done: [id] } : { refused: [id] });
  for (const id of starts) begin(async () => { await start(id); return { started: [id] }; });
  if (inLanes !== undefined) begin(async () => await inLanesOf(inLanes));
  for (const one of claims) {
    begin(async () => {
      const [at, began] = [Date.now(), performance.now()];
      const outcome = await claim(one).catch(failureOf);
      return { claimed: [{ at, ms: performance.now() - began, outcome }] };
    });
  }
  if (stop === true) void (async () => {
    await Promise.all(underWay);
    await database.close();
    await new Promise<void>((resolve) => { tell({}, resolve); });
    process.exit(0);
  })();
});
// Every connection is open before anything is measured.
await Promise.all(Array.from({ length: Number(process.argv[4] ?? 1) }, async () => { await database.query({ text: "SELECT pg_sleep(0.2)" }); }));
tell({ isReady: true });
