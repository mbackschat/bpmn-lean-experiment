/**
 * What people and programs do in the trial, as a process of its own, so that none of it waits for what the trial itself has to do: tasks are claimed and
 * done and instances started, all by the writers of the product.
 */
import { createPostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { claimInput, completionBinding, releaseInput } from "../../../../modules/work/test/support/work-repository-contract.ts";
import { completeAs, openLists, reviewOf } from "../support/open-lists.ts";

/** A first task that nobody has, and how often its holder has changed so far, which whoever claims it has to name. */
export type FreeTask = Readonly<{ hosting: string; generation: number }>;
export type Claim = FreeTask & Readonly<{ actionId: string; person: string; activation: number }>;
export type Claimed = Readonly<{ at: number; ms: number; outcome: string }>;
/** Instances whose first task is claimed and done, tasks that are only claimed, and instances that start. */
export type DoerMessage = Readonly<{ done?: readonly string[]; claims?: readonly Claim[]; inLanes?: InLanes; starts?: readonly string[]; stop?: true }>;
/**
 * For `forMs` each of so many lanes claims one of the tasks, releases it, and goes on to the next one, without anything between them. After the last task the first one comes again, so that
 * they never run out, and at the end nobody has any of them. All is told together.
 */
export type InLanes = Readonly<{ name: string; tasks: readonly FreeTask[]; lanes: number; forMs: number }>;
/** What came of it. The task of one of `refused` had somebody else. */
export type DoerReport = Readonly<{ isReady?: true; done: readonly string[]; refused: readonly string[]; claimed: readonly Claimed[]; released: readonly Claimed[]; started: readonly string[]; failures: readonly string[]; lanesTookMs?: number }>;

const database = createPostgresqlRuntime({
  connectionString: process.argv[2]!, applicationName: "pages-doer", maxConnections: Number(process.argv[4] ?? 16), connectionTimeoutMs: 5_000, idleTimeoutMs: 30_000, queryTimeoutMs: 5_000,
  statementTimeoutMs: 5_000, lockTimeoutMs: 2_000, idleInTransactionSessionTimeoutMs: 5_000, keepsPlans: process.argv[3] === "keepsPlans",
});
const { work, start } = openLists(database, () => performance.now());

async function claimed({ actionId, person, hosting, activation, generation }: Claim) {
  const task = reviewOf(hosting, activation);
  const own = <Event extends object>(event: Event) => ({ ...event, ...task });
  const { audit: { claimed, idempotent, conflict }, ...input } = claimInput(actionId, person, generation, actionId);
  return await work.claimTask({ ...input, task, audit: { claimed: own(claimed), idempotent: own(idempotent), conflict: own(conflict) } });
}
const claim = async (one: Claim): Promise<string> => (await claimed(one)).kind;

/** `generation` is that of the claim. */
async function release({ actionId, person, hosting, activation, generation }: Claim) {
  const task = reviewOf(hosting, activation);
  const own = <Event extends object>(event: Event) => ({ ...event, ...task });
  const { audit: { released, idempotent, conflict }, ...input } = releaseInput(actionId, person, generation, actionId);
  return await work.releaseTask({ ...input, task, audit: { released: own(released), idempotent: own(idempotent), conflict: own(conflict) } });
}

async function finish(id: string): Promise<boolean> {
  if (await claim({ actionId: `doer-claim-${id}`, person: "doer", hosting: id, activation: 1, generation: 0 }) !== "claimed") return false;
  await completeAs(work, { ...completionBinding(`doer-complete-${id}`), actorId: "doer", task: reviewOf(id) }, "committed");
  return true;
}

const failureOf = (error: unknown): string => `${String(error)}${error instanceof Error && error.cause !== undefined ? ` (${String(error.cause)})` : ""}`.slice(0, 300);
const tell = (report: Partial<DoerReport>, sent: () => void = () => undefined) => {
  process.send!({ done: [], refused: [], claimed: [], released: [], started: [], failures: [], ...report } satisfies DoerReport, undefined, undefined, sent);
};
/** Runs one piece of work and tells of it, or why it failed. */
const run = (work: () => Promise<Partial<DoerReport>>): Promise<void> => work().then(tell, (error: unknown) => { tell({ failures: [failureOf(error)] }); });

async function inLanesOf({ name, tasks, lanes, forMs }: InLanes): Promise<Partial<DoerReport>> {
  const generations = tasks.map(({ generation }) => generation);
  const [claims, releases]: [Claimed[], Claimed[]] = [[], []];
  let number = 0;
  const timed = async <Result extends Readonly<{ kind: string }>>(into: Claimed[], run: () => Promise<Result>): Promise<Result | undefined> => {
    const [at, began] = [Date.now(), performance.now()];
    let failure = "";
    const result = await run().catch((error: unknown) => { failure = failureOf(error); return undefined; });
    into.push({ at, ms: performance.now() - began, outcome: result?.kind ?? failure });
    return result;
  };
  const from = performance.now();
  await Promise.all(Array.from({ length: lanes }, async () => {
    while (performance.now() - from < forMs) {
      const [own, index] = [`${name}-${String(number)}`, number % tasks.length];
      const one = { person: `person-${String(number % 200)}`, hosting: tasks[index]!.hosting, activation: 1 };
      number += 1;
      const taken = await timed(claims, async () => await claimed({ ...one, actionId: `${own}-claim`, generation: generations[index]! }));
      if (taken?.kind !== "claimed") continue;
      const freed = await timed(releases, async () => await release({ ...one, actionId: `${own}-release`, generation: taken.result.claim.generation }));
      if (freed?.kind === "released") generations[index] = freed.result.claimGeneration;
    }
  }));
  return { claimed: claims, released: releases, lanesTookMs: performance.now() - from };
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
