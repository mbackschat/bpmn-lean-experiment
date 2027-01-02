/**
 * The people who do tasks and the programs that start instances, as a process of their own, so that none of it waits for what the trial itself has to do. All of it is stored by the
 * writers of the product over connections of its own. The claims that are counted go through the server of the people and not through here.
 */
import { createPostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { completionBinding } from "../../../../modules/work/test/support/work-repository-contract.ts";
import { completeAs, openLists, reviewOf } from "../support/open-lists.ts";
import { claimOnce, failureOf } from "./list-pages.claims.ts";

/** Instances whose first task is claimed and done, and instances that start. */
export type DoerMessage = Readonly<{ done?: readonly string[]; starts?: readonly string[]; stop?: true }>;
/** What came of it. The task of one of `refused` had somebody else. */
export type DoerReport = Readonly<{ isReady?: true; done: readonly string[]; refused: readonly string[]; started: readonly string[]; failures: readonly string[] }>;

const [connectionString = "", connections = "16"] = process.argv.slice(2);
const database = createPostgresqlRuntime({
  connectionString, applicationName: "pages-doer", maxConnections: Number(connections), connectionTimeoutMs: 5_000, idleTimeoutMs: 30_000, queryTimeoutMs: 5_000,
  statementTimeoutMs: 5_000, lockTimeoutMs: 2_000, idleInTransactionSessionTimeoutMs: 5_000,
});
const { work, start } = openLists(database, () => performance.now());

async function finish(id: string): Promise<boolean> {
  if (await claimOnce(work, { actionId: `doer-claim-${id}`, person: "doer", hosting: id, generation: 0 }) !== "claimed") return false;
  await completeAs(work, { ...completionBinding(`doer-complete-${id}`), actorId: "doer", task: reviewOf(id) }, "committed");
  return true;
}

const tell = (report: Partial<DoerReport>, sent: () => void = () => undefined) => {
  process.send!({ done: [], refused: [], started: [], failures: [], ...report } satisfies DoerReport, undefined, undefined, sent);
};
const underWay = new Set<Promise<void>>();
/** Runs one piece of work and tells of it, or why it failed. */
const begin = (run: () => Promise<Partial<DoerReport>>): void => {
  const piece: Promise<void> = run().then(tell, (error: unknown) => { tell({ failures: [failureOf(error)] }); }).finally(() => { underWay.delete(piece); });
  underWay.add(piece);
};
process.on("message", ({ done = [], starts = [], stop }: DoerMessage) => {
  for (const id of done) begin(async () => await finish(id) ? { done: [id] } : { refused: [id] });
  for (const id of starts) begin(async () => { await start(id); return { started: [id] }; });
  if (stop === true) void (async () => {
    await Promise.all(underWay);
    await database.close();
    await new Promise<void>((resolve) => { tell({}, resolve); });
    process.exit(0);
  })();
});
// Every connection is open before anything is measured.
await Promise.all(Array.from({ length: Number(connections) }, async () => { await database.query({ text: "SELECT pg_sleep(0.2)" }); }));
tell({ isReady: true });
