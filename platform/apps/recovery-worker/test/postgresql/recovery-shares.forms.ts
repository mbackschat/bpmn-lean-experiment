/** The forms in which the trial shares the readings among recovery Workers, as the lists and the options of the loop that each gives it. */
import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { columnKey, dueReadingsSql, isOpenSql, RecoveryCandidatePager } from "@bpmn-lean/platform-recovery-runtime";
import type { RecoveryLoopOptions } from "@bpmn-lean/platform-recovery-runtime";

import { readingFamily } from "../support/open-lists.ts";
import type { OpenLists } from "../support/open-lists.ts";

export const forms = ["today", "row", "shares", "beside"] as const;
export type Form = typeof forms[number];
export type Lists = Pick<RecoveryLoopOptions, "listCandidateKeys" | "listBacklog" | "listWished" | "listAtRest" | "shares">;
/** Times a list and notes how long it took. */
export type Timed = <Page>(what: string, list: () => Promise<Page>) => () => Promise<Page>;

/** Whether the turn and the list of what somebody waits for ask by key if an instance is open, or as the product did before. */
export const waysToAsk = ["asBefore", "byKey"] as const;
export type WayToAsk = typeof waysToAsk[number];
/** `text` with the join with the view of all open instances that the product had in these two statements. Any other text stays. */
export const asBefore = (text: string): string => ["reading", "acted"].reduce((all, of) =>
  all.replaceAll(isOpenSql(`${of}.process_instance_id`), `EXISTS (SELECT 1 FROM bpmn_platform.open_instances AS open WHERE open.process_instance_id = ${of}.process_instance_id)`), text);

const pageSize = 1_000;
const key = columnKey("candidate_key");
const nowSql = "(SELECT floor(extract(epoch FROM statement_timestamp()) * 1000)::bigint)";
const readings = "bpmn_platform.instance_readings";
const leases = "bpmn_platform.recovery_leases";
const isOpen = (column: string) => `(SELECT open.process_instance_id FROM bpmn_platform.open_instances AS open WHERE open.process_instance_id = ${column}) IS NOT NULL`;

/** Without the instances whose own row says that they pause or that their last question stayed unanswered. */
const exceptByRow = (text: string, when: string) =>
  `SELECT found.candidate_key FROM (${text}) AS found WHERE (SELECT reading.process_instance_id FROM ${readings} AS reading WHERE reading.process_instance_id = found.candidate_key AND ${when}) IS NULL`;
/** Without those that have an attempt under way or behind them, as their lease says. */
const exceptByLease = (text: string) =>
  `SELECT found.candidate_key FROM (${text}) AS found WHERE (SELECT lease.item_key FROM ${leases} AS lease WHERE lease.family = '${readingFamily}' AND lease.item_key = found.candidate_key AND lease.attempt_count > 0) IS NULL`;

const pausesNow = `reading.paused_until_epoch_ms > ${nowSql}`;
const isSilent = "reading.paused_until_epoch_ms IS NOT NULL";

export const statements = {
  today: dueReadingsSql(),
  row: exceptByRow(dueReadingsSql(), pausesNow),
  newsByLease: exceptByLease(dueReadingsSql(undefined, "news")),
} as const;

const silentByLeaseSql = `
  SELECT lease.item_key AS candidate_key FROM ${leases} AS lease
  WHERE lease.family = '${readingFamily}' AND lease.attempt_count > 0
    AND (lease.state = 'ready' AND lease.next_attempt_at <= statement_timestamp() OR lease.state = 'leased' AND lease.lease_expires_at <= statement_timestamp())
    AND ${isOpen("lease.item_key")}
  ORDER BY COALESCE(lease.next_attempt_at, lease.lease_expires_at) LIMIT $1
`;
/** The one that pauses for longest past its time, as long as fewer than `atOnce` of them are asked by all Workers together. */
const silentByRowSql = (atOnce: number) => `
  SELECT reading.process_instance_id AS candidate_key FROM ${readings} AS reading
  WHERE reading.paused_until_epoch_ms BETWEEN (SELECT 0) AND ${nowSql} AND ${isOpen("reading.process_instance_id")}
    AND (SELECT count(*) FROM ${leases} AS lease WHERE lease.family = '${readingFamily}' AND lease.state = 'leased' AND lease.lease_expires_at > statement_timestamp() AND lease.attempt_count > 1) < ${String(atOnce)}
  ORDER BY reading.paused_until_epoch_ms LIMIT $1
`;

const silentByLease = async (pager: RecoveryCandidatePager, database: PostgresqlRuntime) => await pager.inOrder(database, { text: silentByLeaseSql, key }, 8);

/** How long each statement takes that a form sends, asked by the sampler of the course. */
export const sampled = (pager: RecoveryCandidatePager, database: PostgresqlRuntime): Readonly<Record<string, () => Promise<readonly Uint8Array[]>>> => ({
  "what is due, today's statement": async () => await pager.page(database, { family: "today", text: statements.today, key }, pageSize),
  "what is due without the pauses in the row": async () => await pager.page(database, { family: "row", text: statements.row, key }, pageSize),
  "the news without what the leases hold": async () => await pager.page(database, { family: "lease", text: statements.newsByLease, key }, pageSize),
  "the silent ones by their leases": async () => await silentByLease(pager, database),
  "the news told in the last minute": async () => await pager.page(database, { family: "minute", text: lastMinuteSql, key }, pageSize),
});

const dueRange = "reading.due_at_epoch_ms BETWEEN (SELECT 0)";
/** The same news where the index has the time at which they were told and the statement asks for the last minute alone. */
export const lastMinuteSql = dueReadingsSql(undefined, "news").replace(dueRange, `reading.told_at_epoch_ms BETWEEN (SELECT ${nowSql} - 60000)`);
if (lastMinuteSql === dueReadingsSql(undefined, "news")) throw new Error("the statement for what is due has another text than the trial expects");

/** What the trial adds to the tables: the pause in the row, for the forms that use it. */
export const pauseColumn = [
  `ALTER TABLE ${readings} ADD COLUMN paused_until_epoch_ms bigint`,
  `CREATE INDEX instance_readings_paused_idx ON ${readings} (paused_until_epoch_ms) WHERE paused_until_epoch_ms IS NOT NULL`,
] as const;
/** For the course alone: since when the row says that there is news. */
export const toldColumn = [
  `ALTER TABLE ${readings} ADD COLUMN told_at_epoch_ms bigint GENERATED ALWAYS AS (CASE
    WHEN read_at_epoch_ms IS NULL THEN COALESCE(unanswered_since_epoch_ms, 0)
    WHEN listed_mark IS DISTINCT FROM read_mark AND listed_mark IS DISTINCT FROM answered_mark THEN COALESCE(listed_at_epoch_ms, 0)
  END) STORED`,
  `CREATE INDEX instance_readings_told_idx ON ${readings} (told_at_epoch_ms) WHERE told_at_epoch_ms IS NOT NULL`,
] as const;

/** `places` are those of this Worker and `allPlaces` those of all Workers together. */
export function listsOf(form: Form, { reading }: OpenLists, database: PostgresqlRuntime, timed: Timed, places: number, allPlaces: number): Lists {
  const pager = new RecoveryCandidatePager();
  const page = (name: string, text: string) => timed(name, async () => await pager.page(database, { family: name, text, key }, pageSize));
  const asToday = {
    listBacklog: async () => await reading.listHistories(),
    listWished: timed("what somebody waits for or the overdue turn", async () => await reading.listWished()), listAtRest: timed("the turn at rest", async () => await reading.listTurn()),
  };
  if (form === "today") return { ...asToday, listCandidateKeys: timed("due", async () => await reading.listDue()) };
  if (form === "row") return { ...asToday, listCandidateKeys: page("due", statements.row) };
  const byRow = form === "shares";
  const except = (text: string) => byRow ? exceptByRow(text, isSilent) : exceptByLease(text);
  const news = page("due", except(dueReadingsSql(undefined, "news")));
  return {
    ...asToday,
    listCandidateKeys: news,
    shares: {
      news,
      others: [
        // The place of the silent counts for all Workers together where the row tells of them, and for this Worker where they are asked beside its places.
        {
          atMost: 1, isHard: true, isBeside: !byRow,
          list: byRow
            ? timed("silent", async () => await pager.inOrder(database, { text: silentByRowSql(Math.max(1, Math.floor(allPlaces / 8))), key }, 1))
            : timed("silent", async () => await silentByLease(pager, database)),
        },
        { atMost: Math.max(1, Math.floor(places / 2)), isHard: false, isBeside: false, list: page("again", except(dueReadingsSql(undefined, "again"))) },
        { atMost: Math.max(1, Math.floor(places / 4)), isHard: false, isBeside: false, list: async () => await reading.listHistories() },
      ],
      pageSize, refreshMs: 500,
      ...(byRow ? { oldAfterMs: 2_000, oldQuestions: "half", latestToo: false } : { oldAfterMs: 500, oldQuestions: "beside", latestToo: true }),
    },
  };
}
