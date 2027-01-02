/** The statements of the shared mode's history answered from two lists, for tests without a database. */
import { ActionHistoryCheck, AuditSearchService, PostgresqlAuditRepository } from "@bpmn-lean/platform-audit";
import type { HistoryCompleteness, WorkAuditEvent } from "@bpmn-lean/platform-contracts";
import type { PostgresqlQuery, PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { workItem } from "./audit-repository-contract.ts";
import { workRows } from "./stored-audit-rows.ts";

const { boundSql } = await import(new URL("../../dist/postgresql-audit-values.js", import.meta.url).href) as typeof import("../../src/postgresql-audit-values.ts");
const { PostgresqlHistoryReader } = await import(new URL("../../dist/postgresql-audit-stream.js", import.meta.url).href) as typeof import("../../src/postgresql-audit-stream.ts");
const { workStream } = await import(new URL("../../dist/postgresql-audit-repository.js", import.meta.url).href) as typeof import("../../src/postgresql-audit-repository.ts");

export type Stored = Map<number, PostgresqlRow>;

export const event = (ordinal: number): WorkAuditEvent => workItem(ordinal).event;

/** A delivered history of `head` entries, its looks for the actor of all of them, and the kinds of statement that the last look sent. */
export function history(head: number) {
  const second: Stored = new Map(workRows(head).map((row) => [Number(row.ordinal), row]));
  const first: Stored = new Map([...second].map(([ordinal, { event_id, action_id, action_outcome, event_json }]) =>
    [ordinal, { ordinal: String(ordinal), event_id, action_id, action_outcome, event_json, hosting_process_instance_id: Buffer.from(event(ordinal).hostingProcessInstanceId) }]));
  const heads = { first: head, second: head };
  /** The entries that were deleted with their instances, each of which has a mark. */
  const deleted = new Set<number>();
  /** The records that the database refuses to read. */
  const unreadable = new Set<Stored>();
  /** The entries of a record that it cannot read. It refuses each statement that reaches one of them, and counts the entries without them, in the index. */
  const unreadableEntries = new Map<Stored, readonly number[]>();
  /** Whether a page reads the entries that it selects, and a count those that it counts, as where not everybody sees a part of the table yet, and not their index alone. */
  const pages: { readEntries: boolean; ofSelection: readonly number[] } = { readEntries: false, ofSelection: [] };
  /** The entries of a record that stand in it twice, as they can where the index of its key is damaged. */
  const twice = new Map<Stored, readonly number[]>();
  /** How many entries of a record an index lacks, by the columns of the index; null where the database cannot read it, or what it says instead of counting. */
  const lacking = new Map<Stored, Readonly<Record<string, number | null | Error>>>();
  /** The indexes that the database has not, or does not use. */
  const unusable = new Set<string>();
  /** How many entries one statement can count before the database ends it. */
  const counts = { atMost: Number.POSITIVE_INFINITY };
  /** How many entries each statement that counts through an index asked for. */
  let parts: number[] = [];
  /** The kinds of statement that take too long, and who ends them: the driver without an answer, or the database. */
  const late = new Set<string>();
  const ends = { byDatabase: false };
  /** What happens once, right behind the first answer to a statement of this kind. */
  const following = new Map<string, () => void>();
  let statements: string[] = [];
  let refusals = 0;
  /** What the database says of the age of the last check. */
  let isLate = false;
  /** What the daily check stored, by the column. */
  let check: PostgresqlRow | undefined;
  /** The numbers that it stored, and what it found of each. */
  let known: readonly (readonly [ordinal: number, kind: string])[] = [];
  const named = (...kinds: readonly string[]) => known.filter(([, kind]) => kinds.includes(kind)).map(([ordinal]) => ordinal);
  /** The entries whose texts the last look read by their number. */
  let asked: readonly number[] = [];
  const answers = (kind: string, rows: readonly PostgresqlRow[]) => {
    statements.push(kind);
    if (late.has(kind)) throw ends.byDatabase ? Object.assign(new Error("canceling statement due to statement timeout"), { code: "57014" }) : new Error("Query read timeout");
    const follows = following.get(kind);
    following.delete(kind);
    follows?.();
    return { rows, rowCount: rows.length };
  };
  const textOf = (record: Stored, ordinal: number) => record.get(ordinal)?.event_json as string | undefined;
  const sorted = (ordinals: Iterable<number>) => [...ordinals].toSorted((one, other) => one - other);
  const timesIn = (record: Stored, ordinal: number) => record.has(ordinal) ? twice.get(record)?.includes(ordinal) === true ? 2 : 1 : 0;
  const rowsOf = (record: Stored, ordinals: readonly number[]) => ordinals.flatMap((ordinal) => Array.from({ length: timesIn(record, ordinal) }, () => record.get(ordinal)!));
  const totalsOf = (record: Stored, but: readonly number[] = []) => {
    const left = sorted(record.keys()).filter((ordinal) => !but.includes(ordinal));
    return { count: String(left.length), first: left.length === 0 ? null : String(left[0]), last: left.length === 0 ? null : String(left.at(-1)), sum: left.length === 0 ? null : String(left.reduce((sum, ordinal) => sum + ordinal, 0)) };
  };
  const query = async ({ text, values = [] }: PostgresqlQuery) => {
    if (text.includes("AS deleted_entry")) return answers("marks", (values[0] as readonly number[]).filter((ordinal) => deleted.has(ordinal) && !(text.includes("NOT EXISTS") && (first.has(ordinal) || second.has(ordinal)))).map((ordinal) => ({ deleted_entry: String(ordinal) })));
    if (text.includes("AS deleted_bits")) {
      const [from, to, limit] = values as readonly [number, number, number];
      const thousands = Array.from({ length: to - from + 1 }, (_, index) => from + index).map((thousand) => ({
        thousand: String(thousand), deleted_bits: Array.from({ length: 1_000 }, (_, index) => deleted.has(thousand * 1_000 + index + 1) ? "1" : "0").join(""),
      })).filter(({ deleted_bits: bits }) => bits.includes("0"));
      return answers("places", (text.includes("DESC") ? thousands.toReversed() : thousands).slice(0, limit));
    }
    if (text.includes("AS known")) {
      const through = values[1] as number;
      const upTo = (kind: string) => named(kind).filter((ordinal) => ordinal <= through).map(String);
      return answers("known", [{
        entries: check?.result_entries ?? null, began_at: check?.result_began_at_epoch_ms ?? null, is_compared: check?.result_compared ?? null, is_late: isLate,
        unmarked: String(Math.max(0, Number(check?.result_damaged ?? 0) + Number(check?.result_missing ?? 0) - 1_000)),
        known_damaged: upTo("damaged"), known_missing: upTo("missing"), index_losses: JSON.parse(String(check?.result_index_losses ?? "null")), has_deleted: deleted.size > 0,
      }]);
    }
    if (text.includes("DELETE FROM bpmn_platform.action_history_damage")) {
      const [, after, through] = values as readonly [string, number, number | null];
      known = known.filter(([ordinal]) => ordinal <= after || (through !== null && ordinal > through));
      return answers("forget", []);
    }
    if (text.includes("INSERT INTO bpmn_platform.action_history_damage")) {
      known = [...known, ...(values[1] as readonly number[]).map((ordinal, index) => [ordinal, (values[2] as readonly string[])[index]!] as const)].toSorted(([one], [other]) => one - other);
      return answers("remember", []);
    }
    if (text.includes("bpmn_platform.action_history_checks")) {
      if (text.includes("INSERT")) check = { ...check, ...Object.fromEntries([...text.matchAll(/(\w+) = EXCLUDED/gu)].map(([, column], index) => [column!, values[index + 1] ?? null])) };
      return answers("check", [{ ...check, counting: check?.counting == null ? null : JSON.parse(String(check.counting)), now_epoch_ms: "1" }]);
    }
    if (text.includes("set_config(")) return answers("settings", [{ is_usable: !unusable.has(values[0] as string), index_path: `base/1/${String(values[0])}` }]);
    if (text.includes("AS exceeds")) {
      const exceeds = [...first.keys()].some((ordinal) => ordinal > heads.first) || [...second.keys()].some((ordinal) => ordinal > heads.second);
      return answers("heads", [{ source_head: String(heads.first), sink_head: String(heads.second), exceeds }]);
    }
    const [ofFirst, ofSecond] = ["bpmn_platform.work_audit_outbox", "bpmn_platform.audit_work_events"].map((table) => text.includes(table));
    const record = ofFirst ? first : second;
    const counted = text.includes("AS counted") ? /ORDER BY ([^)]+) LIMIT (\d+)/u.exec(text) : null;
    if (counted !== null) {
      const [columns, length] = [counted[1]!, Number(counted[2])];
      parts.push(length);
      if (length > counts.atMost) throw Object.assign(new Error("canceling statement due to statement timeout"), { code: "57014" });
      const lacks = lacking.get(record)?.[columns];
      if (lacks === null) throw Object.assign(new Error("right sibling's left-link doesn't match"), { code: "XX002" });
      if (lacks instanceof Error) throw lacks;
      const places = placesOf(record, columns.split(", ")).slice(0, -(lacks ?? 0) || undefined);
      const isAmongEmpty = text.includes("IS NULL");
      const after = [...isAmongEmpty ? [null] : [], ...values.slice(1)] as Place;
      const part = places.filter((place) => (place[0] === null) === isAmongEmpty && (after.at(-1) == null || isBehind(place, after))).slice(0, length);
      // As PostgreSQL does, it names the file with the page.
      if (pages.readEntries && part.some((place) => unreadableEntries.get(record)?.includes(Number(place.at(-1))) === true)) {
        throw Object.assign(new Error(`invalid page in block 1 of relation "base/1/${ofFirst ? "bpmn_platform.work_audit_outbox" : "bpmn_platform.audit_work_events"}"`), { code: "XX001" });
      }
      return answers("count", [{ counted: String(part.filter((place) => Number(place.at(-1)) <= (values[0] as number)).length), last: part.length === length ? part.at(-1)! : null }]);
    }
    const refuse = () => { refusals += 1; throw Object.assign(new Error("invalid page in block 1"), { code: "XX001" }); };
    // A statement about one record alone names the rows that it reads, and a page is read from an index. Any other names a range or its entries.
    const readsRows = /AS stored\b/u.test(text);
    const readsIndex = /AS (?:own_head|own_count)\b/u.test(text);
    const reaches = (ordinal: number) => {
      if (readsRows || readsIndex || text.includes("AS page")) return false;
      if (text.includes("WHERE ordinal = ANY ($1::bigint[])")) return (values[0] as readonly number[]).includes(ordinal);
      const [from, to] = (/AS found\b/u.test(text) && text.includes("WITH places") ? values.slice(1) : values) as readonly [number, number];
      return ordinal >= from && ordinal <= to;
    };
    // To estimate how many entries a range holds that ends in the last fiftieth of them, PostgreSQL 18 reads the last one, whatever the range
    // (`ineq_histogram_selectivity`, seen on 2027-01-01). It does so only for a bound that it knows while it plans, as a parameter by itself is.
    const bounds = [...text.matchAll(/ordinal (?:[<>]=?|BETWEEN) \$(\d+)(?:::bigint)?(?: AND \$(\d+)(?:::bigint)?)?/gu)].flatMap(([, ...places]) => places.flatMap((place) => place === undefined ? [] : [values[Number(place) - 1] as number]));
    const isLastReadToPlan = (asked: Stored) => {
      const last = Math.max(...bounds) > 0 ? sorted(asked.keys()).at(-1)! : 0;
      return bounds.some((bound) => bound > last * 0.98) && unreadableEntries.get(asked)?.includes(last) === true;
    };
    for (const asked of [...ofFirst ? [first] : [], ...ofSecond ? [second] : []]) {
      if (isLastReadToPlan(asked) || unreadable.has(asked) || unreadableEntries.get(asked)?.some(reaches) === true) refuse();
    }
    const stored = (kind: string, rows: readonly PostgresqlRow[]) =>
      rows.some(({ ordinal }) => unreadableEntries.get(record)?.includes(Number(ordinal)) === true) ? refuse() : answers(kind, rows);
    if (text.includes(`ordinal BETWEEN ${boundSql("$1")} AND ${boundSql("$2")}`) && !/AS found\b/u.test(text)) {
      const [from, to] = values as readonly [number, number];
      return stored("portion", rowsOf(record, sorted(record.keys()).filter((ordinal) => ordinal >= from && ordinal <= to)));
    }
    if (readsIndex) {
      const { count, last, sum } = totalsOf(record);
      const ownHead = text.includes("source_head") ? heads.first : heads.second;
      const sumOfDeleted = [...deleted].reduce((all, ordinal) => all + ordinal, 0);
      return answers(text.includes("own_count") ? "count" : "head", [{ own_head: String(ownHead), own_count: String(Number(count) + deleted.size), last, sum: String(Number(sum) + sumOfDeleted), has_deleted: deleted.size > 0 }]);
    }
    if (text.includes("IS NOT JSON OBJECT")) {
      // Only the looks for an actor are asked here: behind the places, the beginning of an event and the member that names its actor.
      const [from, to, beginning, member] = values as readonly [number, number, string, string];
      const isUnjudged = (ordinal: number) => {
        const stored = textOf(record, ordinal);
        return stored === undefined ? text.includes("generate_series") && !deleted.has(ordinal) : !stored.endsWith("}") || !stored.startsWith(beginning) || !stored.includes(member);
      };
      return answers("unjudged", Array.from({ length: to - from + 1 }, (_, index) => from + index).filter(isUnjudged).map((ordinal) => ({ found: String(ordinal) })));
    }
    if (/AS found\b/u.test(text)) {
      const isOfEntries = text.includes("LIMIT");
      const [from, last] = (isOfEntries ? values.slice(1) : values) as readonly [number, number];
      const differing = Array.from({ length: last - from + 1 }, (_, index) => from + index).filter((ordinal) => (textOf(first, ordinal) === undefined && !deleted.has(ordinal)) || (textOf(first, ordinal) !== undefined && deleted.has(ordinal)) || textOf(first, ordinal) !== textOf(second, ordinal) || timesIn(first, ordinal) + timesIn(second, ordinal) > 2);
      const blockOf = (ordinal: number) => Math.floor(ordinal / 1_024) + 1;
      const found = isOfEntries ? differing.filter((ordinal) => (values[0] as readonly number[]).includes(blockOf(ordinal))) : [...new Set(differing.map(blockOf))];
      return answers("search", found.map((place) => ({ found: String(place) })));
    }
    /** Whether a row has the values that the statement compares two of its columns with. */
    const isSelected = (row: PostgresqlRow) => [...text.matchAll(/(actor_id|hosting_process_instance_id) = \$(\d+)/gu)]
      .every(([, column, place]) => Buffer.from(values[Number(place) - 1] as string | Uint8Array).equals(row[column!] as Uint8Array));
    if (text.includes("AS page")) {
      const [from, to] = values as readonly [number, number];
      const rows = sorted(record.keys()).filter((ordinal) => ordinal >= from && ordinal <= to && isSelected(record.get(ordinal)!))
        .flatMap((ordinal) => Array.from({ length: text.includes("GROUP BY") ? 1 : timesIn(record, ordinal) }, () => ordinal));
      const page = (text.includes("DESC") ? rows.toReversed() : rows).slice(0, values.at(-1) as number).map((ordinal) => ({ ordinal: String(ordinal) }));
      if (ofSecond && page.some(({ ordinal }) => pages.ofSelection.includes(Number(ordinal)))) refuse();
      return pages.readEntries ? stored("shown", page) : answers("shown", page);
    }
    const direction = text.includes("DESC") ? -1 : 1;
    if (text.includes("WHERE ordinal = ANY ($1::bigint[])") && /AS stored\b/u.test(text)) {
      return stored("suspects", rowsOf(record, values[0] as readonly number[]));
    }
    if (/AS stored\b/u.test(text)) {
      const [from, to, but, actor] = values as readonly [number, number, readonly number[], string];
      const bound = (operator: "<" | ">") => values.find((_, index) => text.includes(`ordinal ${operator} ${boundSql(`$${String(index + 1)}`)}`)) as number | undefined;
      const begins = (ordinal: number) => ordinal < (bound("<") ?? Infinity) && ordinal > (bound(">") ?? 0);
      const rows = sorted(record.keys()).filter((ordinal) => ordinal >= from && ordinal <= to && begins(ordinal) && !but.includes(ordinal) && textOf(record, ordinal)!.includes(actor));
      return stored("record", (direction === 1 ? rows : rows.toReversed()).slice(0, values.at(-1) as number).map((ordinal) => record.get(ordinal)!));
    }
    asked = values[0] as readonly number[];
    return answers("entries", rowsOf(record, values[0] as readonly number[]).map((row) => ({ ...row, selected: isSelected(row) })));
  };
  const told: HistoryCompleteness[] = [];
  const repository = new PostgresqlAuditRepository(
    { query } as unknown as PostgresqlRuntime, { limitMs: 20, intervalMs: 5 }, (completeness) => { told.push(completeness); });
  const answered = query;
  const service = new AuditSearchService(repository);
  return {
    records: { first, second }, heads,
    /** Removes the entries from both records and marks them, as the deletion of their instances does. */
    remove: (...ordinals: readonly number[]) => { for (const ordinal of ordinals) { first.delete(ordinal); second.delete(ordinal); deleted.add(ordinal); known = known.filter(([other]) => other !== ordinal); } },
    marked: deleted, unreadable, unreadableEntries, pages, twice, lacking, late, ends, following, told,
    unusable, counts,
    /** The lengths of the parts since this was asked last. */
    parts: () => {
      const asked = parts;
      parts = [];
      return asked;
    },
    sent: () => statements,
    refusals: () => refusals,
    passDays: () => { isLate = true; },
    asked: () => asked,
    known: () => named("damaged", "missing"),
    /** One attempt of the daily check, with what it stored; `leftMs` is the time that it has. */
    check: async (leftMs = 10_000) => {
      const session = { query, transaction: async <Result>(run: (own: Readonly<{ query: typeof query }>) => Promise<Result>) => await run({ query }) } as unknown as PostgresqlRuntime;
      const { apply, damage } = await new ActionHistoryCheck(session).step(Buffer.from("work"), { deadlineEpochMs: Date.now() + leftMs, signal: new AbortController().signal });
      await apply(session);
      return { isOver: check!.through_ordinal === null, entries: check!.result_entries, damaged: check!.result_damaged, missing: check!.result_missing, isCompared: check!.result_compared, uncountedTables: JSON.parse(String(check!.result_uncounted_tables ?? "null")), indexLosses: JSON.parse(String(check!.result_index_losses ?? "[]")) as unknown, isTold: damage !== null };
    },
    look: async ({ afterOrdinal, ...query }: Readonly<{ order?: "newestFirst"; afterOrdinal?: number }> = {}, signal?: AbortSignal) => {
      statements = [];
      // As the service writes it, which refuses any other.
      const cursor = afterOrdinal === undefined ? {} : { cursor: `v1.${Buffer.from(`${query.order === undefined ? "" : `${query.order}:`}${afterOrdinal}`).toString("base64url")}` };
      return await service.search({ actorId: "actor", limit: 50, ...query, ...cursor }, signal);
    },
    /** Entries of the history without a filter, as only an operator's is read. */
    page: async (query: Readonly<{ order?: "newestFirst"; afterOrdinal?: number; limit: number }>) =>
      await new PostgresqlHistoryReader({ query: answered } as unknown as PostgresqlRuntime, workStream, { limitMs: 20, intervalMs: 5 }, () => undefined).read({ filters: [], isSelfOnly: false, ...query }, undefined),
    lookAtInstance: async (id: string) => await repository.snapshotHostingProcessInstance(id, { maxEvents: 50, maxStoredBytes: 100_000 }),
  };
}

type Place = readonly (string | null)[];

const hexOf = new WeakMap<Uint8Array, string>();

/** The entries of an index on `columns` in its order, each with the values that it holds there: the empty ones are its last. */
function placesOf(record: Stored, columns: readonly string[]): readonly Place[] {
  return [...record.values()].map((row) => columns.map((column) => {
    const value = row[column] ?? null;
    if (!(value instanceof Uint8Array)) return value === null ? null : String(value);
    const hex = hexOf.get(value) ?? Buffer.from(value).toString("hex");
    hexOf.set(value, hex);
    return hex;
  })).toSorted((one, other) => isBehind(one, other) ? 1 : -1);
}

/** Whether `place` stands behind `other` in an index that ends with the number of the entry. */
function isBehind(place: Place, other: Place): boolean {
  const differs = place.findIndex((value, index) => value !== other[index]);
  if (differs === -1) return false;
  const [value, against] = [place[differs]!, other[differs]!];
  if (value === null || against === null) return value === null;
  return differs === place.length - 1 ? Number(value) > Number(against) : value > against;
}

/** Gives the entry another text, or takes it away. */
export function damage(record: Stored, ordinal: number, text: string | null): void {
  if (text === null) record.delete(ordinal);
  else record.set(ordinal, { ...record.get(ordinal)!, event_json: text });
}
