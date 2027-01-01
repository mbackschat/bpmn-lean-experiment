/** The statements of the shared mode's history answered from two lists, for tests without a database. */
import { createHash } from "node:crypto";

import { ActionHistoryCheck, AuditSearchService, PostgresqlAuditRepository } from "@bpmn-lean/platform-audit";
import type { HistoryCompleteness, WorkAuditEvent } from "@bpmn-lean/platform-contracts";
import type { PostgresqlQuery, PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { workItem } from "./audit-repository-contract.ts";
import { workRows } from "./stored-audit-rows.ts";

export type Stored = Map<number, PostgresqlRow>;

export const event = (ordinal: number): WorkAuditEvent => workItem(ordinal).event;

/** A delivered history of `head` entries, its looks for the actor of all of them, and the kinds of statement that the last look sent. */
export function history(head: number) {
  const second: Stored = new Map(workRows(head).map((row) => [Number(row.ordinal), row]));
  const first: Stored = new Map([...second].map(([ordinal, { event_id, action_id, action_outcome, event_json }]) =>
    [ordinal, { ordinal: String(ordinal), event_id, action_id, action_outcome, event_json, hosting_process_instance_id: Buffer.from(event(ordinal).hostingProcessInstanceId) }]));
  const heads = { first: head, second: head };
  /** The records that the database refuses to read. */
  const unreadable = new Set<Stored>();
  /** The one entry of a record that it cannot read. It refuses each statement that reads this entry, and counts the entries without it, in the index. */
  const unreadableEntries = new Map<Stored, number>();
  /** The kinds of statement that take too long. */
  const late = new Set<string>();
  /** What happens once, right behind the first answer to a statement of this kind. */
  const following = new Map<string, () => void>();
  /** What a look waits for before its first statement is answered. */
  const held: Promise<unknown>[] = [];
  let statements: string[] = [];
  /** What the daily check stored, by the column. */
  let check: PostgresqlRow | undefined;
  /** The numbers that it stored of damaged and missing entries. */
  let known: readonly number[] = [];
  const answers = (kind: string, rows: readonly PostgresqlRow[]) => {
    statements.push(kind);
    if (late.has(kind)) throw new Error("Query read timeout");
    const follows = following.get(kind);
    following.delete(kind);
    follows?.();
    return { rows, rowCount: rows.length };
  };
  const textOf = (record: Stored, ordinal: number) => record.get(ordinal)?.event_json as string | undefined;
  const sorted = (ordinals: Iterable<number>) => [...ordinals].toSorted((one, other) => one - other);
  const totalsOf = (record: Stored, but: readonly number[] = []) => {
    const left = sorted(record.keys()).filter((ordinal) => !but.includes(ordinal));
    return { count: String(left.length), first: left.length === 0 ? null : String(left[0]), last: left.length === 0 ? null : String(left.at(-1)), sum: left.length === 0 ? null : String(left.reduce((sum, ordinal) => sum + ordinal, 0)) };
  };
  const query = async ({ text, values = [] }: PostgresqlQuery) => {
    await held.shift();
    if (text.includes("DELETE FROM bpmn_platform.action_history_damage")) {
      const [, after, through] = values as readonly [string, number, number | null];
      known = known.filter((ordinal) => ordinal <= after || (through !== null && ordinal > through));
      return answers("forget", []);
    }
    if (text.includes("INSERT INTO bpmn_platform.action_history_damage")) {
      known = sorted([...known, ...values[1] as readonly number[]]);
      return answers("remember", []);
    }
    if (text.includes("bpmn_platform.action_history_checks")) {
      if (text.includes("INSERT")) check = Object.fromEntries([...text.matchAll(/(\w+) = EXCLUDED/gu)].map(([, column], index) => [column!, values[index + 1] ?? null]));
      return answers("check", [{ ...check, now_epoch_ms: "1" }]);
    }
    if (text.includes("AS exceeds")) {
      const exceeds = [...first.keys()].some((ordinal) => ordinal > heads.first) || [...second.keys()].some((ordinal) => ordinal > heads.second);
      return answers("heads", [{ source_head: String(heads.first), sink_head: String(heads.second), exceeds }]);
    }
    const [ofFirst, ofSecond] = ["bpmn_platform.work_audit_outbox", "bpmn_platform.audit_work_events"].map((table) => text.includes(table));
    const record = ofFirst ? first : second;
    const refuse = () => { throw Object.assign(new Error("invalid page in block 1"), { code: "XX001" }); };
    // A statement about one record alone names the rows that it reads, and any other reads every row.
    const readsRows = /AS stored\b/u.test(text);
    const readsIndex = /AS (?:own_head|own_count|goes_on)\b/u.test(text);
    for (const asked of [...ofFirst ? [first] : [], ...ofSecond ? [second] : []]) {
      if (unreadable.has(asked) || (unreadableEntries.has(asked) && !readsRows && !readsIndex)) refuse();
    }
    const stored = (kind: string, rows: readonly PostgresqlRow[]) =>
      rows.some(({ ordinal }) => Number(ordinal) === unreadableEntries.get(record)) ? refuse() : answers(kind, rows);
    if (text.includes("ordinal BETWEEN $1::bigint AND $2::bigint") && !/AS found\b/u.test(text)) {
      const [from, to] = values as readonly [number, number];
      return stored("portion", sorted(record.keys()).filter((ordinal) => ordinal >= from && ordinal <= to).map((ordinal) => record.get(ordinal)!));
    }
    if (text.includes("AS goes_on")) {
      return answers("end", [{ goes_on: [...record.keys()].some((ordinal) => ordinal > (record === first ? heads.first : heads.second)) }]);
    }
    if (readsIndex) {
      const { count, ...totals } = totalsOf(record);
      const ownHead = text.includes("source_head") ? heads.first : heads.second;
      return answers(text.includes("own_count") ? "count" : "head", [{ own_head: String(ownHead), own_count: count, ...totals }]);
    }
    if (text.includes("IS NOT JSON OBJECT")) {
      // Only the looks for an actor are asked here: behind the places, the beginning of an event and the member that names its actor.
      const [from, to, beginning, member] = values as readonly [number, number, string, string];
      const isUnjudged = (ordinal: number) => {
        const stored = textOf(record, ordinal);
        return stored === undefined ? text.includes("generate_series") : !stored.endsWith("}") || !stored.startsWith(beginning) || !stored.includes(member);
      };
      return answers("unjudged", Array.from({ length: to - from + 1 }, (_, index) => from + index).filter(isUnjudged).map((ordinal) => ({ found: String(ordinal) })));
    }
    if (/AS found\b/u.test(text)) {
      const last = Math.min(heads.first, values[1] as number);
      const differing = Array.from({ length: text.includes("LIMIT") ? values[2] as number : last }, (_, index) => index + 1)
        .filter((ordinal) => textOf(first, ordinal) === undefined || textOf(first, ordinal) !== textOf(second, ordinal));
      return answers("search", text.includes("LIMIT") ? differing.map((ordinal) => ({ found: String(ordinal) })) : differing.length > 0 || heads.second > heads.first ? [{ found: "1" }] : []);
    }
    const direction = text.includes("DESC") ? -1 : 1;
    if (text.includes("WHERE ordinal = ANY ($1::bigint[])") && /AS stored\b/u.test(text)) {
      return stored("suspects", (values[0] as readonly number[]).flatMap((ordinal) => record.has(ordinal) ? [record.get(ordinal)!] : []));
    }
    if (/AS stored\b/u.test(text)) {
      const [from, to, but, actor] = values as readonly [number, number, readonly number[], string];
      const rows = sorted(record.keys()).filter((ordinal) => ordinal >= from && ordinal <= to && !but.includes(ordinal) && textOf(record, ordinal)!.includes(actor));
      return stored("record", (direction === 1 ? rows : rows.toReversed()).slice(0, values.at(-1) as number).map((ordinal) => record.get(ordinal)!));
    }
    if (!text.includes("WITH heads")) {
      return answers("entries", (values[0] as readonly number[]).flatMap((ordinal) => record.has(ordinal) ? [{ ...record.get(ordinal)!, selected: true }] : []));
    }
    const through = values[0] as number | null ?? heads.first;
    const isBounded = text.includes("OR ordinal > (SELECT greatest(source_head, sink_head)");
    const but = text.includes("<> ALL ($2") ? (values[1] as readonly number[]).filter((ordinal) => !isBounded || ordinal <= Math.max(heads.first, heads.second)) : [];
    const isCovered = heads.second >= through;
    const side = (name: string, { count, first: from, last, sum }: ReturnType<typeof totalsOf>) =>
      ({ [`${name}_count`]: count, [`${name}_first`]: from, [`${name}_last`]: last, [`${name}_sum`]: sum });
    const asked = isCovered ? sorted(second.keys()).filter((ordinal) => !but.includes(ordinal) && ordinal <= through) : [];
    if (direction === -1) asked.reverse();
    asked.splice(values.at(-1) as number);
    const compared = sorted(new Set([...first.keys(), ...second.keys()])).filter((ordinal) => ordinal <= heads.second && !but.includes(ordinal));
    const status = {
      source_head: String(heads.first), sink_head: String(heads.second), filter_contradicted: false,
      ...side("source", totalsOf(isCovered ? first : new Map(), but)), ...side("sink", totalsOf(isCovered ? second : new Map(), but)),
      exact_coverage: !isCovered || compared.every((ordinal) => textOf(first, ordinal) === textOf(second, ordinal)),
      page_ordinals: createHash("sha256").update(JSON.stringify(asked)).digest("hex"),
    };
    return answers("page", asked.length === 0 ? [{ ...status, ordinal: null }] : asked.map((ordinal) => ({ ...status, ...second.get(ordinal)! })));
  };
  const told: HistoryCompleteness[] = [];
  const repository = new PostgresqlAuditRepository(
    { query } as unknown as PostgresqlRuntime, { limitMs: 20, intervalMs: 5 }, (completeness) => { told.push(completeness); });
  const service = new AuditSearchService(repository);
  return {
    records: { first, second }, heads, unreadable, unreadableEntries, late, following, held, told,
    sent: () => statements,
    known: () => known,
    /** One attempt of the daily check, with what it stored; `leftMs` is the time that it has. */
    check: async (leftMs = 10_000) => {
      const session = { query } as unknown as PostgresqlRuntime;
      const { apply, damage } = await new ActionHistoryCheck(session).step(Buffer.from("work"), { deadlineEpochMs: Date.now() + leftMs, signal: new AbortController().signal });
      await apply(session);
      return { isOver: check!.through_ordinal === null, entries: check!.result_entries, damaged: check!.result_damaged, missing: check!.result_missing, isCompared: check!.result_compared, isTold: damage !== null };
    },
    look: async (query: Readonly<{ order?: "newestFirst" }> = {}, signal?: AbortSignal) => {
      statements = [];
      return await service.search({ actorId: "actor", limit: 50, ...query }, signal);
    },
    lookAtInstance: async (id: string) => await repository.snapshotHostingProcessInstance(id, { maxEvents: 50, maxStoredBytes: 100_000 }),
  };
}

/** Gives the entry another text, or takes it away. */
export function damage(record: Stored, ordinal: number, text: string | null): void {
  if (text === null) record.delete(ordinal);
  else record.set(ordinal, { ...record.get(ordinal)!, event_json: text });
}
