import { setTimeout as pause } from "node:timers/promises";

import { DiagnosedFailure, FailureDiagnosis, HistoryComparison, HistoryMarkKind } from "@bpmn-lean/platform-contracts";
import type { HistoryCompleteness } from "@bpmn-lean/platform-contracts";
import { tookTooLong } from "@bpmn-lean/platform-postgresql-runtime";
import type { PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { historyDisagrees, historyTookTooLong } from "./audit-contracts.js";
import { contradictsFiltersSql, contradictsHostingSql, selectsByFiltersSql, selectsByHosting, selectsFirstRecordSql } from "./audit-filter.js";
import { copyOfRow, damageOf, judgedEntry, mergedEntries, namesItsProcess, readableCopy, selectedEntry, withDeleted } from "./history-entry.js";
import type { HistoryCopy, HistoryDamageReport, HistoryEntry, HistoryReading, HistorySelection, HostedEvent } from "./history-entry.js";
import { differingOrdinals } from "./postgresql-audit-differences.js";
import { PostgresqlAuditRecord } from "./postgresql-audit-record.js";
import type { RecordReading } from "./postgresql-audit-record.js";
import { boundSql, decodeAuditInteger, equalAuditBytes, numberedParameters, requireAuditOrdinal, rowsByOrdinal } from "./postgresql-audit-values.js";
import { readKnownDamage } from "./postgresql-history-damage.js";
import type { HistoryName } from "./postgresql-history-damage.js";
import { incompleteIndexes } from "./postgresql-history-indexes.js";
import { deletedAmong, undeletedNumbers } from "./postgresql-history-marks.js";
import { isRefusedThroughout, isUnreadableRecord, readableParts, refusedNumbers, upToRefusals } from "./postgresql-history-parts.js";
import type { LookEnd } from "./postgresql-history-parts.js";

/** One stream: where its producer stores the events, where they are delivered to, and how its reads fail. */
export type PostgresqlAuditTables = Readonly<{
  name: string;
  history: HistoryName;
  source: string;
  sourceHead: string;
  sink: string;
  sinkHead: string;
  /** The sink's column for what the source calls `action_outcome`. */
  outcomeColumn: "action_outcome" | "outcome";
  /** What a read returns of an event beside its ordinal. */
  columnsSql: string;
  unavailable: (cause?: unknown) => Error;
}>;

export type PostgresqlAuditStream<Event, Row extends PostgresqlRow> = PostgresqlAuditTables & Readonly<{
  /** Throws for a text that is no event. */
  decodeEvent: (value: unknown) => Event;
  /** What the source stores of an event beside its text. */
  identityOf: (event: Event) => Readonly<{ eventId: string; actionId: string; outcome: string }>;
  /** Throws for a row of the sink that is damaged, or of which a column disagrees with its event. */
  decodeRow: (row: Row) => Readonly<{ event: Event }>;
}>;

/** How long a read waits for the delivery of what was stored before it began, and how often it looks. */
export type AuditDeliveryWait = Readonly<{ limitMs: number; intervalMs: number }>;

/**
 * The recovery Worker looks for undelivered events every 250 ms and repeats a failed delivery after a second, so this outlasts
 * one that fails at once. An event whose Worker died waits for its lease of 30 s, and no read does.
 */
export const defaultAuditDeliveryWait: AuditDeliveryWait = { limitMs: 2_000, intervalMs: 100 };

/**
 * How many of the newest entries each look compares, by their number. All others are left to the daily check, so that a look costs the same
 * however long the history is.
 */
const newestLength = 10_000;

/**
 * Reads one stream. Every look compares the newest entries of source and sink, whomever they concern, and reads from both each entry that it
 * shows or, as far as its page reaches, that the daily check found damaged. Each of these that differs is marked in its place. What else the
 * check found is counted as it was then. What was damaged among the older ones since shows only where a page leads to it, so the answer says up
 * to where and when that was done.
 *
 * No connection is held between two statements. No entry ever changes, but one can be deleted with its ended instance between two of them, and then its
 * number has a mark from the same moment on. So the marks are asked last of an entry that neither record had.
 *
 * What the recovery Worker has not copied after the wait is shown from the source. Where the newest entries differ beyond single ones, and exactly
 * one of the two records holds every entry up to its own head, that one is shown alone. Where both do, nobody decides, and the look is
 * refused, unless the shorter is exactly the beginning of the longer, which is then shown.
 */
export class PostgresqlHistoryReader<Event extends HostedEvent, Row extends PostgresqlRow> {
  readonly #database: Pick<PostgresqlRuntime, "query">;
  readonly #stream: PostgresqlAuditStream<Event, Row>;
  readonly #wait: AuditDeliveryWait;
  readonly #reportDamage: HistoryDamageReport;
  readonly #first: PostgresqlAuditRecord<Event>;
  readonly #second: PostgresqlAuditRecord<Event>;
  /** What was last told of the whole history, and of which entries. */
  #told: Readonly<{ state: string; ordinals: ReadonlySet<number> }> = { state: soundState, ordinals: new Set() };

  constructor(database: Pick<PostgresqlRuntime, "query">, stream: PostgresqlAuditStream<Event, Row>, wait: AuditDeliveryWait, reportDamage: HistoryDamageReport) {
    this.#database = database;
    this.#stream = stream;
    this.#wait = wait;
    this.#reportDamage = reportDamage;
    const { name, source, sourceHead, sink, sinkHead, columnsSql, decodeRow } = stream;
    this.#first = new PostgresqlAuditRecord(database, {
      name: `${name} source`, history: stream.history, table: source, headTable: sourceHead, columnsSql: `${sourceColumnsSql}, hosting_process_instance_id`,
      copyOf: (row) => sourceCopy(stream, row as SourceRow), contradictsSql: contradictsHostingSql, processOf: (row) => row.hosting_process_instance_id,
    });
    this.#second = new PostgresqlAuditRecord(database, {
      name: `${name} sink`, history: stream.history, table: sink, headTable: sinkHead, columnsSql, copyOf: (row) => readableCopy(() => decodeRow(row as Row).event),
      contradictsSql: (filters, parameter) => contradictsFiltersSql(filters, parameter, "strpos"), processOf: () => null,
    });
  }

  /** `signal` ends the wait for the delivery and the search, and no statement. */
  async read(selection: HistorySelection, signal: AbortSignal | undefined): Promise<HistoryReading<Event>> {
    const endsAtMs = performance.now() + lookLimitMs;
    const goesOn = () => {
      if (signal?.aborted === true) throw this.#stream.unavailable(signal.reason);
    };
    const narrowsOn = () => {
      goesOn();
      if (performance.now() >= endsAtMs) throw this.#stream.unavailable(historyTookTooLong(new Error(`the ${this.#stream.name} has more damaged places than a look has time to tell apart`)));
    };
    try {
      return await this.#comparedOrAlone(selection, signal, { goesOn, narrowsOn });
    } catch (error: unknown) {
      throw tookTooLong(error) ? this.#stream.unavailable(historyTookTooLong(error)) : error;
    }
  }

  async #comparedOrAlone(selection: HistorySelection, signal: AbortSignal | undefined, end: LookEnd): Promise<HistoryReading<Event>> {
    try {
      return await this.#compared(selection, signal, end);
    } catch (error: unknown) {
      const alone = isUnreadableRecord(error) || isLeftToOneRecord(error) ? await this.#alone(selection, end.goesOn) : null;
      if (alone !== null) return alone;
      throw isUnreadableRecord(error) ? this.#stream.unavailable(historyDisagrees(error)) : error;
    }
  }

  async #compared(selection: HistorySelection, signal: AbortSignal | undefined, end: LookEnd): Promise<HistoryReading<Event>> {
    const { heads, throughHead } = await this.#delivered(signal);
    // Where the source lost its last entries with its head, they stand in the sink alone and belong to the history all the same.
    const copied = heads.sink > heads.source ? heads.sink : Math.min(heads.sink, throughHead);
    const waiting = await this.#first.entriesBehind(selection, copied, throughHead, end);
    if (waiting === null) throw this.#disagrees("holds too many damaged entries that are not copied yet");
    const newestFrom = Math.max(1, copied - newestLength + 1);
    const differing = await differingOrdinals(this.#database, this.#stream, selection.filters, newestFrom, copied, end);
    if (differing === null) throw this.#disagrees("has two records that differ in too many entries");
    // Among the newest too, since the check judges each entry, and what both records hold alike and damaged does not differ.
    const known = await readKnownDamage(this.#database, this.#stream.history, copied);
    const { shown, refusedBySource, refusedBySink } = await this.#shown(selection, copied, end);
    const [pageFrom, pageTo] = stretchOf(selection, shown, copied);
    const asked = inOrder([...[...known.damaged, ...known.missing].filter((ordinal) => ordinal >= newestFrom || (ordinal >= pageFrom && ordinal <= pageTo)), ...differing, ...shown, ...refusedBySource, ...refusedBySink]);
    const judged = await this.#entries(selection, asked, { refusedBySource, refusedBySink }, end);
    const isAsked = new Set(asked);
    const [otherDamaged, otherMissing] = [known.damaged, known.missing].map((ordinals) => ordinals.filter((ordinal) => !isAsked.has(ordinal))) as [number[], number[]];
    const { damaged, missing } = damageOf([...judged.map(({ entry }) => entry), ...waiting.notWhole]);
    const lacking = incompleteIndexes(this.#stream.history, known.indexLosses, selection.filters);
    const completeness = {
      comparison: HistoryComparison.Compared, damaged: damaged + otherDamaged.length, missing: missing + otherMissing.length, notCopied: Math.max(0, throughHead - copied) - waiting.notWhole.length,
      ...(lacking === 0 ? {} : { incompleteIndexes: lacking }),
      ...(newestFrom === 1 ? {} : { older: { newestCompared: newestLength, upTo: newestFrom - 1, lastCheck: known.lastCheck } }),
    };
    const isSound = ({ kind }: HistoryEntry<Event>) => kind === "whole" || kind === HistoryMarkKind.Deleted;
    const soundNow = new Set(judged.flatMap(({ entry }) => isSound(entry) ? [entry.ordinal] : []));
    this.#tell(completeness, [...[...judged.map(({ entry }) => entry), ...waiting.notWhole].flatMap((entry) => isSound(entry) ? [] : [entry.ordinal]), ...otherDamaged, ...otherMissing],
      (ordinal) => ordinal < newestFrom && !soundNow.has(ordinal));
    const waits = waiting.entries.map((entry): HistoryEntry<Event> => entry.kind === "whole" ? { ...entry, kind: HistoryMarkKind.NotCopied } : entry);
    // One that was deleted since it was chosen keeps its place: a page that is one short would seem to be the last.
    const isChosen = new Set(shown);
    const entries = judged.flatMap(({ entry, isSelectedByColumns }) => entry.kind === HistoryMarkKind.Deleted && !isChosen.has(entry.ordinal) ? [] : selectedEntry(entry, selection, isSelectedByColumns) ?? []);
    return toldDeleted(mergedEntries(waits, entries, selection), selection, Math.max(copied, throughHead), known.hasDeleted, completeness);
  }

  /** The heads once everything is copied that was stored when the first of these statements ran, or after the wait; `throughHead` is how far that goes. */
  async #delivered(signal: AbortSignal | undefined): Promise<Readonly<{ heads: Heads; throughHead: number }>> {
    const endsAtMs = performance.now() + this.#wait.limitMs;
    let heads = await this.#heads();
    const throughHead = heads.source;
    while (heads.sink < throughHead) {
      const leftMs = endsAtMs - performance.now();
      if (leftMs <= 0) break;
      if (!await pausedFor(Math.min(leftMs, this.#wait.intervalMs), signal)) throw this.#stream.unavailable(signal?.reason);
      heads = await this.#heads();
    }
    return { heads, throughHead };
  }

  async #heads(): Promise<Heads> {
    let heads: Heads | null;
    try {
      heads = await readHeads(this.#database, this.#stream);
    } catch (error: unknown) {
      throw error instanceof TypeError ? this.#stream.unavailable(historyDisagrees(error)) : error;
    }
    if (heads === null) throw this.#disagrees("has a record without a head, or one that goes on behind it");
    return heads;
  }

  /**
   * The entries of the page, of those up to `through`. Without a filter they are all numbers of a
   * range but the deleted ones, so that one in neither record shows as missing. Those of an instance are looked up in both records, so that one which a record lost
   * is found in the other. All other filters know the columns of the sink alone. The refused ones are entries of the page that the database cannot
   * read, of which only the other record may tell whether they belong there.
   */
  async #shown(selection: HistorySelection, through: number, end: LookEnd): Promise<PageNumbers & Refused> {
    const { filters, order, afterOrdinal, limit } = selection;
    if (filters.length === 0) {
      const isDescending = order === "newestFirst";
      const [first, last] = isDescending ? [1, Math.min(through, (afterOrdinal ?? through + 1) - 1)] : [(afterOrdinal ?? 0) + 1, through];
      return { shown: await undeletedNumbers(this.#database, this.#stream.history, { first, last, isDescending, limit }), refusedBySource: [], refusedBySink: [] };
    }
    const { source, sink } = this.#stream;
    const bySink = await this.#selected(sink, (parameter) => selectsByFiltersSql(filters, parameter), selection, through, end);
    const bySource = await this.#selected(source, (parameter) => selectsFirstRecordSql(filters, parameter), selection, through, end);
    return { shown: [...bySink.shown, ...bySource.shown], refusedBySource: bySource.refused, refusedBySink: bySink.refused };
  }

  /** The first entries of a page that `table` selects by what `selects` gives; none where that is null. */
  async #selected(
    table: string, selects: (parameter: ReturnType<typeof numberedParameters>) => string | null, { order, afterOrdinal, limit }: HistorySelection, through: number,
    end: LookEnd,
  ): Promise<PageNumbers & Readonly<{ refused: readonly number[] }>> {
    const isDescending = order === "newestFirst";
    const [shown, refused]: [number[], number[]] = [[], []];
    const read = async (from: number, to: number): Promise<readonly number[]> => {
      const values: unknown[] = [from, to];
      const parameter = numberedParameters(values);
      const selected = selects(parameter);
      if (selected === null) return [];
      // The order names the table, because the text of an ordinal goes by the same name.
      const { rows } = await this.#database.query<PostgresqlRow>({
        text: `SELECT ordinal::text AS ordinal FROM ${table} AS page WHERE ${selected} AND ordinal >= ${boundSql("$1")} AND ordinal <= ${boundSql("$2")}
          GROUP BY page.ordinal ORDER BY page.ordinal ${isDescending ? "DESC" : "ASC"} LIMIT ${parameter(limit, "limit")}::bigint`,
        values,
      });
      return rows.map((row) => requireAuditOrdinal(row.ordinal, `ordinal of the ${this.#stream.name}`));
    };
    const [first, last] = isDescending ? [1, Math.min(through, (afterOrdinal ?? through + 1) - 1)] : [(afterOrdinal ?? 0) + 1, through];
    for await (const part of readableParts(first, last, { mayNarrow: upToRefusals(narrowingRefusals, end.narrowsOn), isDescending }, read)) {
      if (part.isRead) shown.push(...part.found);
      else refused.push(...refusedNumbers(part, 1));
      if (shown.length >= limit) break;
    }
    return { shown: shown.slice(0, limit), refused };
  }

  /** What the one record shows that can be used; null where none can, or both can and contradict each other. */
  async #alone(selection: HistorySelection, goesOn: () => void): Promise<HistoryReading<Event> | null> {
    // One after the other: a second failure beside one that is thrown already would end the whole process.
    const first = await readOr(null, this.#first.alone(selection));
    goesOn();
    const second = await readOr(null, this.#second.alone(selection));
    goesOn();
    const usable = first === null || second === null ? first ?? second : await this.#longer(first, second, goesOn);
    if (usable === null) return null;
    const { damaged, missing } = damageOf(usable.notWhole);
    const firstHead = usable === first ? usable.head : first?.head ?? await readOr(null, this.#first.head()) ?? 0;
    const completeness = { comparison: HistoryComparison.OneRecordUsable, damaged, missing, notCopied: Math.max(0, firstHead - usable.head) };
    this.#tell(completeness, usable.notWhole.map(({ ordinal }) => ordinal), () => false);
    return toldDeleted(usable.entries, selection, usable.head, usable.hasDeleted, completeness);
  }

  /** The longer of two whole records if the other is exactly its beginning, as one is that was put back alone from an older backup. Otherwise null. */
  async #longer<Record extends Readonly<{ head: number }>>(first: Record, second: Record, goesOn: () => void): Promise<Record | null> {
    if (first.head === second.head) return null;
    const [shorter, longer] = first.head < second.head ? [first, second] : [second, first];
    return (await readOr(null, differingOrdinals(this.#database, this.#stream, [], 1, shorter.head, { goesOn, narrowsOn: goesOn })))?.length === 0 ? longer : null;
  }

  /** Tells of a state of the history that is new, and of damaged entries that were not told. Of those `isKept` names the ones that this look says nothing about. */
  #tell(completeness: HistoryCompleteness, damaged: readonly number[], isKept: (ordinal: number) => boolean): void {
    const { state: before, ordinals: told } = this.#told;
    const state = JSON.stringify([completeness.comparison, completeness.notCopied > 0]);
    this.#told = { state, ordinals: new Set([...[...told].filter(isKept), ...damaged]) };
    if ((state !== before && state !== soundState) || damaged.some((ordinal) => !told.has(ordinal))) this.#reportDamage(completeness);
  }

  #disagrees(how: string): Error {
    return this.#stream.unavailable(historyDisagrees(new TypeError(`the ${this.#stream.name} ${how}`)));
  }

  /** What both records say together of `ordinals`, of which each can have been deleted since it was chosen. What the database cannot read counts as a damaged copy, so that the other record shows it. */
  async #entries(
    { filters }: HistorySelection, ordinals: readonly number[], { refusedBySource, refusedBySink }: Refused, end: LookEnd,
  ): Promise<readonly Readonly<{ entry: HistoryEntry<Event>; isSelectedByColumns: boolean }>[]> {
    const { source, sink, columnsSql, decodeRow } = this.#stream;
    const copiesOf = async <Read extends PostgresqlRow & Readonly<{ ordinal: unknown }>>(text: string, selected: readonly unknown[], refusedBefore: readonly number[]): Promise<ReadonlyMap<number, Read | null>> => {
      const rows: Read[] = [];
      const refused: number[] = [];
      const mayNarrow = upToRefusals(narrowingRefusals, end.narrowsOn);
      const readOf = (asked: readonly number[]) => async (from: number, to: number) => (await this.#database.query<Read>({ text, values: [asked.slice(from, to + 1), ...selected] })).rows;
      const readAll = async (asked: readonly number[]) => {
        // Of more refusals than that the rest counts as refused too, which marks a whole entry rather than that nobody sees anything.
        for await (const part of readableParts(0, asked.length - 1, { mayNarrow }, readOf(asked))) {
          if (part.isRead) rows.push(...part.found);
          else refused.push(...asked.slice(part.from, part.to + 1));
        }
      };
      const isRefusedBefore = new Set(refusedBefore);
      await readAll(ordinals.filter((ordinal) => !isRefusedBefore.has(ordinal)));
      // The selection asked for each of these alone already. Asking again for all would double the time of a look beside a long stretch of lost
      // entries, so a few tell whether it is the entries that cannot be read, or the index of the selection.
      if (refusedBefore.length > 0) {
        if (await isRefusedThroughout(0, refusedBefore.length - 1, readOf(refusedBefore))) refused.push(...refusedBefore);
        else await readAll(refusedBefore);
      }
      return new Map([...rowsByOrdinal(rows, `ordinal of the ${this.#stream.name}`), ...refused.map((ordinal) => [ordinal, null] as const)]);
    };
    const sourceOf = await copiesOf<SourceRow & Readonly<{ hosting_process_instance_id: unknown }>>(
      `SELECT ordinal::text AS ordinal, ${sourceColumnsSql}, hosting_process_instance_id FROM ${source} WHERE ordinal = ANY ($1::bigint[])`, [], refusedBySource);
    const values: unknown[] = [ordinals];
    const isSelected = selectsByFiltersSql(filters, numberedParameters(values));
    const sinkOf = await copiesOf<Row & Readonly<{ ordinal: unknown; selected: unknown }>>(
      `SELECT ordinal::text AS ordinal, ${columnsSql}, COALESCE(${isSelected}, false) AS selected FROM ${sink} WHERE ordinal = ANY ($1::bigint[])`, values.slice(1), refusedBySink);
    const lacking = ordinals.filter((ordinal) => (sourceOf.get(ordinal) === undefined || sinkOf.get(ordinal) === undefined) && sourceOf.get(ordinal) !== null && sinkOf.get(ordinal) !== null);
    const deleted = await deletedAmong(this.#database, this.#stream.history, lacking, [source, sink]);
    return ordinals.toSorted((left, right) => left - right).map((ordinal) => {
      if (deleted.has(ordinal)) return { entry: { ordinal, kind: HistoryMarkKind.Deleted, count: 1 }, isSelectedByColumns: false };
      const [first, second] = [sourceOf.get(ordinal), sinkOf.get(ordinal)];
      const entry = judgedEntry(ordinal, copyOfRow(first, (row) => sourceCopy(this.#stream, row)), copyOfRow(second, (row) => readableCopy(() => decodeRow(row).event)));
      const process = first?.hosting_process_instance_id;
      if (entry.kind !== "whole" || namesItsProcess(process, entry.event)) return { entry, isSelectedByColumns: second?.selected === true };
      // Selected by the sink and its event, or by the outbox, whose column says something else.
      const { event } = entry;
      return {
        entry: { ordinal, kind: HistoryMarkKind.InDoubt, versions: [event] },
        isSelectedByColumns: process instanceof Uint8Array && selectsByHosting(filters, JSON.stringify(event), process),
      };
    });
  }
}

/** `entries` with what was deleted among them, where the selection leaves out nothing else. The first deletion of all can come after the look asked for any. */
function toldDeleted<Event>(
  entries: readonly HistoryEntry<Event>[], selection: HistorySelection, through: number, hadDeleted: boolean, completeness: HistoryCompleteness,
): HistoryReading<Event> {
  const told = selection.filters.length === 0 ? withDeleted(entries, selection, through) : entries;
  const hasDeleted = hadDeleted || told.some(({ kind }) => kind === HistoryMarkKind.Deleted);
  return { entries: told, completeness: { ...completeness, ...(hasDeleted ? { hasDeleted } : {}) } };
}

/** What the source holds of an event, null where its text is none or its columns say otherwise. */
export function sourceCopy<Event, Row extends PostgresqlRow>(stream: PostgresqlAuditStream<Event, Row>, row: SourceRow): HistoryCopy<Event> {
  return readableCopy(() => {
    const event = stream.decodeEvent(JSON.parse(String(row.event_json)));
    const { eventId, actionId, outcome } = stream.identityOf(event);
    if (
      JSON.stringify(event) !== row.event_json || outcome !== row.action_outcome ||
      !equalAuditBytes(row.event_id, Buffer.from(eventId)) || !equalAuditBytes(row.action_id, Buffer.from(actionId))
    ) throw new TypeError("the columns of the source disagree with the event");
    return event;
  });
}

/**
 * How many refusals a look takes to select a page in one record, and as many again to read a record's entries of it, among them the neighbours of
 * all that the comparison could not read. A stretch of lost entries takes about one for each of them and two statements, and one damaged page of a
 * table about 60. So a page of one person can take some 12,000 statements at worst, and one of an instance, selected in both records, 16,000, if
 * the look has the time.
 */
const narrowingRefusals = 2_000;

/**
 * How long after its begin a look still finds out which entries the database cannot read. The server answers in its place after 30 seconds, and the
 * other record alone took up to 5.1 of them with a million entries (hosted, 2027-01-01).
 */
const lookLimitMs = 20_000;

/** The numbers of the entries that a page shows. */
type PageNumbers = Readonly<{ shown: readonly number[] }>;

/** Those of which the database refused to say whether the page shows them, each asked for alone. */
type Refused = Readonly<{ refusedBySource: readonly number[]; refusedBySink: readonly number[] }>;

export const sourceColumnsSql = "event_id, action_id, action_outcome, event_json";
const soundState = JSON.stringify([HistoryComparison.Compared, false]);

/** `read`, or `instead` where the database cannot read what is stored, or what it read is of no use. */
async function readOr<Value>(instead: Value, read: Promise<Value>): Promise<Value> {
  try {
    return await read;
  } catch (error: unknown) {
    if (isUnreadableRecord(error) || error instanceof TypeError) return instead;
    throw error;
  }
}

/** Whether a look at both records ended so that one of them alone may still be shown: they stand at odds, or it had no time left. */
function isLeftToOneRecord(error: unknown): boolean {
  return error instanceof Error && error.cause instanceof DiagnosedFailure
    && (error.cause.diagnosis === FailureDiagnosis.ActionHistoryDisagrees || error.cause.diagnosis === FailureDiagnosis.ActionHistoryTooLong);
}

/**
 * The first and last number between which the page of `selection` lies if `shown` are the numbers that it selects up to `through`. A page that
 * they do not fill goes on to the end. Nobody may be able to say whose an entry in between is that is damaged or gone, so it belongs there too.
 */
function stretchOf({ order, afterOrdinal, limit }: HistorySelection, shown: readonly number[], through: number): readonly [first: number, last: number] {
  const numbers = inOrder(shown);
  return order === "newestFirst"
    ? [numbers.at(-limit) ?? 1, Math.min(through, (afterOrdinal ?? through + 1) - 1)]
    : [(afterOrdinal ?? 0) + 1, numbers.at(limit - 1) ?? through];
}

function inOrder(ordinals: readonly number[]): readonly number[] {
  return [...new Set(ordinals)].toSorted((left, right) => left - right);
}

export type SourceRow = PostgresqlRow & Readonly<{ ordinal: unknown; event_id: unknown; action_id: unknown; action_outcome: unknown; event_json: unknown }>;

/** The hashes of one stored event, for a sum over many. `contentHashesSql` of source and sink are equal exactly where their contents are. */
export function contentHashesSql(outcomeColumn: string): Readonly<{ events: string; identities: string }> {
  return {
    events: 'hashtextextended(event_json COLLATE "C", ordinal)',
    identities: `hashtextextended((encode(event_id, 'hex') || ' ' || encode(action_id, 'hex') || ' ' || ${outcomeColumn}) COLLATE "C", ordinal)`,
  };
}

type Heads = Readonly<{ source: number; sink: number }>;

/** Null where a record has no head of use, or holds an entry behind its head. An entry and the head that counts it are stored in one transaction. None is looked for but behind the head, so the key alone tells, however many there are and whether or not the last one can be read. */
export async function readHeads(database: Pick<PostgresqlRuntime, "query">, { name, source, sourceHead, sink, sinkHead }: PostgresqlAuditTables): Promise<Heads | null> {
  const { rows: [row] } = await database.query<PostgresqlRow>({ text: `
    SELECT source_head.head::text AS source_head, sink_head.head::text AS sink_head,
      (SELECT ordinal FROM ${source} WHERE ordinal > source_head.head ORDER BY ordinal LIMIT 1) IS NOT NULL
        OR (SELECT ordinal FROM ${sink} WHERE ordinal > sink_head.head ORDER BY ordinal LIMIT 1) IS NOT NULL AS exceeds
    FROM ${sourceHead} AS source_head CROSS JOIN ${sinkHead} AS sink_head
    WHERE source_head.singleton = true AND sink_head.singleton = true
  ` });
  return row === undefined || row.exceeds !== false ? null
    : { source: decodeAuditInteger(row.source_head, `${name} source head`), sink: decodeAuditInteger(row.sink_head, `${name} sink head`) };
}

/** Whether the time passed; `signal` ends it. */
async function pausedFor(ms: number, signal: AbortSignal | undefined): Promise<boolean> {
  try {
    await pause(ms, undefined, signal === undefined ? {} : { signal });
    return true;
  } catch (error: unknown) {
    if (signal?.aborted === true) return false;
    throw error;
  }
}
