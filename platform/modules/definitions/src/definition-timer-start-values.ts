/** A timer's row as both stores keep it. Only the process identifier and the truth values have another form in each. */
import {
  StartByHandState, TimerStartEngineLack, TimerStartSetter, TimerStartState, UndecodableValueError, decodeTimerLastStart, decodeTimerStartReason, decodeTimerStartSchedule, decodeTimerStartWish, decodeTimerStartsNotMade, parseStoredJson,
} from "@bpmn-lean/platform-contracts";
import type { DefinitionTimer } from "@bpmn-lean/platform-engine-gateway";

import { ConfirmedProcessInstanceState } from "./confirmed-process-instance-contracts.js";
import type { StoredTimerStart, TimerStartMark } from "./definition-timer-start-contracts.js";
import { needsAttention } from "./definition-timer-start-rules.js";

type Row = Readonly<Record<string, unknown>>;

/** The columns after the key, in the order of `timerStartSqlValues`. */
export const timerStartSqlColumnNames = [
  "start_event_id", "schedule_json", "wanted", "revision", "set_by", "set_by_actor", "set_from_version", "set_at_epoch_ms", "confirmed", "begins_held",
  "engine_state", "engine_timer_json", "next_due_epoch_ms", "read_at_epoch_ms", "engine_lacks", "needs_attention", "writes",
] as const;

export const timerStartSqlColumns = String(timerStartSqlColumnNames);

export function timerStartSqlValues<Truth>(timer: StoredTimerStart, truth: (value: boolean) => Truth): readonly (string | number | null | Truth)[] {
  const { engine } = timer;
  return [
    timer.startEventId, timer.schedule === null ? null : JSON.stringify(timer.schedule), timer.wanted, timer.revision, timer.setBy, timer.actorId, timer.fromVersion,
    timer.setAtEpochMs, truth(timer.confirmed), truth(timer.beginsHeld), engine?.state ?? null, engine === null ? null : JSON.stringify(engine),
    engine === null || engine.nextDueAt === null ? null : Date.parse(engine.nextDueAt), timer.readAtEpochMs, timer.engineLacks, truth(needsAttention(timer)), timer.writes,
  ];
}

export function decodeTimerStart(row: Row, processId: string): StoredTimerStart {
  const engine = row.engine_timer_json === null ? null : decodeEngineTimer(parsed(row, "engine_timer_json"));
  if ((engine?.state ?? null) !== row.engine_state) throw invalid("engine_state");
  const setBy = Object.values(TimerStartSetter).find((setter) => setter === row.set_by);
  if (setBy === undefined) throw invalid("set_by");
  const actorId = row.set_by_actor === null ? null : text(row, "set_by_actor");
  if ((actorId !== null) !== (setBy === TimerStartSetter.Operator)) throw invalid("set_by_actor");
  const engineLacks = row.engine_lacks === null ? null : Object.values(TimerStartEngineLack).find((one) => one === row.engine_lacks);
  if (engineLacks === undefined) throw invalid("engine_lacks");
  const fromVersion = row.set_from_version === null ? null : integer(row, "set_from_version", 1);
  if (setBy !== TimerStartSetter.Engine && (fromVersion !== null) !== (setBy === TimerStartSetter.Inherited)) throw invalid("set_from_version");
  return {
    reference: { processId, version: integer(row, "version", 1) },
    startEventId: text(row, "start_event_id"),
    schedule: row.schedule_json === null ? null : decodeTimerStartSchedule(parsed(row, "schedule_json"), "schedule_json"),
    wanted: decodeTimerStartWish(row.wanted, "wanted"),
    revision: integer(row, "revision", 1),
    setBy, actorId, fromVersion,
    setAtEpochMs: integer(row, "set_at_epoch_ms", 0),
    confirmed: truth(row, "confirmed"),
    beginsHeld: truth(row, "begins_held"),
    engine,
    readAtEpochMs: row.read_at_epoch_ms === null ? null : integer(row, "read_at_epoch_ms", 0),
    engineLacks,
    marks: row.marks_json === null ? [] : decodeMarks(parsed(row, "marks_json")),
    startByHand: row.start_by_hand_json === null ? null : decodeStartByHand(parsed(row, "start_by_hand_json")),
    writes: integer(row, "writes", 1),
  };
}

function decodeMarks(value: unknown): readonly TimerStartMark[] {
  if (!Array.isArray(value)) throw invalid("marks_json");
  return value.map((entry: unknown) => {
    if (typeof entry !== "object" || entry === null) throw invalid("marks_json");
    const mark = entry as Row;
    return { ...decodeTimerStartReason(entry, "marks_json"), count: integer(mark, "count", 1), actorId: text(mark, "actorId"), atEpochMs: integer(mark, "atEpochMs", 0) };
  });
}

/** Of a start by hand that is confirmed or can still be; the stores leave out every other one. */
function decodeStartByHand(value: unknown): StoredTimerStart["startByHand"] {
  if (typeof value !== "object" || value === null) throw invalid("start_by_hand_json");
  const start = value as Row;
  return {
    state: start.state === ConfirmedProcessInstanceState.Confirmed ? StartByHandState.Started : StartByHandState.Requested,
    processInstanceId: text(start, "processInstanceId"), actorId: text(start, "actorId"), atEpochMs: integer(start, "atEpochMs", 0),
  };
}

function decodeEngineTimer(value: unknown): DefinitionTimer {
  if (typeof value !== "object" || value === null) throw invalid("engine_timer_json");
  const { state, revision, nextDueAt, startingDueAt, lastStart, notMade, stoppedBy } = value as Row;
  const known = Object.values(TimerStartState).find((one) => one === state);
  if (known === undefined || typeof revision !== "number" || !Number.isSafeInteger(revision) || revision < 0 || !isInstantOrNull(nextDueAt) ||
      !isInstantOrNull(startingDueAt) || stoppedBy !== null && typeof stoppedBy !== "string") throw invalid("engine_timer_json");
  return {
    state: known, revision, nextDueAt, startingDueAt, stoppedBy,
    lastStart: lastStart === null ? null : decodeTimerLastStart(lastStart, "engine_timer_json.lastStart"),
    notMade: decodeTimerStartsNotMade(notMade, "engine_timer_json.notMade"),
  };
}

function isInstantOrNull(value: unknown): value is string | null {
  return value === null || typeof value === "string" && Number.isFinite(Date.parse(value));
}

function parsed(row: Row, field: string): unknown {
  return parseStoredJson(row[field], `${field} of a stored timer`);
}

function text(row: Row, field: string): string {
  const value = row[field];
  if (typeof value !== "string" || value.length === 0) throw invalid(field);
  return value;
}

/** PostgreSQL's driver gives a bigint as its decimal text. */
function integer(row: Row, field: string, least: number): number {
  const value = typeof row[field] === "string" ? Number(row[field]) : row[field];
  if (typeof value !== "number" || !Number.isSafeInteger(value) || value < least) throw invalid(field);
  return value;
}

function truth(row: Row, field: string): boolean {
  const value = row[field];
  if (value === true || value === 1) return true;
  if (value === false || value === 0) return false;
  throw invalid(field);
}

function invalid(field: string): UndecodableValueError {
  return new UndecodableValueError(`a stored timer of a definition version has invalid ${field}`);
}
