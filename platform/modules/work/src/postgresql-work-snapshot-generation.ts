import type { UnreadCause } from "@bpmn-lean/platform-contracts";
import type {
  PostgresqlRow,
  PostgresqlRuntime,
  PostgresqlSession,
} from "@bpmn-lean/platform-postgresql-runtime";
import { columnKey, isUnsettledItemSql, noRecoveryCandidates, RecoveryCandidatePager } from "@bpmn-lean/platform-recovery-runtime";
import type { RecoveryCandidatePage, SnapshotTables } from "@bpmn-lean/platform-recovery-runtime";

import { WorkRepositoryIntegrityError } from "./work-contracts.js";
import {
  numeric,
} from "./postgresql-work-values.js";
import {
  requireNonnegativeSafeInteger,
  requirePositiveSafeInteger,
} from "./work-repository-values.js";

const maximumCandidateLimit = 1_000;

/** How long an instance may leave its question unanswered before the list goes on without it, so that a short absence marks nothing. */
export const unansweredTasksGraceMs = 10_000;

/** The tables of the Work list, whose replaced generations the shared clean-up deletes. */
export const workSnapshotTables: SnapshotTables = {
  control: "bpmn_platform.work_snapshot_control",
  generations: "bpmn_platform.work_snapshot_generations",
  items: "bpmn_platform.work_snapshot_generation_items",
  contents: "bpmn_platform.work_snapshot_tasks",
};

/** So many population ordinals are looked through in one step at most, so that one over closed instances alone stays short. */
const maximumPassedOrdinals = 50_000;

/** Owns bounded Work snapshot generation creation, materialization, and pointer swaps. */
export class PostgresqlWorkSnapshotGeneration {
  readonly #pager = new RecoveryCandidatePager();

  constructor(private readonly runtime: PostgresqlRuntime) {}

  async listCandidateKeys(
    limitValue: number,
    maxAgeMsValue: number,
  ): Promise<RecoveryCandidatePage> {
    const limit = requireCandidateLimit(limitValue);
    const maxAgeMs = requireMaximumAge(maxAgeMsValue);
    return await this.runtime.transaction(async (session) => {
      const control = await lockControl(session);
      let generation = control.buildingGeneration;
      if (generation === null) {
        const shouldBuild = await requiresGeneration(
          session,
          control.completedGeneration,
          control.populationHead,
          maxAgeMs,
        );
        if (shouldBuild) {
          generation = await createGeneration(session, control);
        }
      }
      if (generation === null && control.completedGeneration === null) return noRecoveryCandidates;
      if (generation !== null) {
        await coverPopulation(session, generation, control.populationHead);
        await materializeNextBatch(session, generation, limit);
        await markUnsettled(session, generation);
        await settleUnanswered(session, generation);
        await completeWorkSnapshotGenerationIfReady(session, generation);
      }
      return await this.#pager.page(session, {
        family: "work.snapshot",
        text: `
          SELECT item.process_instance_id AS candidate_key
          FROM bpmn_platform.work_snapshot_control AS control
          JOIN bpmn_platform.work_snapshot_generation_items AS item
            ON item.generation = COALESCE(control.building_generation, control.completed_generation)
          WHERE control.singleton = true
            AND item.state <> 'succeeded'
            AND item.observed_at IS NULL
        `,
        key: columnKey("candidate_key"),
      }, limit);
    });
  }
}

/**
 * Notes that the engine gave no reading of an instance, from the first time on. The item stays a candidate, and silence
 * replaces nothing the engine told of the instance before: that it does not know the instance, or in the last complete
 * generation an answer that cannot be read. A mark of an attempt that settled nothing is replaced, because this one came as
 * far as the engine. A question may outlast its generation: into a replaced one nothing is written, because the clean-up
 * deletes it, and the next question notes the silence in the generation in use.
 */
export async function recordUnansweredWorkSnapshotItem(
  session: PostgresqlSession,
  generation: number,
  populationOrdinal: number,
  cause: typeof UnreadCause.Unanswered | typeof UnreadCause.Unknown,
): Promise<void> {
  await session.query({
    text: `
      UPDATE bpmn_platform.work_snapshot_generation_items AS item
      SET unread_cause = CASE WHEN $3::text = 'unanswered' AND (unread_cause = 'unknown' OR (unread_cause = 'unreadable' AND EXISTS (
            SELECT 1 FROM bpmn_platform.work_snapshot_control AS control
            JOIN bpmn_platform.work_snapshot_generation_items AS told
              ON told.generation = control.completed_generation AND told.population_ordinal = item.population_ordinal
            WHERE control.singleton = true AND told.unread_cause = 'unreadable' AND told.observed_at IS NOT NULL
          ))) THEN unread_cause ELSE $3::text END,
          unread_since_at = COALESCE(unread_since_at, clock_timestamp())
      WHERE generation = $1 AND population_ordinal = $2 AND state <> 'succeeded' AND observed_at IS NULL
        AND generation = (
          SELECT COALESCE(building_generation, completed_generation) FROM bpmn_platform.work_snapshot_control WHERE singleton = true
        )
    `,
    values: [generation, populationOrdinal, cause],
  });
}

/** Completes and swaps one fully materialized generation in the caller transaction. */
export async function completeWorkSnapshotGenerationIfReady(
  session: PostgresqlSession,
  generation: number,
): Promise<boolean> {
  const result = await session.query<PostgresqlRow & Readonly<{
    state: unknown;
    target_population_head: unknown;
    materialized_through: unknown;
    succeeded_count: unknown;
  }>>({
    text: `
      SELECT state, target_population_head, materialized_through, succeeded_count
      FROM bpmn_platform.work_snapshot_generations
      WHERE generation = $1
      FOR UPDATE
    `,
    values: [generation],
  });
  const row = result.rows[0];
  if (row === undefined) throw new PostgresqlWorkSnapshotStoredValueError();
  if (row.state === "completed") return false;
  if (row.state !== "building") throw new PostgresqlWorkSnapshotStoredValueError();
  const target = safeCount(row.target_population_head, "target population head");
  const materialized = safeCount(row.materialized_through, "materialized through");
  const succeeded = safeCount(row.succeeded_count, "succeeded count");
  if (materialized !== target || succeeded !== target) return false;

  const completed = await session.query({
    text: `
      UPDATE bpmn_platform.work_snapshot_generations AS generation
      SET state = 'completed',
          completed_at = clock_timestamp(),
          observed_after_at = (
            SELECT min(item.observed_at)
            FROM bpmn_platform.work_snapshot_generation_items AS item
            WHERE item.generation = generation.generation
              AND item.observed_at IS NOT NULL
          )
      WHERE generation.generation = $1
        AND generation.state = 'building'
        AND generation.materialized_through = generation.target_population_head
        AND generation.succeeded_count = generation.target_population_head
    `,
    values: [generation],
  });
  if (completed.rowCount !== 1) throw new PostgresqlWorkSnapshotStoredValueError();
  const swapped = await session.query({
    text: `
      UPDATE bpmn_platform.work_snapshot_control
      SET building_generation = NULL,
          completed_generation = $1
      WHERE singleton = true
        AND building_generation = $1
    `,
    values: [generation],
  });
  if (swapped.rowCount !== 1) throw new PostgresqlWorkSnapshotStoredValueError();
  return true;
}

export class PostgresqlWorkSnapshotStoredValueError extends Error {
  constructor(options?: ErrorOptions) {
    super("stored Work snapshot generation value is invalid", options);
    this.name = "PostgresqlWorkSnapshotStoredValueError";
  }
}

type SnapshotControl = Readonly<{
  populationHead: number;
  nextGeneration: number;
  buildingGeneration: number | null;
  completedGeneration: number | null;
}>;

async function lockControl(session: PostgresqlSession): Promise<SnapshotControl> {
  const result = await session.query<PostgresqlRow & Readonly<{
    population_head: unknown;
    next_generation: unknown;
    building_generation: unknown;
    completed_generation: unknown;
  }>>({
    text: `
      SELECT population_head, next_generation, building_generation, completed_generation
      FROM bpmn_platform.work_snapshot_control
      WHERE singleton = true
      FOR UPDATE
    `,
  });
  const row = result.rows[0];
  if (row === undefined || result.rows.length !== 1) {
    throw new PostgresqlWorkSnapshotStoredValueError();
  }
  return {
    populationHead: safeCount(row.population_head, "population head"),
    nextGeneration: positiveCount(row.next_generation, "next generation"),
    buildingGeneration: nullablePositive(row.building_generation, "building generation"),
    completedGeneration: nullablePositive(row.completed_generation, "completed generation"),
  };
}

async function requiresGeneration(
  session: PostgresqlSession,
  completedGeneration: number | null,
  populationHead: number,
  maxAgeMs: number,
): Promise<boolean> {
  if (completedGeneration === null) return true;
  const result = await session.query<PostgresqlRow & Readonly<{
    state: unknown;
    target_population_head: unknown;
    expired: unknown;
  }>>({
    text: `
      SELECT
        state,
        target_population_head,
        CASE
          WHEN observed_after_at IS NULL THEN false
          ELSE clock_timestamp() - observed_after_at > ($2::bigint * interval '1 millisecond')
        END AS expired
      FROM bpmn_platform.work_snapshot_generations
      WHERE generation = $1
    `,
    values: [completedGeneration, maxAgeMs],
  });
  const row = result.rows[0];
  if (row === undefined || row.state !== "completed" || typeof row.expired !== "boolean") {
    throw new PostgresqlWorkSnapshotStoredValueError();
  }
  return safeCount(row.target_population_head, "completed target") !== populationHead ||
    row.expired;
}

async function createGeneration(
  session: PostgresqlSession,
  control: SnapshotControl,
): Promise<number> {
  if (control.nextGeneration >= Number.MAX_SAFE_INTEGER) {
    throw new WorkRepositoryIntegrityError("Work snapshot generation space is exhausted");
  }
  await session.query({
    text: `
      INSERT INTO bpmn_platform.work_snapshot_generations (
        generation, target_population_head, materialized_through,
        succeeded_count, state, completed_at, observed_after_at
      ) VALUES ($1, $2, 0, 0, 'building', NULL, NULL)
    `,
    values: [control.nextGeneration, control.populationHead],
  });
  const changed = await session.query({
    text: `
      UPDATE bpmn_platform.work_snapshot_control
      SET next_generation = $2,
          building_generation = $1
      WHERE singleton = true
        AND next_generation = $1
        AND building_generation IS NULL
    `,
    values: [control.nextGeneration, control.nextGeneration + 1],
  });
  if (changed.rowCount !== 1) throw new PostgresqlWorkSnapshotStoredValueError();
  return control.nextGeneration;
}

/**
 * Lets a generation for which the engine has answered nothing take in the instances started since. One whose instances are
 * all silent could otherwise never complete, because no later instance could give the answer it waits for. The first answer
 * fixes the target, so that starts which come as fast as they are read cannot keep a generation open.
 */
async function coverPopulation(session: PostgresqlSession, generation: number, populationHead: number): Promise<void> {
  await session.query({
    text: `
      UPDATE bpmn_platform.work_snapshot_generations
      SET target_population_head = $2
      WHERE generation = $1 AND state = 'building' AND target_population_head < $2
        AND NOT EXISTS (
          SELECT 1 FROM bpmn_platform.work_snapshot_generation_items AS answered
          WHERE answered.generation = $1 AND answered.observed_at IS NOT NULL
        )
    `,
    values: [generation, populationHead],
  });
}

/**
 * Marks as unreadable, from now on, what an attempt could not settle and left without a mark: stored rows that are damaged, a
 * write that fails, or an instance on which one Worker after another ends. Whatever keeps an instance from being read, the
 * round goes on without it after the grace.
 */
async function markUnsettled(session: PostgresqlSession, generation: number): Promise<void> {
  await session.query({
    text: `
      UPDATE bpmn_platform.work_snapshot_generation_items AS item
      SET unread_cause = 'unreadable', unread_since_at = clock_timestamp()
      WHERE item.generation = $1 AND item.state = 'pending' AND item.unread_since_at IS NULL
        AND ${isUnsettledItemSql("work.snapshot", "item.process_instance_id")}
    `,
    values: [generation],
  });
}

/**
 * Settles as unread what the engine has left unanswered for the grace, once nothing else is open and the engine answered
 * for some instance of this generation. An engine that answers for nobody settles nothing: the generation stays open, and
 * the last complete one is served until it is too old. A mark taken over from the generation before is no answer.
 */
async function settleUnanswered(session: PostgresqlSession, generation: number): Promise<void> {
  const settled = await session.query({
    text: `
      UPDATE bpmn_platform.work_snapshot_generation_items
      SET state = 'unread'
      WHERE generation = $1 AND state = 'pending'
        AND EXISTS (
          SELECT 1 FROM bpmn_platform.work_snapshot_generations AS header
          WHERE header.generation = $1 AND header.materialized_through = header.target_population_head
        )
        AND EXISTS (
          SELECT 1 FROM bpmn_platform.work_snapshot_generation_items AS answered
          WHERE answered.generation = $1 AND answered.observed_at IS NOT NULL
        )
        AND NOT EXISTS (
          SELECT 1 FROM bpmn_platform.work_snapshot_generation_items AS waiting
          WHERE waiting.generation = $1 AND waiting.state = 'pending' AND (waiting.unread_since_at IS NULL
            OR clock_timestamp() - waiting.unread_since_at <= ($2::bigint * interval '1 millisecond'))
        )
    `,
    values: [generation, unansweredTasksGraceMs],
  });
  if (settled.rowCount === 0) return;
  const counted = await session.query({
    text: `
      UPDATE bpmn_platform.work_snapshot_generations
      SET succeeded_count = succeeded_count + $2
      WHERE generation = $1 AND state = 'building'
    `,
    values: [generation, settled.rowCount],
  });
  if (counted.rowCount !== 1) throw new PostgresqlWorkSnapshotStoredValueError();
}

/**
 * Gives the next open instances an item, which begins as pending with the mark its instance has in the last complete
 * generation. An instance known as closed gets none: it is counted as passed over, by a condition of its own, and what was
 * written and passed over must fill the ordinals of the step exactly. So an instance is never left out unnoticed, and a
 * generation costs what is open and not what ever ran.
 */
async function materializeNextBatch(
  session: PostgresqlSession,
  generation: number,
  limit: number,
): Promise<void> {
  const header = await session.query<PostgresqlRow & Readonly<{
    state: unknown;
    target_population_head: unknown;
    materialized_through: unknown;
  }>>({
    text: `
      SELECT state, target_population_head, materialized_through
      FROM bpmn_platform.work_snapshot_generations
      WHERE generation = $1
      FOR UPDATE
    `,
    values: [generation],
  });
  const row = header.rows[0];
  if (row === undefined || row.state !== "building") {
    throw new PostgresqlWorkSnapshotStoredValueError();
  }
  const target = safeCount(row.target_population_head, "target population head");
  const through = safeCount(row.materialized_through, "materialized through");
  if (through >= target) return;

  const step = await session.query<PostgresqlRow>({
    text: `
      WITH open_registrations AS MATERIALIZED (
        SELECT process.*, earlier.unread_cause, earlier.unread_since_at
        FROM bpmn_platform.work_processes AS process
        LEFT JOIN bpmn_platform.work_snapshot_generation_items AS earlier
          ON earlier.population_ordinal = process.population_ordinal AND earlier.generation = (
            SELECT completed_generation FROM bpmn_platform.work_snapshot_control WHERE singleton = true
          )
        WHERE process.observation IN ('active', 'indeterminate')
          AND process.population_ordinal > $2::bigint
          AND process.population_ordinal <= $3::bigint
        ORDER BY process.population_ordinal ASC
        LIMIT $4::bigint
      ), reached AS MATERIALIZED (
        SELECT CASE WHEN count(*) = $4::bigint THEN max(population_ordinal) ELSE $3::bigint END AS through
        FROM open_registrations
      ), inserted AS (
        INSERT INTO bpmn_platform.work_snapshot_generation_items (
          generation, population_ordinal, process_instance_id,
          expected_public_instance_json, expected_work_locator,
          expected_observation, state, observed_at,
          unread_cause, unread_since_at
        )
        SELECT
          $1::bigint, population_ordinal, process_instance_id,
          public_instance_json, work_locator,
          observation, 'pending', NULL,
          unread_cause, unread_since_at
        FROM open_registrations
        RETURNING population_ordinal
      )
      SELECT
        reached.through,
        (SELECT count(*) FROM inserted) AS inserted_count,
        (
          SELECT count(*) FROM bpmn_platform.work_processes AS process
          WHERE process.observation = 'closed'
            AND process.population_ordinal > $2::bigint
            AND process.population_ordinal <= reached.through
        ) AS closed_count
      FROM reached
    `,
    values: [generation, through, Math.min(target, through + maximumPassedOrdinals), limit],
  });
  const passed = step.rows[0];
  if (passed === undefined) throw new PostgresqlWorkSnapshotStoredValueError();
  const nextThrough = positiveCount(passed.through, "materialized through");
  const closedCount = safeCount(passed.closed_count, "closed count");
  if (nextThrough <= through || safeCount(passed.inserted_count, "inserted count") + closedCount !== nextThrough - through) {
    throw new PostgresqlWorkSnapshotStoredValueError();
  }
  const changed = await session.query({
    text: `
      UPDATE bpmn_platform.work_snapshot_generations
      SET materialized_through = $2, succeeded_count = succeeded_count + $3, closed_count = closed_count + $3
      WHERE generation = $1 AND state = 'building' AND materialized_through = $4
    `,
    values: [generation, nextThrough, closedCount, through],
  });
  if (changed.rowCount !== 1) throw new PostgresqlWorkSnapshotStoredValueError();
}

function safeCount(value: unknown, label: string): number {
  try {
    return requireNonnegativeSafeInteger(numeric(value), label);
  } catch (error: unknown) {
    throw new PostgresqlWorkSnapshotStoredValueError({ cause: error });
  }
}

function positiveCount(value: unknown, label: string): number {
  try {
    return requirePositiveSafeInteger(numeric(value), label);
  } catch (error: unknown) {
    throw new PostgresqlWorkSnapshotStoredValueError({ cause: error });
  }
}

function nullablePositive(value: unknown, label: string): number | null {
  return value === null ? null : positiveCount(value, label);
}

export function requireCandidateLimit(value: number): number {
  if (!Number.isSafeInteger(value) || value < 1 || value > maximumCandidateLimit) {
    throw new TypeError(
      `Work snapshot candidate limit must be a positive safe integer at most ${maximumCandidateLimit}`,
    );
  }
  return value;
}

export function requireMaximumAge(value: number): number {
  if (!Number.isSafeInteger(value) || value < 1) {
    throw new TypeError("Work snapshot maximum age must be a positive safe integer");
  }
  return value;
}
