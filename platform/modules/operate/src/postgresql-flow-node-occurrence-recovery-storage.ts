import type { FlowNodeOccurrenceBatch } from "@bpmn-lean/platform-contracts";
import type {
  PostgresqlSession,
} from "@bpmn-lean/platform-postgresql-runtime";

import { businessKeysOf, storePostgresqlBusinessKeys } from "./business-keys.js";
import {
  canonicalBatchText,
  canonicalOccurrenceText,
  createEmptyFlowNodeOccurrenceProjection,
  FlowNodeOccurrenceIntegrityError,
  FlowNodeOccurrenceProjectionStatus,
  isFinalWith,
  occurrenceIdentityFromRegistration,
  occurrenceIdentityText,
} from "./flow-node-occurrence-projection.js";
import type {
  FlowNodeOccurrenceAddition,
  FlowNodeOccurrenceHead,
  ProjectedFlowNodeOccurrence,
} from "./flow-node-occurrence-projection.js";
import {
  encodePostgresqlText,
  admitsOccurrences,
  readStoredContribution,
  readStoredOccurrenceHead,
  sameOccurrenceHead,
} from "./flow-node-occurrence-storage.js";
import type { StoredOccurrenceEnd } from "./flow-node-occurrence-storage.js";
import type { ExecutionPublicationHead } from "./execution-publication-contracts.js";
import type { OperateProcessRegistration } from "./incident-contracts.js";
import { lockProjectedInstance, readStoredExecutionHead, sameRegistration } from "./execution-publication-storage.js";
import { PostgresqlOperateRecoveryFailureCode, PostgresqlOperateRecoveryFailureEvidence, PostgresqlOperateRecoveryFenceError, refused } from "./postgresql-operate-recovery-step.js";
import { settleStepContribution } from "./postgresql-step-statistics.js";
import { carriedContribution, countsAt, stepCountsAfter } from "./step-contribution.js";
import type { CountedSteps } from "./step-contribution.js";

/** What an occurrence step was prepared from: the ends of both histories, the execution's admitting the occurrences. */
export type PreparedOccurrences = StoredOccurrenceEnd & Readonly<{ execution: ExecutionPublicationHead }>;

/**
 * Applies what one prepared page added, under the caller's lease transaction. Nothing else but a mark writes occurrences. The
 * execution may have gone on meanwhile: that adds to the batches the page was judged against and changes none of them. Where the
 * page is further than the prepared execution, its steps are whole as of the time at which that was `seen`, not as of now.
 */
export async function applyPreparedFlowNodeOccurrences(
  session: PostgresqlSession,
  prepared: PreparedOccurrences,
  added: FlowNodeOccurrenceAddition,
  seen: SeenWhole,
): Promise<void> {
  const execution = await requirePreparedOccurrences(session, prepared);
  await writeAppliedPostgresqlOccurrences(session, headOf(prepared), added, seen);
  const { counts } = countedSteps(prepared);
  await settle(session, prepared, execution, added.head, {
    counts: counts === null ? null : stepCountsAfter(prepared.registration.instance.processInstanceId, counts, added), anyOpen: added.anyOpen,
  });
}

/**
 * Marks that the steps of an instance that was ended outside the engine can be read no more, or that those after the stored
 * ones can no longer be reached. It writes nothing where they are all of an instance that is over by now: the execution's own
 * recovery may have stored the end while the engine was asked.
 */
export async function markFlowNodeOccurrences(
  session: PostgresqlSession,
  prepared: PreparedOccurrences,
  status: FlowNodeOccurrenceProjectionStatus.EndedOutside | FlowNodeOccurrenceProjectionStatus.Lost,
): Promise<void> {
  const execution = await requirePreparedOccurrences(session, prepared);
  const prior = headOf(prepared);
  if (isFinalWith(prior, execution)) return;
  const next = { ...prior, status };
  await writePostgresqlOccurrenceHeader(session, next, "now");
  await settle(session, prepared, execution, next, countedSteps(prepared));
}

/** The head from which the occurrences go on, that of none where nothing is stored of them. */
export function headOf({ registration, occurrence }: StoredOccurrenceEnd): FlowNodeOccurrenceHead {
  if (occurrence !== null) return occurrence;
  const { batches: _batches, occurrences: _occurrences, ...head } = createEmptyFlowNodeOccurrenceProjection(occurrenceIdentityFromRegistration(registration));
  return head;
}

function countedSteps(prepared: StoredOccurrenceEnd): CountedSteps {
  return { counts: countsAt(prepared.contribution?.value ?? null, headOf(prepared).headRevision), anyOpen: prepared.open.length > 0 };
}

/**
 * Ends the occurrences at what is stored of them, in the transaction that enters a gap into the execution. They can stand
 * before the gap, since they are read only once the execution is whole, and the steps between are then left out with it. The
 * caller holds the instance's lock and settles its contribution.
 */
export async function loseFlowNodeOccurrences(session: PostgresqlSession, registration: OperateProcessRegistration): Promise<void> {
  const identity = occurrenceIdentityFromRegistration(registration);
  await session.query({
    text: `
      INSERT INTO bpmn_platform.operate_flow_node_occurrence_publications (
        process_instance_id, identity_json, status, head_revision, producer_head_revision, last_complete_observed_at_epoch_ms
      ) VALUES ($1, $2, $3, 0, NULL, NULL)
      ON CONFLICT (process_instance_id) DO UPDATE SET status = excluded.status, last_complete_observed_at_epoch_ms = NULL
    `,
    values: [encodePostgresqlText(identity.processInstanceId), occurrenceIdentityText(identity), FlowNodeOccurrenceProjectionStatus.Lost],
  });
}

/** A page never waits for a count: where nobody has counted the steps before it, none is stored, and the family of the statistics makes it. */
async function settle(
  session: PostgresqlSession,
  { registration, contribution }: PreparedOccurrences,
  execution: ExecutionPublicationHead,
  occurrences: FlowNodeOccurrenceHead,
  steps: CountedSteps,
): Promise<void> {
  await settleStepContribution(session, registration.instance, contribution, carriedContribution(execution, occurrences, steps));
}

/**
 * Locks the instance's projections and requires the occurrences and their count to be what was prepared from, the execution ready for
 * a page, whose head it answers. The count may have been made meanwhile, and a page prepared without it would throw it away.
 */
async function requirePreparedOccurrences(
  session: PostgresqlSession,
  { registration, occurrence, contribution }: PreparedOccurrences,
): Promise<ExecutionPublicationHead> {
  const { processInstanceId } = registration.instance;
  await lockProjectedInstance(session, processInstanceId);
  const stored = await readStoredExecutionHead(session, processInstanceId);
  const steps = await readStoredOccurrenceHead(session, registration);
  const counted = await readStoredContribution(session, processInstanceId);
  if (
    stored === null ||
    !sameRegistration(stored.registration, registration) ||
    !sameOccurrenceHead(steps, occurrence) ||
    counted?.text !== contribution?.text ||
    !admitsOccurrences(stored.head, steps)
  ) {
    throw new PostgresqlOperateRecoveryFenceError();
  }
  return stored.head;
}

/** Whether whoever wrote `image` saw the instance's occurrences whole: up to their producer's head. */
function isWhole(image: FlowNodeOccurrenceHead): boolean {
  return image.status === FlowNodeOccurrenceProjectionStatus.Healthy &&
    image.headRevision === image.producerHeadRevision;
}

/** Writes what one page added to `prior`. A whole image is written even where nothing changed, for the time it was seen at. */
async function writeAppliedPostgresqlOccurrences(
  session: PostgresqlSession,
  prior: FlowNodeOccurrenceHead,
  { head, batches, started, ended }: FlowNodeOccurrenceAddition,
  seen: SeenWhole,
): Promise<void> {
  if (sameOccurrenceHead(prior, head) && !isWhole(head)) return;
  const { processInstanceId } = head.identity;
  await writePostgresqlOccurrenceHeader(session, head, seen);
  await insertBatches(session, processInstanceId, batches);
  await storePostgresqlBusinessKeys(session, businessKeysOf(head.identity, batches));
  for (const { before, after } of ended) await endOccurrence(session, processInstanceId, before, after);
  await insertOccurrences(session, processInstanceId, started);
}

/** The time as of which occurrences are whole: that of the database now, or an earlier one, `null` where nobody knows it. */
export type SeenWhole = "now" | Readonly<{ atEpochMs: number | null }>;

/** Writes the header, stamped with `seen` exactly where `image` is whole. */
async function writePostgresqlOccurrenceHeader(
  session: PostgresqlSession,
  image: FlowNodeOccurrenceHead,
  seen: SeenWhole,
): Promise<void> {
  await session.query({
    text: `
      INSERT INTO bpmn_platform.operate_flow_node_occurrence_publications (
        process_instance_id, identity_json, status, head_revision,
        producer_head_revision, last_complete_observed_at_epoch_ms
      ) VALUES (
        $1, $2, $3, $4, $5,
        CASE WHEN $6 THEN
          floor(extract(epoch FROM clock_timestamp()) * 1000)::bigint
        ELSE $7::bigint END
      )
      ON CONFLICT (process_instance_id) DO UPDATE SET
        identity_json = excluded.identity_json,
        status = excluded.status,
        head_revision = excluded.head_revision,
        producer_head_revision = excluded.producer_head_revision,
        last_complete_observed_at_epoch_ms = excluded.last_complete_observed_at_epoch_ms
    `,
    values: [
      encodePostgresqlText(image.identity.processInstanceId),
      occurrenceIdentityText(image.identity),
      image.status,
      image.headRevision,
      image.producerHeadRevision,
      isWhole(image) && seen === "now",
      isWhole(image) && seen !== "now" ? seen.atEpochMs : null,
    ],
  });
}

/** Writes that the stored occurrence `before` ended. It has changed in nothing else, and nobody else has written it since. */
async function endOccurrence(
  session: PostgresqlSession,
  processInstanceId: string,
  before: ProjectedFlowNodeOccurrence,
  after: ProjectedFlowNodeOccurrence,
): Promise<void> {
  const { rowCount } = await session.query({
    text: `
      UPDATE bpmn_platform.operate_flow_node_occurrences
      SET occurrence_json = $1
      WHERE hosting_process_instance_id = $2
        AND start_revision = $3
        AND start_index = $4
        AND occurrence_json = $5
    `,
    values: [
      canonicalOccurrenceText(after),
      encodePostgresqlText(processInstanceId),
      before.startRevision,
      before.startIndex,
      canonicalOccurrenceText(before),
    ],
  });
  if (rowCount !== 1) throw new FlowNodeOccurrenceIntegrityError("occurrence terminal update lost its exact retained prefix");
}

async function insertBatches(
  session: PostgresqlSession,
  processInstanceId: string,
  batches: readonly FlowNodeOccurrenceBatch[],
): Promise<void> {
  for (const batch of batches) {
    await session.query({
      text: `
        INSERT INTO bpmn_platform.operate_flow_node_occurrence_batches (
          process_instance_id, from_revision, through_revision, command_id, batch_json
        ) VALUES ($1, $2, $3, $4, $5)
      `,
      values: [
        encodePostgresqlText(processInstanceId),
        batch.fromRevision,
        batch.throughRevision,
        encodePostgresqlText(batch.commandId),
        canonicalBatchText(batch),
      ],
    });
  }
}

/** The unique index of migration 0046 over the keys of an instance's occurrences. */
const keyIndex = "operate_flow_node_occurrences_key_idx";

/** Whether the database refused an occurrence because one with its key is stored. Any other unique index stands for something else. */
function isStoredKey(error: unknown): boolean {
  return error instanceof Error && "code" in error && error.code === "23505" && "constraint" in error && error.constraint === keyIndex;
}

async function insertOccurrences(
  session: PostgresqlSession,
  processInstanceId: string,
  occurrences: readonly ProjectedFlowNodeOccurrence[],
): Promise<void> {
  try {
    for (const occurrence of occurrences) {
      await session.query({
        text: `
          INSERT INTO bpmn_platform.operate_flow_node_occurrences (
            hosting_process_instance_id, start_revision, start_index, occurrence_json
          ) VALUES ($1, $2, $3, $4)
        `,
        values: [
          encodePostgresqlText(processInstanceId),
          occurrence.startRevision,
          occurrence.startIndex,
          canonicalOccurrenceText(occurrence),
        ],
      });
    }
  } catch (error: unknown) {
    // The open occurrences do not show that one started again whose key ended before.
    if (isStoredKey(error)) throw refused(PostgresqlOperateRecoveryFailureCode.ChangedOverlap, PostgresqlOperateRecoveryFailureEvidence.PreparedPage, error);
    throw error;
  }
}
