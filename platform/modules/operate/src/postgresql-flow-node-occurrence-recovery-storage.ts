import { flowNodeOccurrenceKeyText } from "@bpmn-lean/platform-contracts";
import type {
  FlowNodeOccurrenceBatch,
  FlowNodeOccurrencePage,
} from "@bpmn-lean/platform-contracts";
import type {
  PostgresqlSession,
} from "@bpmn-lean/platform-postgresql-runtime";

import {
  applyFlowNodeOccurrencePage,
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
  FlowNodeOccurrenceProjectionImage,
  ProjectedFlowNodeOccurrence,
} from "./flow-node-occurrence-projection.js";
import {
  encodePostgresqlText,
  admitsOccurrences,
  readStoredOccurrenceHead,
  sameOccurrenceHead,
} from "./flow-node-occurrence-storage.js";
import type { PostgresqlOccurrenceSnapshot } from "./flow-node-occurrence-storage.js";
import type { ExecutionPublicationHead, ExecutionPublicationProjectionImage } from "./execution-publication-contracts.js";
import type { OperateProcessRegistration } from "./incident-contracts.js";
import { lockProjectedInstance, readStoredExecutionHead, sameRegistration } from "./execution-publication-storage.js";
import { PostgresqlOperateRecoveryFenceError } from "./postgresql-operate-recovery-step.js";
import { settleStepContribution } from "./postgresql-step-statistics.js";
import { stepContribution } from "./step-contribution.js";

/** What an occurrence step was prepared from: the occurrences, and the execution that admits them. */
export type PreparedOccurrences = PostgresqlOccurrenceSnapshot & Readonly<{ execution: ExecutionPublicationProjectionImage }>;

/**
 * Applies one prepared occurrence suffix under the caller's lease transaction. Nothing else but a mark writes occurrences. The
 * execution may have gone on meanwhile: that adds to the batches the page is judged against and changes none of them. Where the
 * page is further than the prepared execution, its steps are whole as of the time at which that was seen, not as of now.
 */
export async function applyPreparedFlowNodeOccurrencePage(
  session: PostgresqlSession,
  prepared: PreparedOccurrences,
  page: FlowNodeOccurrencePage,
): Promise<void> {
  const { execution, prior } = await requirePreparedOccurrences(session, prepared);
  const next = applyFlowNodeOccurrencePage(prior, page, prepared.execution, "mayDiffer");
  const seen = page.headRevision > prepared.execution.headRevision ? { atEpochMs: prepared.executionSeenAtEpochMs } : "now";
  await writeAppliedPostgresqlOccurrences(session, prior, next, seen);
  await settle(session, prepared.registration, execution, next);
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
  const { execution, prior } = await requirePreparedOccurrences(session, prepared);
  if (isFinalWith(prior, execution)) return;
  const next = { ...prior, status };
  await writePostgresqlOccurrenceHeader(session, next, "now");
  await settle(session, prepared.registration, execution, next);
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

async function settle(
  session: PostgresqlSession,
  { instance }: OperateProcessRegistration,
  execution: ExecutionPublicationHead,
  occurrences: FlowNodeOccurrenceProjectionImage,
): Promise<void> {
  await settleStepContribution(session, instance, stepContribution(instance.processInstanceId, execution, occurrences));
}

/** Locks the instance's projections and requires the occurrences to be what was prepared from, the execution ready for a page. No history is read again. */
async function requirePreparedOccurrences(
  session: PostgresqlSession,
  { registration, occurrence }: PreparedOccurrences,
): Promise<Readonly<{ execution: ExecutionPublicationHead; prior: FlowNodeOccurrenceProjectionImage }>> {
  const { processInstanceId } = registration.instance;
  await lockProjectedInstance(session, processInstanceId);
  const stored = await readStoredExecutionHead(session, processInstanceId);
  const steps = await readStoredOccurrenceHead(session, registration);
  if (
    stored === null ||
    !sameRegistration(stored.registration, registration) ||
    !sameOccurrenceHead(steps, occurrence) ||
    !admitsOccurrences(stored.head, steps)
  ) {
    throw new PostgresqlOperateRecoveryFenceError();
  }
  return { execution: stored.head, prior: occurrence ?? createEmptyFlowNodeOccurrenceProjection(occurrenceIdentityFromRegistration(registration)) };
}

/** Whether whoever wrote `image` saw the instance's occurrences whole: up to their producer's head. */
function isWhole(image: FlowNodeOccurrenceProjectionImage): boolean {
  return image.status === FlowNodeOccurrenceProjectionStatus.Healthy &&
    image.headRevision === image.producerHeadRevision;
}

/** Writes what one page made of `prior`. A whole image is written even where nothing changed, for the time it was seen at. */
async function writeAppliedPostgresqlOccurrences(
  session: PostgresqlSession,
  prior: FlowNodeOccurrenceProjectionImage,
  next: FlowNodeOccurrenceProjectionImage,
  seen: SeenWhole,
): Promise<void> {
  if (sameOccurrenceHead(prior, next) && !isWhole(next)) return;
  await writePostgresqlOccurrenceHeader(session, next, seen);
  await appendPostgresqlOccurrenceSuffix(session, prior, next);
}

/** The time as of which occurrences are whole: that of the database now, or an earlier one, `null` where nobody knows it. */
type SeenWhole = "now" | Readonly<{ atEpochMs: number | null }>;

/** Writes the header, stamped with `seen` exactly where `image` is whole. */
async function writePostgresqlOccurrenceHeader(
  session: PostgresqlSession,
  image: FlowNodeOccurrenceProjectionImage,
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

async function appendPostgresqlOccurrenceSuffix(
  session: PostgresqlSession,
  prior: FlowNodeOccurrenceProjectionImage,
  next: FlowNodeOccurrenceProjectionImage,
): Promise<void> {
  const processInstanceId = next.identity.processInstanceId;
  await insertBatches(
    session,
    processInstanceId,
    next.batches.slice(prior.batches.length),
  );
  const retained = new Map(prior.occurrences.map((occurrence) => [
    occurrenceKey(occurrence),
    occurrence,
  ]));
  const inserted: ProjectedFlowNodeOccurrence[] = [];
  for (const occurrence of next.occurrences) {
    const previous = retained.get(occurrenceKey(occurrence));
    if (previous === undefined) {
      inserted.push(occurrence);
    } else if (
      previous !== occurrence && canonicalOccurrenceText(previous) !== canonicalOccurrenceText(occurrence)
    ) {
      requireTerminalSuccessor(previous, occurrence);
      const result = await session.query({
        text: `
          UPDATE bpmn_platform.operate_flow_node_occurrences
          SET occurrence_json = $1
          WHERE hosting_process_instance_id = $2
            AND start_revision = $3
            AND start_index = $4
            AND occurrence_json = $5
        `,
        values: [
          canonicalOccurrenceText(occurrence),
          encodePostgresqlText(processInstanceId),
          occurrence.startRevision,
          occurrence.startIndex,
          canonicalOccurrenceText(previous),
        ],
      });
      if (result.rowCount !== 1) {
        throw new FlowNodeOccurrenceIntegrityError(
          "occurrence terminal update lost its exact retained prefix",
        );
      }
    }
    retained.delete(occurrenceKey(occurrence));
  }
  if (retained.size > 0) {
    throw new FlowNodeOccurrenceIntegrityError(
      "occurrence suffix removed a retained occurrence",
    );
  }
  await insertOccurrences(session, processInstanceId, inserted);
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

async function insertOccurrences(
  session: PostgresqlSession,
  processInstanceId: string,
  occurrences: readonly ProjectedFlowNodeOccurrence[],
): Promise<void> {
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
}

function occurrenceKey(occurrence: ProjectedFlowNodeOccurrence): string {
  return flowNodeOccurrenceKeyText(occurrence.occurrence);
}

function requireTerminalSuccessor(
  prior: ProjectedFlowNodeOccurrence,
  next: ProjectedFlowNodeOccurrence,
): void {
  if (
    prior.terminal !== null ||
    next.terminal === null ||
    canonicalOccurrenceText(next) !== canonicalOccurrenceText({
      ...prior,
      terminal: next.terminal,
    })
  ) {
    throw new FlowNodeOccurrenceIntegrityError(
      "occurrence suffix changed an accepted occurrence outside terminal closure",
    );
  }
}
