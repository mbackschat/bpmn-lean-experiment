import { DatabaseSync } from "node:sqlite";

import {
  flowNodeOccurrenceKeyText,
  maximumCountedHistories,
  maximumNamedHistories,
} from "@bpmn-lean/platform-contracts";
import type {
  FlowNodeOccurrenceBatch,
  FlowNodeOccurrencePage,
  PublicationIdentity,
} from "@bpmn-lean/platform-contracts";

import { businessKeysOf, storeSqliteBusinessKeys } from "./business-keys.js";
import { tellsWhatIsGone } from "./engine-population.js";
import { enginePopulationColumns, readEnginePopulationRow } from "./engine-population-storage.js";
import type {
  ExecutionPublicationProjectionImage,
  ExecutionPublicationRepository,
} from "./execution-publication-contracts.js";
import { isFinal } from "./execution-publication-projection.js";
import {
  applyFlowNodeOccurrencePage,
  applyFlowNodeOccurrencePages,
  canonicalBatchText,
  canonicalOccurrenceText,
  createEmptyFlowNodeOccurrenceProjection,
  FlowNodeOccurrenceAuthorityNotReadyError,
  FlowNodeOccurrenceIntegrityError,
  FlowNodeOccurrenceProjectionStatus,
  FlowNodeOccurrenceStoredValueError,
  isFinalWith,
  occurrenceIdentityFromRegistration,
  occurrenceIdentityText,
} from "./flow-node-occurrence-projection.js";
import type {
  FlowNodeOccurrenceProjectionImage,
  FlowNodeOccurrenceRepository,
  ProjectedFlowNodeOccurrence,
} from "./flow-node-occurrence-projection.js";
import { readHistoryInstances } from "./history-instances.js";
import type { HistoryInstancesReading } from "./history-instances.js";
import type { OperateProcessRegistration } from "./incident-contracts.js";
import { nobodyHeldBack } from "./process-instance-values.js";
import { SqliteExecutionPublicationRepository } from "./sqlite-execution-publication-repository.js";
import { readSqliteOccurrences, requireNonnegative, requirePositive, requireText } from "./sqlite-flow-node-occurrence-storage.js";
import { initializeOperateSchema } from "./sqlite-operate-schema.js";
import { settleSqliteStepContribution } from "./sqlite-step-statistics.js";

const defaultBusyTimeoutMs = 5_000;

/** Durable owner of the occurrence prefix, separate from every E1 table. */
export class SqliteFlowNodeOccurrenceRepository
  implements FlowNodeOccurrenceRepository
{
  readonly #database: DatabaseSync;
  readonly #executions: Pick<ExecutionPublicationRepository, "get">;

  constructor(
    databaseFile: string,
    executions: Pick<ExecutionPublicationRepository, "get">,
    busyTimeoutMs: number = defaultBusyTimeoutMs,
    private readonly now: () => number = Date.now,
    private readonly heldBack = nobodyHeldBack,
  ) {
    requirePositive(busyTimeoutMs, "busyTimeoutMs");
    this.#executions = executions;
    this.#database = new DatabaseSync(databaseFile);
    this.#database.exec(`PRAGMA busy_timeout = ${busyTimeoutMs}`);
    try {
      initializeOperateSchema(this.#database);
    } catch (error: unknown) {
      this.#database.close();
      throw error;
    }
  }

  get isOpen(): boolean {
    return this.#database.isOpen;
  }

  async get(
    processInstanceId: string,
  ): Promise<FlowNodeOccurrenceProjectionImage | null> {
    try {
      const exactId = requireText(processInstanceId, "processInstanceId");
      const execution = this.#hasPositiveHead(exactId)
        ? await this.#requireExecution(exactId)
        : null;
      return readSqliteOccurrences(this.#database, exactId, execution);
    } catch (error: unknown) {
      if (error instanceof FlowNodeOccurrenceStoredValueError) throw error;
      throw new FlowNodeOccurrenceStoredValueError(error);
    }
  }

  /** The instances of which some steps can no longer be reached: how many, up to `maximumCountedHistories`, and the gap noticed last first. */
  async listWithGap(): Promise<HistoryInstancesReading> {
    const { count } = this.#database.prepare("SELECT count(DISTINCT process_instance_id) AS count FROM execution_history_gaps").get() as { count: number };
    const rows = this.#database.prepare(`
      SELECT gap.process_instance_id, process.public_identity_json
      FROM (SELECT process_instance_id, max(noticed_at_epoch_ms) AS noticed FROM execution_history_gaps GROUP BY process_instance_id) AS gap
      LEFT JOIN process_instances AS process USING (process_instance_id)
      ORDER BY gap.noticed DESC, process.ordinal DESC
      LIMIT ?
    `).all(maximumNamedHistories);
    return readHistoryInstances(Math.min(count, maximumCountedHistories),
      rows.map((row) => ({ processInstanceId: String(row.process_instance_id), identityJson: row.public_identity_json })), this.heldBack);
  }

  async applyPage(
    registration: OperateProcessRegistration,
    page: FlowNodeOccurrencePage,
  ): Promise<FlowNodeOccurrenceProjectionImage> {
    const execution = await this.#requireExecution(
      registration.instance.processInstanceId,
    );
    return this.#transaction(() => {
      this.#requireRegistration(registration);
      const identity = occurrenceIdentityFromRegistration(registration);
      this.#requireExecutionAsFar(execution);
      const prior = readSqliteOccurrences(this.#database, registration.instance.processInstanceId, execution) ??
        createEmptyFlowNodeOccurrenceProjection(identity);
      if (prior.status === FlowNodeOccurrenceProjectionStatus.Gap) {
        throw new FlowNodeOccurrenceIntegrityError("a retained occurrence gap admits no page");
      }
      if (prior.status === FlowNodeOccurrenceProjectionStatus.Lost) return structuredClone(prior);
      const next = applyFlowNodeOccurrencePage(prior, page, execution);
      if (JSON.stringify(prior) !== JSON.stringify(next)) {
        this.#writeHeader(next);
        this.#appendSuffix(prior, next);
        settleSqliteStepContribution(this.#database, registration.instance, execution, next);
      }
      return structuredClone(next);
    });
  }

  async replaceFromPages(
    registration: OperateProcessRegistration,
    pages: readonly FlowNodeOccurrencePage[],
  ): Promise<FlowNodeOccurrenceProjectionImage> {
    const execution = await this.#requireExecution(
      registration.instance.processInstanceId,
    );
    const candidate = applyFlowNodeOccurrencePages(occurrenceIdentityFromRegistration(registration), pages, execution);
    if (
      candidate.headRevision === 0 ||
      candidate.producerHeadRevision !== candidate.headRevision
    ) {
      throw new FlowNodeOccurrenceIntegrityError(
        "rebuilt occurrence publication did not reach one complete positive head",
      );
    }
    const retainedExecution = await this.#requireExecution(
      registration.instance.processInstanceId,
    );
    return this.#transaction(() => {
      this.#requireRegistration(registration);
      const verified = applyFlowNodeOccurrencePages(occurrenceIdentityFromRegistration(registration), pages, retainedExecution);
      if (
        verified.headRevision === 0 ||
        verified.producerHeadRevision !== verified.headRevision
      ) {
        throw new FlowNodeOccurrenceIntegrityError(
          "rebuilt occurrence publication changed before persistence",
        );
      }
      this.#replace(verified);
      settleSqliteStepContribution(this.#database, registration.instance, retainedExecution, verified);
      return structuredClone(verified);
    });
  }

  async mark(
    registration: OperateProcessRegistration,
    status: Exclude<FlowNodeOccurrenceProjectionStatus, FlowNodeOccurrenceProjectionStatus.Healthy>,
    askedFrom?: number,
  ): Promise<boolean> {
    return this.#transaction(() => this.#mark(registration, status, askedFrom));
  }

  async loseEnded(registration: OperateProcessRegistration, askedFrom: number, firstRunId: string): Promise<boolean> {
    return this.#transaction(() => {
      const { known } = readEnginePopulationRow(this.#database.prepare(`SELECT revision, ${enginePopulationColumns} FROM engine_population`).get());
      if (!tellsWhatIsGone(known, firstRunId, this.now())) return false;
      const execution = SqliteExecutionPublicationRepository.readFrom(this.#database, registration.instance.processInstanceId);
      return execution !== null && isFinal(execution) && this.#mark(registration, FlowNodeOccurrenceProjectionStatus.Lost, askedFrom);
    });
  }

  /** What `mark` does, within the transaction of its caller. */
  #mark(
    registration: OperateProcessRegistration,
    status: Exclude<FlowNodeOccurrenceProjectionStatus, FlowNodeOccurrenceProjectionStatus.Healthy>,
    askedFrom?: number,
  ): boolean {
    const processInstanceId = registration.instance.processInstanceId;
    this.#requireRegistration(registration);
    // Read here and not before: another call may store meanwhile that the instance is over.
    const positive = this.#hasPositiveHead(processInstanceId);
    const execution = positive ? SqliteExecutionPublicationRepository.readFrom(this.#database, processInstanceId) : null;
    if (positive && execution === null) throw new FlowNodeOccurrenceAuthorityNotReadyError();
    const identity = occurrenceIdentityFromRegistration(registration);
    const prior = readSqliteOccurrences(this.#database, processInstanceId, execution);
    if (prior?.status === FlowNodeOccurrenceProjectionStatus.Gap) {
      return status === FlowNodeOccurrenceProjectionStatus.Gap;
    }
    if (prior?.status === FlowNodeOccurrenceProjectionStatus.Lost) return status === FlowNodeOccurrenceProjectionStatus.Lost;
    if (askedFrom !== undefined && askedFrom !== (prior?.headRevision ?? 0)) return false;
    if (execution !== null && isFinalWith(prior, execution)) return false;
    if (prior?.status === FlowNodeOccurrenceProjectionStatus.EndedOutside && status === FlowNodeOccurrenceProjectionStatus.Unavailable) {
      return true;
    }
    if (prior === null) {
      this.#writeHeader({
        ...createEmptyFlowNodeOccurrenceProjection(identity),
        status,
      });
    } else if (prior.status !== status) {
      const changes = this.#database.prepare(`
        UPDATE flow_node_occurrence_publications
        SET status = ?
        WHERE process_instance_id = ?
      `).run(status, registration.instance.processInstanceId).changes;
      if (changes !== 1) {
        throw new FlowNodeOccurrenceIntegrityError(
          "occurrence status classification lost its retained row",
        );
      }
    }
    if (status === FlowNodeOccurrenceProjectionStatus.Lost) {
      settleSqliteStepContribution(this.#database, registration.instance,
        execution ?? SqliteExecutionPublicationRepository.readFrom(this.#database, processInstanceId),
        { ...prior ?? createEmptyFlowNodeOccurrenceProjection(identity), status });
    }
    return true;
  }

  close(): void {
    if (this.#database.isOpen) this.#database.close();
  }

  #requireRegistration(registration: OperateProcessRegistration): void {
    const row = this.#database.prepare(`
      SELECT public_identity_json, process_locator
      FROM process_instances WHERE process_instance_id = ?
    `).get(registration.instance.processInstanceId);
    if (
      row === undefined ||
      requireText(row.public_identity_json, "public_identity_json") !==
        JSON.stringify(registration.instance) ||
      requireText(row.process_locator, "process_locator") !== registration.locator
    ) {
      throw new FlowNodeOccurrenceIntegrityError(
        "occurrence publication registration changed",
      );
    }
  }

  #hasPositiveHead(processInstanceId: string): boolean {
    const row = this.#database.prepare(`
      SELECT head_revision FROM flow_node_occurrence_publications
      WHERE process_instance_id = ?
    `).get(processInstanceId);
    return row !== undefined &&
      requireNonnegative(row.head_revision, "head_revision") > 0;
  }

  /** The execution is read before the transaction, so another process may have stored occurrences beyond it since. */
  #requireExecutionAsFar(execution: ExecutionPublicationProjectionImage): void {
    const row = this.#database.prepare(`
      SELECT producer_head_revision FROM flow_node_occurrence_publications
      WHERE process_instance_id = ?
    `).get(execution.identity.processInstanceId);
    if (
      row !== undefined && row.producer_head_revision !== null &&
      requireNonnegative(row.producer_head_revision, "producer_head_revision") > execution.headRevision
    ) {
      throw new FlowNodeOccurrenceAuthorityNotReadyError();
    }
  }

  async #requireExecution(
    processInstanceId: string,
  ): Promise<ExecutionPublicationProjectionImage> {
    const execution = await this.#executions.get(processInstanceId);
    if (execution === null) throw new FlowNodeOccurrenceAuthorityNotReadyError();
    return execution;
  }

  #writeHeader(image: FlowNodeOccurrenceProjectionImage): void {
    const processInstanceId = image.identity.processInstanceId;
    this.#database.prepare(`
      INSERT INTO flow_node_occurrence_publications (
        process_instance_id,
        identity_json,
        status,
        head_revision,
        producer_head_revision
      ) VALUES (?, ?, ?, ?, ?)
      ON CONFLICT(process_instance_id) DO UPDATE SET
        identity_json = excluded.identity_json,
        status = excluded.status,
        head_revision = excluded.head_revision,
        producer_head_revision = excluded.producer_head_revision
    `).run(
      processInstanceId,
      occurrenceIdentityText(image.identity),
      image.status,
      image.headRevision,
      image.producerHeadRevision,
    );
  }

  #replace(image: FlowNodeOccurrenceProjectionImage): void {
    const processInstanceId = image.identity.processInstanceId;
    this.#writeHeader(image);
    this.#database.prepare(`
      DELETE FROM flow_node_occurrence_batches WHERE process_instance_id = ?
    `).run(processInstanceId);
    this.#database.prepare(`
      DELETE FROM flow_node_occurrences WHERE hosting_process_instance_id = ?
    `).run(processInstanceId);
    this.#insertBatches(image.identity, image.batches);
    this.#insertOccurrences(processInstanceId, image.occurrences);
  }

  #appendSuffix(
    prior: FlowNodeOccurrenceProjectionImage,
    next: FlowNodeOccurrenceProjectionImage,
  ): void {
    const processInstanceId = next.identity.processInstanceId;
    this.#insertBatches(
      next.identity,
      next.batches.slice(prior.batches.length),
    );
    const priorById = new Map(prior.occurrences.map((occurrence) => [
      occurrenceKey(occurrence),
      occurrence,
    ]));
    const newOccurrences: ProjectedFlowNodeOccurrence[] = [];
    const updateOccurrence = this.#database.prepare(`
      UPDATE flow_node_occurrences SET occurrence_json = ?
      WHERE hosting_process_instance_id = ?
        AND start_revision = ?
        AND start_index = ?
        AND occurrence_json = ?
    `);
    for (const occurrence of next.occurrences) {
      const priorOccurrence = priorById.get(occurrenceKey(occurrence));
      if (priorOccurrence === undefined) {
        newOccurrences.push(occurrence);
      } else if (
        canonicalOccurrenceText(priorOccurrence) !== canonicalOccurrenceText(occurrence)
      ) {
        requireTerminalSuccessor(priorOccurrence, occurrence);
        const changes = updateOccurrence.run(
          canonicalOccurrenceText(occurrence),
          processInstanceId,
          occurrence.startRevision,
          occurrence.startIndex,
          canonicalOccurrenceText(priorOccurrence),
        ).changes;
        if (changes !== 1) {
          throw new FlowNodeOccurrenceIntegrityError(
            "occurrence terminal update lost its exact retained prefix",
          );
        }
      }
      priorById.delete(occurrenceKey(occurrence));
    }
    if (priorById.size > 0) {
      throw new FlowNodeOccurrenceIntegrityError(
        "occurrence suffix removed a retained occurrence",
      );
    }
    this.#insertOccurrences(processInstanceId, newOccurrences);
  }

  #insertBatches(
    identity: PublicationIdentity,
    batches: readonly FlowNodeOccurrenceBatch[],
  ): void {
    const insertBatch = this.#database.prepare(`
      INSERT INTO flow_node_occurrence_batches (
        process_instance_id,
        from_revision,
        through_revision,
        command_id,
        batch_json
      ) VALUES (?, ?, ?, ?, ?)
    `);
    for (const batch of batches) {
      insertBatch.run(
        identity.processInstanceId,
        batch.fromRevision,
        batch.throughRevision,
        batch.commandId,
        canonicalBatchText(batch),
      );
    }
    storeSqliteBusinessKeys(this.#database, businessKeysOf(identity, batches));
  }

  #insertOccurrences(
    processInstanceId: string,
    occurrences: readonly ProjectedFlowNodeOccurrence[],
  ): void {
    const insertOccurrence = this.#database.prepare(`
      INSERT INTO flow_node_occurrences (
        hosting_process_instance_id,
        start_revision,
        start_index,
        occurrence_json
      ) VALUES (?, ?, ?, ?)
    `);
    for (const occurrence of occurrences) {
      insertOccurrence.run(
        processInstanceId,
        occurrence.startRevision,
        occurrence.startIndex,
        canonicalOccurrenceText(occurrence),
      );
    }
  }

  #transaction<T>(run: () => T): T {
    this.#database.exec("BEGIN IMMEDIATE");
    try {
      const result = run();
      this.#database.exec("COMMIT");
      return result;
    } catch (error: unknown) {
      if (this.#database.isTransaction) this.#database.exec("ROLLBACK");
      throw error;
    }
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
