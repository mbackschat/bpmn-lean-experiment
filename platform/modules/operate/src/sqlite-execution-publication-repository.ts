import { DatabaseSync } from "node:sqlite";
import type { SQLOutputValue } from "node:sqlite";

import {
  decodeExecutionPublicationExport,
  decodePublicExecutionPublicationPage,
  decodePublicProcessInstanceIdentity,
  executionPublicationExportFormat,
  serializeCanonicalExecutionPublicationValue,
} from "@bpmn-lean/platform-contracts";
import type {
  CommittedTransitionBatch,
  CurrentCommittedExecution,
  ExecutionHistoryGap,
  ExecutionPublicationExport,
  ExecutionPublicationPage,
  PublicExecutionPublicationPage,
  ExecutionPublicationRequest,
  PublicationIdentity,
} from "@bpmn-lean/platform-contracts";

import {
  ExecutionPublicationCursorError,
  ExecutionPublicationIntegrityError,
  ExecutionPublicationProjectionStatus,
  ExecutionPublicationStoredValueError,
} from "./execution-publication-contracts.js";
import type {
  ExecutionPublicationMark,
  ExecutionPublicationProjectionImage,
  ExecutionPublicationRepository,
} from "./execution-publication-contracts.js";
import {
  applyExecutionPublicationPage,
  applyExecutionPublicationPages,
  createEmptyExecutionPublicationProjection,
  isFinal,
  isStopped,
  markedExecutionPublication,
  projectionIdentityFromRegistration,
  readOnWithGaps,
  replayStoredExecutionPublication,
  withExecutionHistoryGap,
  withRelease,
} from "./execution-publication-projection.js";
import { FlowNodeOccurrenceIntegrityError, FlowNodeOccurrenceProjectionStatus, occurrenceIdentityText } from "./flow-node-occurrence-projection.js";
import type { OperateProcessRegistration } from "./incident-contracts.js";
import { readingNotedWithinMs } from "./instance-release.js";
import { readSqliteOccurrences } from "./sqlite-flow-node-occurrence-storage.js";
import { initializeOperateSchema } from "./sqlite-operate-schema.js";
import { settleSqliteStepContribution } from "./sqlite-step-statistics.js";

const defaultBusyTimeoutMs = 5_000;

/** Durable atomic owner of one complete committed-publication prefix per Process instance. */
export class SqliteExecutionPublicationRepository
  implements ExecutionPublicationRepository
{
  readonly #database: DatabaseSync;
  readonly #now: () => number;

  constructor(databaseFile: string, busyTimeoutMs: number = defaultBusyTimeoutMs, now: () => number = Date.now) {
    this.#now = now;
    requirePositive(busyTimeoutMs, "busyTimeoutMs");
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
  ): Promise<ExecutionPublicationProjectionImage | null> {
    return SqliteExecutionPublicationRepository.readFrom(this.#database, processInstanceId);
  }

  /** `get` over the caller's connection, so that a store beside this one reads the execution in its own transaction. */
  static readFrom(database: DatabaseSync, processInstanceId: string): ExecutionPublicationProjectionImage | null {
    try {
      return SqliteExecutionPublicationRepository.#read(database, requireText(processInstanceId, "processInstanceId"));
    } catch (error: unknown) {
      if (error instanceof ExecutionPublicationStoredValueError) throw error;
      throw new ExecutionPublicationStoredValueError(error);
    }
  }

  async applyPage(
    registration: OperateProcessRegistration,
    page: ExecutionPublicationPage,
    gap?: ExecutionHistoryGap,
  ): Promise<ExecutionPublicationProjectionImage> {
    return this.#transaction(() => {
      this.#requireRegistration(registration);
      const identity = projectionIdentityFromRegistration(registration);
      const prior = SqliteExecutionPublicationRepository.#read(this.#database, registration.instance.processInstanceId) ??
        createEmptyExecutionPublicationProjection(identity);
      if (prior.status === ExecutionPublicationProjectionStatus.Released || (gap !== undefined && gap.afterRevision !== prior.headRevision)) return prior;
      const next = applyExecutionPublicationPage(gap === undefined ? prior : withExecutionHistoryGap(prior, gap), page);
      if (!sameJson(prior, next)) {
        this.#writeHeader(next);
        if (gap !== undefined) this.#insertGap(next.identity, gap);
        this.#insertBatches(
          next.identity.processInstanceId,
          next.batches.slice(prior.batches.length),
        );
      }
      this.#closeFinished(next);
      this.#noteRead(next);
      if (isFinal(prior) || isFinal(next)) this.#settle(registration, next);
      return structuredClone(next);
    });
  }

  async replaceFromPages(
    registration: OperateProcessRegistration,
    pages: readonly ExecutionPublicationPage[],
  ): Promise<ExecutionPublicationProjectionImage> {
    const candidate = applyExecutionPublicationPages(projectionIdentityFromRegistration(registration), pages);
    if (
      candidate.headRevision === 0 ||
      candidate.current === null ||
      candidate.producerHeadRevision !== candidate.headRevision
    ) {
      throw new ExecutionPublicationIntegrityError(
        "rebuilt publication did not reach one complete positive head",
      );
    }
    return this.#transaction(() => {
      this.#requireRegistration(registration);
      const prior = SqliteExecutionPublicationRepository.#read(this.#database, registration.instance.processInstanceId);
      if (prior?.status === ExecutionPublicationProjectionStatus.Released) return prior;
      this.#replace(candidate);
      this.#closeFinished(candidate);
      this.#noteRead(candidate);
      this.#settle(registration, candidate);
      return structuredClone(candidate);
    });
  }

  async mark(
    registration: OperateProcessRegistration,
    status: ExecutionPublicationMark,
    askedFrom?: number,
  ): Promise<boolean> {
    return this.#transaction(() => {
      this.#requireRegistration(registration);
      const identity = projectionIdentityFromRegistration(registration);
      const prior = SqliteExecutionPublicationRepository.#read(this.#database, registration.instance.processInstanceId) ??
        createEmptyExecutionPublicationProjection(identity);
      if (isFinal(prior) || prior.status === ExecutionPublicationProjectionStatus.Released || (askedFrom !== undefined && askedFrom !== prior.headRevision)) return false;
      const marked = markedExecutionPublication(prior, status);
      if (marked !== prior) this.#writeHeader(marked);
      return true;
    });
  }

  /** Notes since when the engine does not know the instance. */
  async noteUnknown(processInstanceId: string): Promise<void> {
    this.#database.prepare(`
      INSERT INTO engine_readings (process_instance_id, unknown_since_epoch_ms) VALUES (?, ?)
      ON CONFLICT (process_instance_id) DO UPDATE SET unknown_since_epoch_ms = COALESCE(unknown_since_epoch_ms, excluded.unknown_since_epoch_ms)
    `).run(processInstanceId, this.#now());
  }

  async page(
    processInstanceId: string,
    request: ExecutionPublicationRequest,
  ): Promise<PublicExecutionPublicationPage | null> {
    const image = await this.get(processInstanceId);
    if (!isReadable(image)) return null;
    requireCursor(request.afterRevision, image);
    const limit = request.limit ?? 50;
    requirePageLimit(limit);
    const batches = image.batches
      .filter(({ fromRevision }) => fromRevision >= request.afterRevision)
      .slice(0, limit);
    const { throughRevision: pageThroughRevision, passed: gaps } = readOnWithGaps(request.afterRevision, batches, image.gaps);
    return decodePublicExecutionPublicationPage({
      ...image.identity,
      requestedAfterRevision: request.afterRevision,
      pageThroughRevision,
      headRevision: image.headRevision,
      batches,
      gaps,
      current: pageThroughRevision === image.headRevision ? withRelease(image.current, image.status === ExecutionPublicationProjectionStatus.Released) : null,
    }, {
      ...image.identity,
      afterRevision: request.afterRevision,
      ...(request.limit === undefined ? {} : { limit: request.limit }),
    });
  }

  async export(
    processInstanceId: string,
  ): Promise<ExecutionPublicationExport | null> {
    const image = await this.get(processInstanceId);
    if (!isReadable(image)) return null;
    return decodeExecutionPublicationExport({
      format: executionPublicationExportFormat,
      ...image.identity,
      headRevision: image.headRevision,
      batches: image.batches,
      gaps: image.gaps,
      current: withRelease(image.current, image.status === ExecutionPublicationProjectionStatus.Released),
    }, image.identity);
  }

  async headRevision(processInstanceId: string): Promise<number> {
    const row = this.#database.prepare("SELECT head_revision FROM execution_publications WHERE process_instance_id = ?")
      .get(requireText(processInstanceId, "processInstanceId"));
    return Number(row?.head_revision ?? 0);
  }

  close(): void {
    if (this.#database.isOpen) this.#database.close();
  }

  static #read(database: DatabaseSync, processInstanceId: string): ExecutionPublicationProjectionImage | null {
    const row = database.prepare(`
      SELECT
        e.identity_json,
        e.status,
        e.head_revision,
        e.producer_head_revision,
        e.current_json,
        p.public_identity_json
      FROM execution_publications e
      JOIN process_instances p USING (process_instance_id)
      WHERE e.process_instance_id = ?
    `).get(processInstanceId);
    if (row === undefined) return null;
    const publicInstance = decodeExactJson(
      requireText(row.public_identity_json, "public_identity_json"),
      decodePublicProcessInstanceIdentity,
      JSON.stringify,
    );
    const identity = projectionIdentityFromRegistration({ instance: publicInstance });
    const storedIdentity = decodeExactJson(
      requireText(row.identity_json, "identity_json"),
      (value) => value as PublicationIdentity,
      canonicalText,
    );
    if (!sameJson(identity, storedIdentity)) {
      throw new TypeError("stored publication identity disagrees with registration");
    }
    const status = requireStatus(row.status);
    const headRevision = requireNonnegative(row.head_revision, "head_revision");
    const producerHeadRevision = row.producer_head_revision === null
      ? null
      : requirePositive(row.producer_head_revision, "producer_head_revision");
    const storedCurrent = row.current_json === null
      ? null
      : decodeExactJson(
          requireText(row.current_json, "current_json"),
          (value) => value as CurrentCommittedExecution,
          canonicalText,
        );
    const batches = SqliteExecutionPublicationRepository.#readBatches(database, processInstanceId);
    const records = database.prepare(`
      SELECT revision, batch_from_revision, record_json
      FROM execution_publication_records
      WHERE process_instance_id = ?
      ORDER BY revision ASC
    `).all(processInstanceId);
    requireExactRecordRows(batches, records);

    return replayStoredExecutionPublication(
      identity, { status, headRevision, producerHeadRevision, current: storedCurrent }, batches,
      SqliteExecutionPublicationRepository.#readGaps(database, processInstanceId));
  }

  static #readBatches(database: DatabaseSync, processInstanceId: string): CommittedTransitionBatch[] {
    return database.prepare(`
      SELECT from_revision, through_revision, command_id, batch_json
      FROM execution_publication_batches
      WHERE process_instance_id = ?
      ORDER BY from_revision ASC
    `).all(processInstanceId).map((row) => {
      const batch = decodeExactJson(
        requireText(row.batch_json, "batch_json"),
        (value) => value as CommittedTransitionBatch,
        canonicalText,
      );
      if (
        batch.fromRevision !== requireNonnegative(row.from_revision, "from_revision") ||
        batch.throughRevision !== requirePositive(row.through_revision, "through_revision") ||
        batch.commandId !== requireText(row.command_id, "command_id")
      ) {
        throw new TypeError("stored publication batch columns disagree");
      }
      return batch;
    });
  }

  static #readGaps(database: DatabaseSync, processInstanceId: string): ExecutionHistoryGap[] {
    return database.prepare(`
      SELECT after_revision, through_revision, noticed_at_epoch_ms, early
      FROM execution_history_gaps
      WHERE process_instance_id = ?
      ORDER BY after_revision ASC
    `).all(processInstanceId).map((row) => ({
      afterRevision: requireNonnegative(row.after_revision, "after_revision"),
      throughRevision: requirePositive(row.through_revision, "through_revision"),
      noticedAtEpochMs: requireNonnegative(row.noticed_at_epoch_ms, "noticed_at_epoch_ms"),
      ...(row.early === 1 ? { early: true } : {}),
    }));
  }

  #requireRegistration(registration: OperateProcessRegistration): void {
    const row = this.#database.prepare(`
      SELECT public_identity_json, process_locator
      FROM process_instances WHERE process_instance_id = ?
    `).get(registration.instance.processInstanceId);
    if (row === undefined) {
      throw new ExecutionPublicationIntegrityError(
        "execution publication has no confirmed Process instance",
      );
    }
    const instance = decodeExactJson(
      requireText(row.public_identity_json, "public_identity_json"),
      decodePublicProcessInstanceIdentity,
      JSON.stringify,
    );
    if (
      !sameJson(instance, registration.instance) ||
      requireText(row.process_locator, "process_locator") !== registration.locator
    ) {
      throw new ExecutionPublicationIntegrityError(
        "execution publication registration changed",
      );
    }
  }

  /** Closes the registration with the end of its instance, in one transaction. */
  #closeFinished(image: ExecutionPublicationProjectionImage): void {
    if (!isFinal(image)) return;
    this.#database.prepare("UPDATE process_instances SET observation = 'closed' WHERE process_instance_id = ?")
      .run(image.identity.processInstanceId);
  }

  /** The engine knows the instance, and nothing is left to read of a finished one. A note of the last ten minutes stays, as in the shared store. */
  #noteRead(image: ExecutionPublicationProjectionImage): void {
    const id = image.identity.processInstanceId;
    if (isFinal(image)) {
      this.#database.prepare("DELETE FROM engine_readings WHERE process_instance_id = ?").run(id);
      return;
    }
    const readAt = image.current === null ? null : this.#now();
    this.#database.prepare(`
      INSERT INTO engine_readings (process_instance_id, read_at_epoch_ms) VALUES (?, ?)
      ON CONFLICT (process_instance_id) DO UPDATE SET read_at_epoch_ms = COALESCE(excluded.read_at_epoch_ms, read_at_epoch_ms), unknown_since_epoch_ms = NULL
      WHERE unknown_since_epoch_ms IS NOT NULL OR excluded.read_at_epoch_ms - COALESCE(read_at_epoch_ms, 0) > ${String(readingNotedWithinMs)}
    `).run(id, readAt);
  }

  /** Damaged occurrences add nothing: whoever reads them reports the damage, and the execution is not at fault for it. */
  #settle({ instance }: OperateProcessRegistration, image: ExecutionPublicationProjectionImage): void {
    let occurrences = null;
    try {
      occurrences = readSqliteOccurrences(this.#database, instance.processInstanceId, image);
    } catch (error: unknown) {
      if (!(error instanceof TypeError || error instanceof RangeError || error instanceof SyntaxError || error instanceof FlowNodeOccurrenceIntegrityError)) throw error;
    }
    settleSqliteStepContribution(this.#database, instance, image, occurrences);
  }

  #writeHeader(image: ExecutionPublicationProjectionImage): void {
    const id = image.identity.processInstanceId;
    this.#database.prepare(`
      INSERT INTO execution_publications (
        process_instance_id,
        identity_json,
        status,
        head_revision,
        producer_head_revision,
        current_json
      ) VALUES (?, ?, ?, ?, ?, ?)
      ON CONFLICT(process_instance_id) DO UPDATE SET
        identity_json = excluded.identity_json,
        status = excluded.status,
        head_revision = excluded.head_revision,
        producer_head_revision = excluded.producer_head_revision,
        current_json = excluded.current_json
    `).run(
      id,
      canonicalText(image.identity),
      image.status,
      image.headRevision,
      image.producerHeadRevision,
      image.current === null ? null : canonicalText(image.current),
    );
    if (isStopped(image)) this.#database.prepare("INSERT INTO noticed_stops VALUES (?, ?) ON CONFLICT DO NOTHING").run(id, this.#now());
    else this.#database.prepare("DELETE FROM noticed_stops WHERE process_instance_id = ?").run(id);
  }

  /** Stores the gap, and ends the occurrences for good at what is stored of them, which can be less than the execution before it. */
  #insertGap(identity: PublicationIdentity, { afterRevision, throughRevision, noticedAtEpochMs, early }: ExecutionHistoryGap): void {
    this.#database.prepare(`
      INSERT INTO execution_history_gaps (process_instance_id, after_revision, through_revision, noticed_at_epoch_ms, early)
      VALUES (?, ?, ?, ?, ?)
    `).run(identity.processInstanceId, afterRevision, throughRevision, noticedAtEpochMs, early === true ? 1 : 0);
    this.#database.prepare(`
      INSERT INTO flow_node_occurrence_publications (process_instance_id, identity_json, status, head_revision, producer_head_revision)
      VALUES (?, ?, ?, 0, NULL)
      ON CONFLICT(process_instance_id) DO UPDATE SET status = excluded.status
    `).run(identity.processInstanceId, occurrenceIdentityText(identity), FlowNodeOccurrenceProjectionStatus.Lost);
  }

  #replace(image: ExecutionPublicationProjectionImage): void {
    const id = image.identity.processInstanceId;
    this.#writeHeader(image);
    this.#database.prepare(`
      DELETE FROM execution_publication_records WHERE process_instance_id = ?
    `).run(id);
    this.#database.prepare(`
      DELETE FROM execution_publication_batches WHERE process_instance_id = ?
    `).run(id);
    this.#database.prepare("DELETE FROM execution_history_gaps WHERE process_instance_id = ?").run(id);
    this.#insertBatches(id, image.batches);
  }

  #insertBatches(
    processInstanceId: string,
    batches: readonly CommittedTransitionBatch[],
  ): void {
    const insertBatch = this.#database.prepare(`
      INSERT INTO execution_publication_batches (
        process_instance_id, from_revision, through_revision, command_id, batch_json
      ) VALUES (?, ?, ?, ?, ?)
    `);
    const insertRecord = this.#database.prepare(`
      INSERT INTO execution_publication_records (
        process_instance_id, revision, batch_from_revision, record_json
      ) VALUES (?, ?, ?, ?)
    `);
    for (const batch of batches) {
      insertBatch.run(
        processInstanceId,
        batch.fromRevision,
        batch.throughRevision,
        batch.commandId,
        canonicalText(batch),
      );
      for (const record of batch.transitions) {
        insertRecord.run(
          processInstanceId,
          record.revision,
          batch.fromRevision,
          canonicalText(record),
        );
      }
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

function isReadable(
  image: ExecutionPublicationProjectionImage | null,
): image is ExecutionPublicationProjectionImage & Readonly<{
  current: CurrentCommittedExecution;
}> {
  return image !== null &&
    (image.status === ExecutionPublicationProjectionStatus.Healthy || image.status === ExecutionPublicationProjectionStatus.Released) &&
    image.headRevision > 0 &&
    image.producerHeadRevision === image.headRevision &&
    image.current !== null;
}

function requireCursor(
  afterRevision: number,
  image: ExecutionPublicationProjectionImage,
): void {
  if (
    !Number.isSafeInteger(afterRevision) ||
    afterRevision < 0 ||
    afterRevision > image.headRevision ||
    (afterRevision !== image.headRevision &&
      !image.batches.some(({ fromRevision }) => fromRevision === afterRevision) &&
      !image.gaps.some((gap) => gap.afterRevision === afterRevision))
  ) {
    throw new ExecutionPublicationCursorError();
  }
}

function requirePageLimit(limit: number): void {
  if (!Number.isSafeInteger(limit) || limit < 1 || limit > 100) {
    throw new RangeError("limit must be from 1 through 100");
  }
}

function requireExactRecordRows(
  batches: readonly CommittedTransitionBatch[],
  rows: readonly Record<string, SQLOutputValue>[],
): void {
  const expected = batches.flatMap((batch) => batch.transitions.map((record) => ({
    revision: record.revision,
    batchFromRevision: batch.fromRevision,
    encoded: canonicalText(record),
  })));
  if (expected.length !== rows.length) {
    throw new TypeError("stored publication record count disagrees");
  }
  expected.forEach((record, index) => {
    const row = rows[index];
    if (
      row === undefined ||
      requirePositive(row.revision, "revision") !== record.revision ||
      requireNonnegative(row.batch_from_revision, "batch_from_revision") !==
        record.batchFromRevision ||
      requireText(row.record_json, "record_json") !== record.encoded
    ) {
      throw new TypeError("stored publication record changed");
    }
  });
}

function requireStatus(value: SQLOutputValue | undefined): ExecutionPublicationProjectionStatus {
  switch (value) {
    case ExecutionPublicationProjectionStatus.Healthy:
    case ExecutionPublicationProjectionStatus.Gap:
    case ExecutionPublicationProjectionStatus.Unavailable:
    case ExecutionPublicationProjectionStatus.EndedOutside:
    case ExecutionPublicationProjectionStatus.Released:
      return value;
    default:
      throw new TypeError("stored publication status is invalid");
  }
}

function decodeExactJson<T>(
  encoded: string,
  decode: (value: unknown) => T,
  encode: (value: T) => string,
): T {
  const value: unknown = JSON.parse(encoded);
  const decoded = decode(value);
  if (encode(decoded) !== encoded) {
    throw new TypeError("stored publication JSON is not canonical");
  }
  return decoded;
}

function requireText(value: SQLOutputValue | undefined, name: string): string {
  if (typeof value !== "string" || value.length === 0) {
    throw new TypeError(`${name} must be nonempty text`);
  }
  return value;
}

function requirePositive(value: SQLOutputValue | number | undefined, name: string): number {
  const number = typeof value === "bigint" ? Number(value) : value;
  if (typeof number !== "number" || !Number.isSafeInteger(number) || number <= 0) {
    throw new RangeError(`${name} must be a positive safe integer`);
  }
  return number;
}

function requireNonnegative(value: SQLOutputValue | undefined, name: string): number {
  const number = typeof value === "bigint" ? Number(value) : value;
  if (typeof number !== "number" || !Number.isSafeInteger(number) || number < 0) {
    throw new RangeError(`${name} must be a nonnegative safe integer`);
  }
  return number;
}

function sameJson(left: unknown, right: unknown): boolean {
  return canonicalText(left) === canonicalText(right);
}

function canonicalText(value: unknown): string {
  return new TextDecoder().decode(serializeCanonicalExecutionPublicationValue(value));
}
