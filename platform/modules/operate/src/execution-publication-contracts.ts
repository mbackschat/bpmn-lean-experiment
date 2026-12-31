import type {
  CommittedTransitionBatch,
  CurrentCommittedExecution,
  ExecutionHistoryGap,
  ExecutionPublicationExport,
  ExecutionPublicationPage,
  PublicExecutionPublicationPage,
  ExecutionPublicationRequest,
  PublicationDefinitionIdentity,
  PublicationIdentity,
} from "@bpmn-lean/platform-contracts";

import type { OperateProcessRegistration } from "./incident-contracts.js";

export enum ExecutionPublicationProjectionStatus {
  Healthy = "healthy",
  Gap = "gap",
  Unavailable = "unavailable",
  /**
   * The instance was ended outside the engine and can be read no more, so what is retained is the last there is, whole or
   * not. It is asked for again all the same, and only a page the engine answers or a contradiction ends this.
   */
  EndedOutside = "endedOutside",
  /** An operator released the instance, which the engine did not know. What is retained is the last there is, and no reading changes this. */
  Released = "released",
}

/** What a reading without a page makes of a projection. */
export type ExecutionPublicationMark = Exclude<ExecutionPublicationProjectionStatus, ExecutionPublicationProjectionStatus.Healthy | ExecutionPublicationProjectionStatus.Released>;

export type ExecutionPublicationProjectionImage = Readonly<{
  identity: PublicationIdentity;
  status: ExecutionPublicationProjectionStatus;
  headRevision: number;
  producerHeadRevision: number | null;
  /** The batches and the gaps follow on one another without a break, from revision 0 to the head. */
  batches: readonly CommittedTransitionBatch[];
  gaps: readonly ExecutionHistoryGap[];
  current: CurrentCommittedExecution | null;
}>;

/**
 * An image without its history. In a store the head tells the history too: whoever adds a batch or a gap brings the head
 * further in the same transaction, and nobody changes one that is stored.
 */
export type ExecutionPublicationHead = Omit<ExecutionPublicationProjectionImage, "batches" | "gaps">;

export interface ExecutionPublicationRepository {
  /** Notes since when the engine does not know the instance; the next page takes that back. */
  noteUnknown(processInstanceId: string): Promise<void>;
  get(processInstanceId: string): Promise<ExecutionPublicationProjectionImage | null>;
  /**
   * With `gap`, `page` is the one after it: both are stored together, and the occurrences then stop for good
   * (`FlowNodeOccurrenceProjectionStatus.Lost`). Where another call has stored more meanwhile, neither is.
   */
  applyPage(
    registration: OperateProcessRegistration,
    page: ExecutionPublicationPage,
    gap?: ExecutionHistoryGap,
  ): Promise<ExecutionPublicationProjectionImage>;
  replaceFromPages(
    registration: OperateProcessRegistration,
    pages: readonly ExecutionPublicationPage[],
  ): Promise<ExecutionPublicationProjectionImage>;
  /**
   * Classifies the retained image by `markedExecutionPublication`, and answers whether the classification applies to it. With `askedFrom` it applies only to
   * an image still at that head: an answer to a question from there says nothing about one that another call has brought
   * further. It never applies to an image that holds all of an instance that is over (`isFinal`).
   */
  mark(registration: OperateProcessRegistration, status: ExecutionPublicationMark, askedFrom?: number): Promise<boolean>;
  page(
    processInstanceId: string,
    request: ExecutionPublicationRequest,
  ): Promise<PublicExecutionPublicationPage | null>;
  export(processInstanceId: string): Promise<ExecutionPublicationExport | null>;
  /** The revision up to which the history is stored, 0 where nothing is. It reads no history and so does not judge it: `get` does. */
  headRevision(processInstanceId: string): Promise<number>;
}

/** The engine's publication read for one process instance, as the gateway's `processExecution` port offers it. */
export type PublicationObservationRequest = Readonly<{
  locator: string;
  definition: PublicationDefinitionIdentity;
  processInstanceId: string;
  afterRevision: number;
  limit?: number;
}>;

export interface ExecutionPublicationGateway {
  observe(request: PublicationObservationRequest): Promise<unknown>;
}

/** The caller's `afterRevision` starts no retained batch: the only range failure of a page read that is the caller's. */
export class ExecutionPublicationCursorError extends RangeError {
  constructor() {
    super("afterRevision must name a retained batch boundary");
    this.name = "ExecutionPublicationCursorError";
  }
}

export class ExecutionPublicationIntegrityError extends Error {
  constructor(message: string, options?: ErrorOptions) {
    super(message, options);
    this.name = "ExecutionPublicationIntegrityError";
  }
}

export class ExecutionPublicationStoredValueError extends Error {
  constructor(cause: unknown) {
    super("stored execution publication is invalid or inconsistent", { cause });
    this.name = "ExecutionPublicationStoredValueError";
  }
}
