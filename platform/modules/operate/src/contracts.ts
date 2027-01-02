import type {
  DeployedDefinitionVersion,
  PublicProcessInstanceIdentity,
} from "@bpmn-lean/platform-contracts";

import type {
  ConfirmedProcessOperationsPublication,
  ConfirmedProcessStart,
  OperateProcessObservation,
  OperateProcessRegistration,
} from "./incident-contracts.js";
import type { BusinessKeyReading, HostedInstance, StoredBusinessKey } from "./business-keys.js";

/** Private keyset row kept inside the Operate module. */
export type StoredProcessInstance = Readonly<{
  ordinal: number;
  instance: PublicProcessInstanceIdentity;
}>;

/** An instance whose own row cannot be read: the key it is stored under, and why. */
export type UnreadableRegistration = Readonly<{ processInstanceId: string; cause: unknown }>;

/** The same with its place among the rows a search finds. */
export type UnreadableProcessInstance = UnreadableRegistration & Readonly<{ ordinal: number }>;

/**
 * One found row; `takenUp` says that the platform found the instance in the engine and has no record of its start, `released` when an
 * operator released it and when it was last read.
 */
export type FoundProcessInstance = StoredProcessInstance & Readonly<{
  takenUp: boolean; released: Readonly<{ recordedAtEpochMs: number; lastReadAtEpochMs: number | null }> | null;
}>;

/** Exact filters plus one private insertion boundary for repository access. */
export type ProcessInstanceRepositoryQuery = Readonly<{
  processInstanceId?: string;
  processId?: string;
  version?: number;
  sourceSha256?: string;
  /** The exact key of the instance or of one that it hosts. */
  businessKey?: string;
  beforeOrdinal?: number;
  limit: number;
}>;

/** Append-only persistence port for confirmed public Process-instance facts. */
export interface ProcessInstanceRepository {
  /** Returns the original positive ordinal when the exact publication already exists, and 0 for an instance that was deleted, of which nothing is stored. */
  recordConfirmed(publication: ConfirmedProcessStart): Promise<number>;
  /** Records an instance that was found in the engine, as closed where its chain has `ended`, and with `lost` for good as one whose record was lost. */
  takeUp(publication: ConfirmedProcessOperationsPublication, ended: boolean, lost: boolean): Promise<void>;
  /**
   * Returns at most `limit` rows newest-first below the optional ordinal. One of them that cannot be read is told to `passOver` instead,
   * and without that the search fails. A filter by definition finds a damaged row by any copy of its values in the local store, and by its
   * columns alone in the shared one, which would else have to parse the identity of every instance that ever ran.
   */
  search(
    query: ProcessInstanceRepositoryQuery,
    passOver?: (row: UnreadableProcessInstance) => void,
  ): Promise<ReadonlyArray<FoundProcessInstance>>;
  getRegistration(processInstanceId: string): Promise<OperateProcessRegistration | null>;
  /** The business keys of those of `instances` that have one. */
  readBusinessKeys(instances: readonly HostedInstance[]): Promise<BusinessKeyReading>;
  /** For each of `hosts` that holds called instances with exactly this key, the first of them. */
  findCalledWithBusinessKey(hosts: readonly string[], businessKey: string): Promise<readonly StoredBusinessKey[]>;
  recordObservation(
    processInstanceId: string,
    observation: OperateProcessObservation,
  ): Promise<void>;
}

/** The local store, whose list of incidents asks the engine for every open instance. */
export interface LocalProcessInstanceRepository extends ProcessInstanceRepository {
  /** At most `limit` registrations that are not closed and can be read, oldest first, from the one behind `after` on. */
  listNonclosed(limit: number, after?: OperateProcessRegistration): Promise<ReadonlyArray<OperateProcessRegistration>>;
  /** The instances not closed whose row cannot be read, which `listNonclosed` passes over. */
  listUnreadable(): Promise<ReadonlyArray<UnreadableRegistration>>;
}

/** Same semantic Process-instance identity was presented with different public bytes. */
export class ProcessInstanceIdentityIntegrityError extends Error {
  constructor(processInstanceId: string) {
    super(
      `Process instance ${processInstanceId} already has a different exact public identity`,
    );
    this.name = "ProcessInstanceIdentityIntegrityError";
  }
}

/** Durable index bytes or redundant filter columns do not decode to one exact fact. */
export class ProcessInstanceStoredValueError extends Error {
  constructor(cause?: unknown) {
    super("stored Process-instance identity is invalid or inconsistent", { cause });
    this.name = "ProcessInstanceStoredValueError";
  }
}
