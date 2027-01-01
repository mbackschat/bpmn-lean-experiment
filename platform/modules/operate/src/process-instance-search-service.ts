import {
  decodeProcessInstanceSearchRequest,
  DiagnosedFailure,
  FailureDiagnosis,
} from "@bpmn-lean/platform-contracts";
import type {
  ListedInstanceBusinessKeys,
  ListedInstanceStarter,
  ProcessInstanceSearchPage,
  ProcessInstanceSearchRequest,
  PublicProcessInstanceIdentity,
} from "@bpmn-lean/platform-contracts";

import type {
  ProcessInstanceRepository,
  ProcessInstanceRepositoryQuery,
  UnreadableProcessInstance,
} from "./contracts.js";
import type {
  ConfirmedProcessStart,
} from "./incident-contracts.js";
import { leftOutInstance, snapshotProcessInstanceIdentity } from "./process-instance-values.js";

const defaultLimit = 50;
const cursorPrefix = "v1.";
const canonicalPositiveInteger = /^[1-9][0-9]*$/u;

/** Given for a person who may see business keys, or who started an instance, with who is told of what could not be read of them. */
export type MemberShown = Readonly<{ reportUnread(failure: DiagnosedFailure): void }>;

/**
 * Tells who started instances, by their IDs: a name, or `null` for nobody. One that is missing in the answer has no starter that is
 * known, and one that cannot be read is missing, too, and goes to `reportUnreadable`.
 */
export type InstanceStarters = Readonly<{
  startersOf(processInstanceIds: readonly string[], reportUnreadable: (error: unknown) => void): Promise<ReadonlyMap<string, string | null>>;
}>;

/** Records and searches the exact confirmed-start registry without adding state. */
export class ProcessInstanceSearchService {
  /** `reportDamaged` is told at every reading of each instance that the list only counts, since its own record is damaged. */
  constructor(
    private readonly repository: ProcessInstanceRepository, private readonly reportDamaged: (failure: DiagnosedFailure) => void,
    private readonly starters: InstanceStarters,
  ) {}

  /** Structural publisher port consumed by definitions without a module import. */
  async recordConfirmedProcessInstance(
    publication: ConfirmedProcessStart,
  ): Promise<void> {
    await this.repository.recordConfirmed({
      instance: snapshotProcessInstanceIdentity(publication.instance),
      locator: publication.locator,
      ...(publication.businessKey === undefined ? {} : { businessKey: publication.businessKey }),
    });
  }

  /**
   * Returns at most 50 by default or the requested maximum of 100 exact identities, with their business keys only where `keys` is
   * given, and who started them only where `starters` is. A search by a key without it is refused before anything is read. A damaged one is counted in its place, and the look
   * for exactly this one fails, since it must not say that there is none.
   */
  async searchProcessInstances(
    request: ProcessInstanceSearchRequest,
    keys?: MemberShown,
    starters?: MemberShown,
  ): Promise<ProcessInstanceSearchPage> {
    const decoded = decodeProcessInstanceSearchRequest(request);
    if (decoded.businessKey !== undefined && keys === undefined) throw new TypeError("a search by a business key needs the right to see it");
    const limit = decoded.limit ?? defaultLimit;
    const passedOver: UnreadableProcessInstance[] = [];
    const rows = await this.repository.search(repositoryQuery(
      decoded,
      limit + 1,
    ), decoded.processInstanceId === undefined ? (row) => { passedOver.push(row); } : undefined);
    const ordinals = [...rows, ...passedOver].map(({ ordinal }) => ordinal).toSorted((left, right) => right - left);
    const hasMore = ordinals.length > limit;
    // The page ends here for the damaged rows, too, so that each is counted on one page only.
    const lastOrdinal = ordinals.slice(0, limit).at(-1) ?? 0;
    const damaged = passedOver.filter(({ ordinal }) => ordinal >= lastOrdinal);
    for (const row of damaged) this.#report(row);
    const pageRows = rows.filter(({ ordinal }) => ordinal >= lastOrdinal);
    const businessKeys = keys === undefined ? null : await this.#keysOf(pageRows.map(({ instance }) => instance.processInstanceId), decoded.businessKey, keys);
    const startedBy = starters === undefined ? null : await this.#startersOf(pageRows.map(({ instance }) => instance.processInstanceId), starters);
    return {
      instances: pageRows.map(({ instance }) =>
        snapshotProcessInstanceIdentity(instance)
      ),
      takenUp: pageRows.filter(({ takenUp }) => takenUp).map(({ instance }) => instance.processInstanceId),
      released: pageRows.flatMap(({ instance, released }) => released === null ? [] : [{
        processInstanceId: instance.processInstanceId, releasedAt: new Date(released.recordedAtEpochMs).toISOString(),
        lastReadAt: released.lastReadAtEpochMs === null ? null : new Date(released.lastReadAtEpochMs).toISOString(),
      }]),
      ...(businessKeys === null ? {} : { businessKeys }),
      ...(startedBy === null ? {} : { startedBy }),
      ...(damaged.length === 0 ? {} : { unnamed: damaged.length }),
      nextCursor: hasMore ? encodeCursor(lastOrdinal) : null,
    };
  }

  #report({ processInstanceId, cause }: UnreadableProcessInstance): void {
    this.reportDamaged(leftOutInstance(FailureDiagnosis.InstanceRecordDamaged, processInstanceId, cause));
  }

  /** Says of none who started it where nothing of that can be read, and the list goes on. What could not be read is reported once for the page. */
  async #startersOf(listed: readonly string[], { reportUnread }: MemberShown): Promise<readonly ListedInstanceStarter[]> {
    const unread: unknown[] = [];
    let known: ReadonlyMap<string, string | null> = new Map();
    try {
      known = await this.starters.startersOf(listed, (error) => { unread.push(error); });
    } catch (error: unknown) {
      unread.push(error);
    }
    if (unread.length > 0) reportUnread(new DiagnosedFailure(FailureDiagnosis.StartersUnreadable, { cause: unread[0] }));
    return listed.flatMap((processInstanceId) => {
      const person = known.get(processInstanceId);
      return person === undefined ? [] : [{ processInstanceId, person }];
    });
  }

  /** `null` where the keys cannot be read: they only help to recognize an instance, and the list goes on without them. */
  async #keysOf(listed: readonly string[], searched: string | undefined, { reportUnread }: MemberShown): Promise<readonly ListedInstanceBusinessKeys[] | null> {
    try {
      const { keys, damaged } = await this.repository.readBusinessKeys(listed.map((id) => ({ hostingProcessInstanceId: id, processInstanceId: id })));
      if (damaged > 0) reportUnread(new DiagnosedFailure(FailureDiagnosis.BusinessKeysUnreadable));
      const own = new Map(keys.map(({ processInstanceId, businessKey }) => [processInstanceId, businessKey]));
      const others = searched === undefined ? [] : listed.filter((id) => own.get(id) !== searched);
      const called = new Map(searched === undefined || others.length === 0 ? [] : (await this.repository.findCalledWithBusinessKey(others, searched))
        .map(({ hostingProcessInstanceId, processId, businessKey }) => [hostingProcessInstanceId, { processId, businessKey }]));
      return listed.flatMap((processInstanceId) => {
        const businessKey = own.get(processInstanceId);
        const held = called.get(processInstanceId);
        return businessKey === undefined && held === undefined ? [] : [{
          processInstanceId, ...(businessKey === undefined ? {} : { businessKey }), ...(held === undefined ? {} : { called: held }),
        }];
      });
    } catch (cause: unknown) {
      reportUnread(new DiagnosedFailure(FailureDiagnosis.BusinessKeysUnreadable, { cause }));
      return null;
    }
  }
}

function repositoryQuery(
  request: ProcessInstanceSearchRequest,
  limit: number,
): ProcessInstanceRepositoryQuery {
  return {
    ...(request.processInstanceId === undefined
      ? {}
      : { processInstanceId: request.processInstanceId }),
    ...(request.processId === undefined
      ? {}
      : { processId: request.processId }),
    ...(request.version === undefined ? {} : { version: request.version }),
    ...(request.sourceSha256 === undefined
      ? {}
      : { sourceSha256: request.sourceSha256 }),
    ...(request.businessKey === undefined ? {} : { businessKey: request.businessKey }),
    ...(request.cursor === undefined
      ? {}
      : { beforeOrdinal: decodeCursor(request.cursor) }),
    limit,
  };
}

function encodeCursor(ordinal: number): string {
  requirePositiveSafeInteger(ordinal, "ordinal");
  return cursorPrefix + Buffer.from(String(ordinal), "utf8").toString("base64url");
}

function decodeCursor(cursor: string): number {
  if (!cursor.startsWith(cursorPrefix)) {
    throw new TypeError("cursor has an unsupported version");
  }
  const payload = cursor.slice(cursorPrefix.length);
  let decoded: string;
  try {
    decoded = Buffer.from(payload, "base64url").toString("utf8");
  } catch (error: unknown) {
    throw new TypeError("cursor payload is invalid", { cause: error });
  }
  if (
    !canonicalPositiveInteger.test(decoded) ||
    Buffer.from(decoded, "utf8").toString("base64url") !== payload
  ) {
    throw new TypeError("cursor payload is not a canonical ordinal");
  }
  const ordinal = Number(decoded);
  requirePositiveSafeInteger(ordinal, "cursor ordinal");
  return ordinal;
}

function requirePositiveSafeInteger(value: unknown, label: string): number {
  if (typeof value !== "number" || !Number.isSafeInteger(value) || value <= 0) {
    throw new TypeError(`${label} must be a positive safe integer`);
  }
  return value;
}
