import type { WorkAuditPage } from "@bpmn-lean/platform-contracts";

import type {
  AuditRepository,
  AuthorizedAuditSearchRequest,
} from "./audit-contracts.js";
import { markedEvents } from "./history-entry.js";
import { decodeAuditCursor, encodeAuditCursor } from "./audit-cursor.js";

const maximumLimit = 100;

/** Projects an authorized self-audit query without exposing its insertion ordinal. */
export class AuditSearchService {
  constructor(private readonly repository: AuditRepository) {}

  async search(request: AuthorizedAuditSearchRequest, signal?: AbortSignal): Promise<WorkAuditPage> {
    requireRequest(request);
    const afterOrdinal = request.cursor === undefined
      ? undefined
      : decodeAuditCursor(request.cursor, request.order);
    const { entries, completeness } = await this.repository.search({
      actorId: request.actorId,
      ...(request.taskProcessInstanceId === undefined
        ? {}
        : { taskProcessInstanceId: request.taskProcessInstanceId }),
      ...(request.hostingProcessInstanceId === undefined
        ? {}
        : { hostingProcessInstanceId: request.hostingProcessInstanceId }),
      ...(request.actionKind === undefined ? {} : { actionKind: request.actionKind }),
      ...(request.order === undefined ? {} : { order: request.order }),
      ...(afterOrdinal === undefined ? {} : { afterOrdinal }),
      limit: request.limit + 1,
    }, signal);
    const page = entries.slice(0, request.limit);
    const last = page.at(-1);
    return {
      ...markedEvents(page),
      completeness,
      nextCursor: entries.length > page.length && last !== undefined ? encodeAuditCursor(last.ordinal, request.order) : null,
    };
  }
}

function requireRequest(request: AuthorizedAuditSearchRequest): void {
  if (typeof request.actorId !== "string" || request.actorId.length === 0) {
    throw new TypeError("audit actorId must be nonempty");
  }
  if (!Number.isSafeInteger(request.limit) || request.limit <= 0 || request.limit > maximumLimit) {
    throw new TypeError(`audit limit must be between 1 and ${maximumLimit}`);
  }
}
