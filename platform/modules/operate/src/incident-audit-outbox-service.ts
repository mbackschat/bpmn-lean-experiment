import { isUnreadableAuditEvent } from "@bpmn-lean/platform-contracts";

import type { IncidentAuditOutboxItem } from "./incident-contracts.js";
import { requireIncidentAuditDeliveryLimit } from "./incident-contracts.js";

export interface IncidentAuditOutboxRepository {
  listUndeliveredAuditEvents(limit?: number): Promise<ReadonlyArray<IncidentAuditOutboxItem>>;
  acknowledgeAuditEvent(eventId: string): Promise<void>;
}

export interface IncidentAuditSink {
  record(item: IncidentAuditOutboxItem): Promise<number>;
}

/** Delivers exact snapshots before acknowledging their Operate-owned outbox rows. */
export class IncidentActionAuditOutboxService {
  constructor(
    private readonly repository: IncidentAuditOutboxRepository,
    private readonly sink: IncidentAuditSink,
  ) {}

  /** Delivers every event. Throws an `isUnreadableAuditEvent` where one cannot be read: those before it are delivered then, and it waits with all behind it. */
  async reconcileAll(): Promise<void> {
    await this.#reconcile(undefined);
  }

  async reconcileBatch(limit: number): Promise<number> {
    return this.#reconcile(requireIncidentAuditDeliveryLimit(limit));
  }

  async #reconcile(limit: number | undefined): Promise<number> {
    let delivered = 0;
    for (;;) {
      const items = await this.repository.listUndeliveredAuditEvents(limit);
      for (const item of items) {
        await this.sink.record(item);
        await this.repository.acknowledgeAuditEvent(item.event.eventId);
        delivered += 1;
      }
      // A list can end before an event that cannot be read, so only an empty one tells that all are delivered.
      if (limit !== undefined || items.length === 0) return delivered;
    }
  }
}

/** Delivers up to an event that cannot be read, which holds back no action. The caller of `outbox` that shows the history hears of it instead. */
export async function deliverReadableEvents(outbox: Pick<IncidentActionAuditOutboxService, "reconcileAll">): Promise<void> {
  try {
    await outbox.reconcileAll();
  } catch (error: unknown) {
    if (!isUnreadableAuditEvent(error)) throw error;
  }
}
