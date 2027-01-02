import { useCallback, useRef, useState } from "react";

import { letsMoreGo, PublicApiErrorCode } from "@bpmn-lean/platform-contracts";
import type { HistoryDeletionWish, PublicHistoryDeletion } from "@bpmn-lean/platform-contracts";

import { wishNow } from "./history-deletion-texts.ts";
import type { HistoryDeletionSetting } from "./history-deletion-texts.ts";
import { IncidentOperationsApiError } from "./incident-operations-api.ts";
import type { IncidentOperationsApi } from "./incident-operations-api.ts";
import { usePagePart } from "./page-part.ts";
import type { PartView } from "./page-part.ts";

export type HistoryDeletionView = PartView<PublicHistoryDeletion>;

/** Reads the setting and the count beside the incidents: neither reading waits for the other or fails with it. */
export function useHistoryDeletion(api: Pick<IncidentOperationsApi, "readHistoryDeletion">) {
  return usePagePart(useCallback(async () => await api.readHistoryDeletion(), [api]));
}

/** A change that follows the setting which the person saw, so that it never takes back what somebody else did meanwhile. */
type Change = Readonly<{ revision: number; wish: HistoryDeletionWish }>;

export type HistoryDeletionChanges = Readonly<{
  busy: boolean;
  notice: Readonly<{ text: string; isFailure: boolean }> | null;
  /** The change that the person is asked about, since it lets more go than before. */
  asked: Change | null;
  /** Makes the change, or asks first. */
  want: (setting: HistoryDeletionSetting, wish: HistoryDeletionWish) => void;
  answer: (isConfirmed: boolean) => void;
}>;

/** One change at a time. The page is read again before its result is told. */
export function useHistoryDeletionChanges(api: Pick<IncidentOperationsApi, "changeHistoryDeletion">, readAgain: () => Promise<unknown>): HistoryDeletionChanges {
  const [busy, setBusy] = useState(false);
  const [notice, setNotice] = useState<HistoryDeletionChanges["notice"]>(null);
  const [asked, setAsked] = useState<Change | null>(null);
  const isSending = useRef(false);
  const send = async ({ revision, wish }: Change): Promise<void> => {
    if (isSending.current) return;
    isSending.current = true;
    setBusy(true);
    setNotice(null);
    let next: HistoryDeletionChanges["notice"];
    try {
      await api.changeHistoryDeletion(revision, wish);
      next = { text: "The setting is changed.", isFailure: false };
    } catch (cause: unknown) {
      next = { text: failureText(cause), isFailure: true };
    }
    await readAgain();
    isSending.current = false;
    setBusy(false);
    setNotice(next);
  };
  return {
    busy, notice, asked,
    want: (setting, wish) => {
      const change = { revision: (setting.changes[0]?.revision ?? 0) + 1, wish };
      if (letsMoreGo(wishNow(setting), wish)) setAsked(change);
      else void send(change);
    },
    answer: (isConfirmed) => {
      setAsked(null);
      if (isConfirmed && asked !== null) void send(asked);
    },
  };
}

function failureText(cause: unknown): string {
  if (!(cause instanceof IncidentOperationsApiError) || cause.status >= 500) return "It is not known whether the setting was changed. The page shows what the platform has now.";
  switch (cause.code) {
    case PublicApiErrorCode.Conflict:
      return "Nothing was changed, because somebody else changed the setting meanwhile. The page shows it now.";
    case PublicApiErrorCode.DeletionNotAvailable:
      return "Nothing was changed, because this release cannot delete instances yet.";
    default:
      return `Nothing was changed. ${cause.message}`;
  }
}
