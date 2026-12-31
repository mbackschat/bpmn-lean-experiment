import { useEffect } from "react";
import { hashKey, useQuery, useQueryClient } from "@tanstack/react-query";
import type { QueryKey } from "@tanstack/react-query";

import { readAgainAfterMs, useReadAgain } from "./read-again.ts";

export type KeptReading<Answer> = Readonly<{
  /** The last answer to this question, however many readings failed since, and `null` where none came. */
  shown: Answer | null;
  /** Why nothing is shown: `null` where something is, or where its first answer is still awaited. */
  failure: Error | null;
  /** What is shown is being read anew for whoever came to it. */
  isRefreshing: boolean;
  /** Since when `shown` could not be read again, once the page must tell it. */
  notReadSinceMs: number | null;
  readNow: () => void;
}>;

/**
 * What a page shows of one question, read anew whenever the reader comes to it (`isActive`). The last answer stays until the next one
 * is there and when none comes, which is then asked for again by itself. `question` holds all that tells one question from another,
 * so an answer never stands under another one: the version or the instance belongs into it.
 */
export function useKeptReading<Answer>(question: QueryKey, read: () => Promise<Answer>, isActive = true): KeptReading<Answer> {
  const client = useQueryClient();
  const reading = useQuery({ queryKey: question, queryFn: read, enabled: isActive, retry: false });
  const { data, dataUpdatedAt, error, isError, isFetching, refetch } = reading;
  const isShown = data !== undefined;
  const { isFailing } = useReadAgain({
    isOn: isActive && isShown && isError, afterMs: readAgainAfterMs.waiting, readAtMs: isShown ? dataUpdatedAt : null, failuresBefore: 1,
    read: async () => await refetch({ cancelRefetch: false, throwOnError: true }),
  });
  // Whoever leaves may act elsewhere, and a reading that began before would answer the return without that action.
  const key = hashKey(question);
  useEffect(() => isActive ? () => { void client.cancelQueries({ predicate: ({ queryHash }) => queryHash === key }); } : undefined, [client, isActive, key]);
  return {
    shown: isShown ? data : null,
    failure: isShown ? null : error,
    isRefreshing: isShown && isFetching && !isError,
    notReadSinceMs: isShown && isError && isFailing ? dataUpdatedAt : null,
    readNow: () => { void refetch(); },
  };
}
