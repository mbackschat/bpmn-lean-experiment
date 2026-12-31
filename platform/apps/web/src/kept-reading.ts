import { useEffect } from "react";
import { hashKey, useQuery, useQueryClient } from "@tanstack/react-query";
import type { QueryKey } from "@tanstack/react-query";

import { readAgainAfterMs, useReadAgain } from "./read-again.ts";
import { isRefusedReading } from "./refused-reading.ts";

export type KeptReading<Answer> = Readonly<{
  /** The last answer to this question, however many readings failed since, and `null` where none came. */
  shown: Answer | null;
  /** Why nothing is shown: `null` where something is, or where its first answer is still awaited. */
  failure: Error | null;
  /** The failure is the platform's own refusal, whose words are the reason to tell. */
  isRefused: boolean;
  /** What is shown is being read anew for whoever came to it. */
  isRefreshing: boolean;
  /** Since when `shown` is as it is, where it is old and being read anew. It is told in the place of `isRefreshing`. */
  oldSinceMs: number | null;
  /** Since when `shown` could not be read again, once the page must tell it. */
  notReadSinceMs: number | null;
  readNow: () => void;
}>;

/**
 * What a page shows of one question, read anew whenever the reader comes to it (`isActive`). The last answer stays until the next one
 * is there and when none comes, which is then asked for again by itself. A refusal is an answer: it takes the last one away, and is asked
 * about again when the reader comes back. `question` holds all that tells one question from another, so an answer never stands under
 * another one: the version or the instance belongs into it.
 */
export function useKeptReading<Answer extends object>(question: QueryKey, read: () => Promise<Answer>, isActive = true): KeptReading<Answer> {
  const client = useQueryClient();
  const reading = useQuery({ queryKey: question, queryFn: async () => await answerOf(read), enabled: isActive, retry: false });
  const { data, dataUpdatedAt, error, isError, isFetching, refetch } = reading;
  const shown = data !== undefined && "answer" in data ? data.answer : null;
  const refusal = data !== undefined && "refusal" in data ? data.refusal : null;
  const isShown = shown !== null;
  const { isFailing, isReadingOld } = useReadAgain({
    isOn: isActive && data !== undefined && isError, afterMs: readAgainAfterMs.waiting, readAtMs: isShown ? dataUpdatedAt : null, failuresBefore: 1,
    isReading: isFetching,
    read: async () => await refetch({ cancelRefetch: false, throwOnError: true }),
  });
  // Whoever leaves may act elsewhere, and a reading that began before would answer the return without that action.
  const key = hashKey(question);
  useEffect(() => isActive ? () => { void client.cancelQueries({ predicate: ({ queryHash }) => queryHash === key }); } : undefined, [client, isActive, key]);
  return {
    shown,
    failure: isShown ? null : refusal ?? error,
    isRefused: refusal !== null,
    isRefreshing: isShown && isFetching && !isError && !isReadingOld,
    oldSinceMs: isReadingOld && !isError ? dataUpdatedAt : null,
    notReadSinceMs: isShown && isError && isFailing ? dataUpdatedAt : null,
    readNow: () => { void refetch(); },
  };
}

type Kept<Answer> = Readonly<{ answer: Answer } | { refusal: Error }>;

async function answerOf<Answer>(read: () => Promise<Answer>): Promise<Kept<Answer>> {
  try {
    return { answer: await read() };
  } catch (cause: unknown) {
    if (isRefusedReading(cause)) return { refusal: cause };
    throw cause;
  }
}
