import { useCallback, useEffect, useRef, useState } from "react";

import { DefinitionScheduleStatus, PublicApiErrorCode } from "@bpmn-lean/platform-contracts";
import type { DefinitionSchedule, DeployedDefinitionVersion } from "@bpmn-lean/platform-contracts";

import type { DefinitionScheduleApiClient } from "./definition-schedule-api.ts";
import { holdsItsDate } from "./definition-schedule-dates.ts";
import { occurrencePage, occurrencePageSize, type OccurrencePage } from "./definition-schedule-occurrences.ts";
import { DefinitionApiError } from "./definitions-api.ts";
import { useSpentPress } from "./use-spent-press.ts";

type SchedulesApi = Pick<DefinitionScheduleApiClient, "list" | "occurrences" | "create" | "get" | "cancel">;

/**
 * The schedules of one version and what may be done to them; the occurrences are read only where a schedule can be created. `onForbidden` is
 * told of a change that was refused because the person is not in the operations group.
 */
export function useDefinitionSchedules(api: SchedulesApi, definition: DeployedDefinitionVersion, available: boolean, onForbidden: () => void) {
  /** `null` until a list was answered: before that, nobody knows whether there are none. */
  const [listed, setListed] = useState<ReadonlyArray<DefinitionSchedule> | null>(null);
  const [unnamed, setUnnamed] = useState<number | undefined>(undefined);
  /** Apart from `error`, which every other request replaces, since what the list lacks stays unknown until it is read. */
  const [listError, setListError] = useState<string | null>(null);
  const [scheduleId, setScheduleId] = useState<string>(() => globalThis.crypto.randomUUID());
  const [page, setPage] = useState<OccurrencePage | null>(null);
  const [pageFrom, setPageFrom] = useState<string | null>(null);
  const [busy, setBusy] = useState<string | null>("list");
  const [error, setError] = useState<string | null>(null);
  const [removed, setRemoved] = useState<string | null>(null);
  const planned = useSpentPress();
  const [isStoredOnly, setStoredOnly] = useState(false);
  /** The entry that this page planned last. */
  const [plannedId, setPlannedId] = useState<string | null>(null);

  const ofDate = listed?.filter(({ dueAt }) => dueAt === page?.selected) ?? [];
  /** The planned start that has the chosen date already. A date takes only one at a time. */
  const holder = ofDate.find(holdsItsDate) ?? null;
  /** The entry that has the ID of the form, which stays with it for good, also once it is cancelled. */
  const idHolder = listed?.find((schedule) => schedule.scheduleId === scheduleId) ?? null;
  /** Whether the list shows by now that somebody cancelled what was planned here. */
  const isUndone = listed?.some((schedule) => schedule.scheduleId === plannedId && !holdsItsDate(schedule)) ?? false;
  // Once and not for as long as it is so, or the second click of the next double click would plan the date twice.
  useEffect(() => { if (isUndone) planned.again(); }, [isUndone]);

  /** Lists the occurrences due at or after `from`, the server's now when `null`, keeping a still-listed selection. */
  const loadOccurrences = useCallback(async (from: string | null) => {
    setBusy("occurrences");
    setError(null);
    try {
      const answer = await api.occurrences(definition, {
        ...(from === null ? {} : { from }),
        limit: occurrencePageSize,
      });
      setPage((current) => occurrencePage(answer.occurrences, current?.selected ?? null));
      setPageFrom(from);
    } catch (cause: unknown) {
      setError(errorMessage(cause));
    } finally {
      setBusy(null);
    }
  }, [api, definition]);

  const refreshList = useCallback(async () => {
    setBusy("list");
    setError(null);
    try {
      const response = await api.list(definition);
      setListed(response.schedules);
      setUnnamed(response.unnamed);
      setListError(null);
    } catch (cause: unknown) {
      setListError(errorMessage(cause));
    } finally {
      setBusy(null);
    }
  }, [api, definition]);

  const reading = useRef(Promise.resolve());
  useEffect(() => { reading.current = refreshList(); }, [refreshList]);
  // Who loses the right has just read why, and a list read anew would take that away. Who gets it back finds the form as it was.
  const lacksDates = available && page === null;
  useEffect(() => { if (lacksDates) void reading.current.then(() => loadOccurrences(null)); }, [loadOccurrences, lacksDates]);

  const replace = (schedule: DefinitionSchedule): void => { setListed((current) => replaceSchedule(current ?? [], schedule)); };

  /** Tells why `asked` failed. One that the engine does not have as stored is stored all the same, so its entry is read as it stands now; without that it stays as it was. */
  async function tellFailure(cause: unknown, asked: string): Promise<boolean> {
    setError(errorMessage(cause));
    const isForbidden = cause instanceof DefinitionApiError && cause.code === PublicApiErrorCode.Forbidden;
    if (isForbidden) onForbidden();
    if (isForbidden || (cause instanceof DefinitionApiError && cause.code === PublicApiErrorCode.Conflict)) {
      // The entry that stands against it may be another person's, which this list lacks. And what an earlier try did, whose answer was lost, a refusal of its repeat does not say.
      try {
        const { schedules, unnamed: damaged } = await api.list(definition);
        setListed(schedules);
        setUnnamed(damaged);
      } catch {
        // The refusal says more than a reading that failed after it.
      }
      return false;
    }
    if (!(cause instanceof DefinitionApiError) || (cause.code !== PublicApiErrorCode.ScheduleIdTaken && cause.code !== PublicApiErrorCode.ScheduleNotInForce)) return false;
    try {
      replace(await api.get(definition, asked));
    } catch {
      // The refusal says more than a reading that failed after it.
    }
    return true;
  }

  /** Plans the chosen date, and tells whether it is planned. */
  async function create(): Promise<boolean> {
    const dueAt = page?.selected ?? null;
    if (dueAt === null || holder !== null || idHolder !== null || planned.refuses(dueAt)) return false;
    setBusy("create");
    setError(null);
    try {
      const answer = await api.create(definition, scheduleId, { dueAt });
      replace(answer);
      // The ID belonged to a start that was cancelled, so nothing was planned: the form keeps it, and the page says whose it is.
      if (!holdsItsDate(answer)) return false;
      planned.spend(dueAt);
      setPlannedId(scheduleId);
      setStoredOnly(false);
      setScheduleId(globalThis.crypto.randomUUID());
      return true;
    } catch (cause: unknown) {
      if (!await tellFailure(cause, scheduleId)) return false;
      // It is stored, so the date is planned: a further press would only replace what was just told.
      planned.spend(dueAt);
      setPlannedId(scheduleId);
      setStoredOnly(true);
      setScheduleId(globalThis.crypto.randomUUID());
      return true;
    } finally {
      setBusy(null);
    }
  }

  async function refresh(schedule: DefinitionSchedule): Promise<void> {
    setBusy(schedule.scheduleId);
    setError(null);
    try {
      replace(await api.get(definition, schedule.scheduleId));
    } catch (cause: unknown) {
      setError(errorMessage(cause));
    } finally {
      setBusy(null);
    }
  }

  async function cancel(schedule: DefinitionSchedule): Promise<void> {
    setBusy(schedule.scheduleId);
    setError(null);
    setRemoved(null);
    // What the list tells of the date holds from here on: once the cancellation is confirmed, it can be planned again.
    planned.again();
    try {
      const answer = await api.cancel(definition, schedule.scheduleId);
      if (answer.status === DefinitionScheduleStatus.OutcomeUnknown) {
        setListed((items) => (items ?? []).filter(({ scheduleId: listedId }) => listedId !== answer.scheduleId));
        setRemoved(answer.scheduleId);
      } else {
        replace(answer);
      }
    } catch (cause: unknown) {
      await tellFailure(cause, schedule.scheduleId);
    } finally {
      setBusy(null);
    }
  }

  return {
    schedules: listed ?? [], unnamed,
    /** Whether the list was answered and has none, and nothing the page tells beside it could mean otherwise. */
    isKnownEmpty: listed?.length === 0 && unnamed === undefined && listError === null && error === null && busy !== "list",
    listError, scheduleId, setScheduleId, page, pageFrom, holder, idHolder,
    /** A cancelled start of the chosen date, where no other has it. */
    freed: holder === null ? ofDate[0] ?? null : null,
    /** Whether the chosen date has just been planned, so that its button takes no press. */
    isPlanned: page !== null && page.selected !== null && planned.isSpentOn(page.selected),
    /** Whether the plan of that date is stored without standing in the engine. */
    isStoredOnly,
    select: (dueAt: string) => {
      if (dueAt !== page?.selected) planned.again();
      setPage((current) => current === null ? current : { ...current, selected: dueAt });
    },
    busy, error, removed, refreshList, loadOccurrences, create, refresh, cancel,
  };
}

function replaceSchedule(
  schedules: ReadonlyArray<DefinitionSchedule>,
  replacement: DefinitionSchedule,
): ReadonlyArray<DefinitionSchedule> {
  return [
    ...schedules.filter(({ scheduleId }) => scheduleId !== replacement.scheduleId),
    replacement,
  ].sort((left, right) => compareCodePoints(left.scheduleId, right.scheduleId));
}

function compareCodePoints(left: string, right: string): number {
  const leftPoints = Array.from(left, (value) => value.codePointAt(0) ?? 0);
  const rightPoints = Array.from(right, (value) => value.codePointAt(0) ?? 0);
  const length = Math.min(leftPoints.length, rightPoints.length);
  for (let index = 0; index < length; index += 1) {
    const difference = (leftPoints[index] ?? 0) - (rightPoints[index] ?? 0);
    if (difference !== 0) {
      return difference;
    }
  }
  return leftPoints.length - rightPoints.length;
}

function errorMessage(error: unknown): string {
  return error instanceof Error ? error.message : "Unknown platform failure";
}
