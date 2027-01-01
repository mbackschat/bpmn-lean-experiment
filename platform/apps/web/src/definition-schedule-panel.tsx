import { DefinitionScheduleStatus } from "@bpmn-lean/platform-contracts";
import type { DefinitionSchedule, DeployedDefinitionVersion } from "@bpmn-lean/platform-contracts";
import { Button, ButtonVariant, ConfirmationDialog } from "@bpmn-lean/platform-ui-kit";
import { useState } from "react";

import type { DefinitionScheduleApiClient } from "./definition-schedule-api";
import { ScheduleCreationKind, scheduleCreation } from "./definition-schedule-creation.ts";
import { holdsItsDate, plansByDate } from "./definition-schedule-dates.ts";
import { DefinitionScheduleItem } from "./definition-schedule-item.tsx";
import { OccurrencePicker } from "./definition-schedule-occurrence-picker.tsx";
import styles from "./definition-schedule-panel.module.css";
import { UnnamedEntries } from "./unnamed-entries.tsx";
import { useDefinitionSchedules } from "./use-definition-schedules.ts";
import { useListClicks } from "./use-spent-press.ts";
import type { ListEntry } from "./use-spent-press.ts";

export type DefinitionSchedulePanelProps = Readonly<{
  api: DefinitionScheduleApiClient;
  definition: DeployedDefinitionVersion;
}>;

export function DefinitionSchedulePanel({
  api,
  definition,
}: DefinitionSchedulePanelProps) {
  const timerStarts = definition.startCapabilities.timerStarts;
  const creation = scheduleCreation(timerStarts);
  const {
    schedules, unnamed, isListed, isKnownEmpty, listError, scheduleId, setScheduleId, page, pageFrom, holder, idHolder, freed, isPlanned, isStoredOnly, select, busy, error, removed, refreshList, loadOccurrences, create, refresh, cancel,
  } = useDefinitionSchedules(api, definition, creation.kind === ScheduleCreationKind.Available);
  /** The start whose cancellation waits for the person's word. */
  const [asked, setAsked] = useState<DefinitionSchedule | null>(null);
  const plans = plansByDate(schedules);
  /* “Remove from the list” acts at once, and “Cancel” asks about its own entry. The status, a pending cancellation and the place decide an entry's text and buttons. */
  const clicks = useListClicks(
    isListed ? JSON.stringify([listError, error, removed, isPlanned, page?.occurrences]) : undefined,
    plans.map(({ schedule, place }): ListEntry => [schedule.scheduleId, JSON.stringify([schedule.status, "cancelling" in schedule && schedule.cancelling, place])]),
  );

  return (
    <section className={styles.panel} aria-labelledby="schedule-heading">
      <div className={styles.heading}>
        <div>
          <p className={styles.eyebrow}>Exact-version Timer Start</p>
          <h2 id="schedule-heading">Definition schedules</h2>
          <p>
            Every schedule remains bound to {definition.processId}, version {definition.version}.
          </p>
        </div>
        <Button
          variant={ButtonVariant.Secondary}
          isPending={busy !== null}
          onPress={() => { void refreshList(); }}
        >
          {busy === "list" ? "Refreshing…" : "Refresh schedules"}
        </Button>
      </div>

      <div className={styles.capabilities} aria-label="Published Timer Start capabilities">
        {timerStarts.length === 0 ? (
          <p>This exact version publishes no Timer Start capability.</p>
        ) : timerStarts.map((timerStart) => (
          <dl key={timerStart.startEventId}>
            <div>
              <dt>Start Event</dt>
              <dd><code>{timerStart.startEventId}</code></dd>
            </div>
            <div>
              <dt>Duration</dt>
              <dd>{timerStart.durationMs === null ? "Unresolved by the engine" : `${timerStart.durationMs} ms`}</dd>
            </div>
          </dl>
        ))}
      </div>

      {creation.kind === ScheduleCreationKind.Available ? (
        <form className={styles.form} onSubmit={(event) => { event.preventDefault(); void create(); }}>
          <label>
            Schedule ID
            <input
              name="scheduleId"
              type="text"
              value={scheduleId}
              onChange={(event) => { setScheduleId(event.currentTarget.value); }}
              required
            />
          </label>
          <OccurrencePicker
            page={page}
            paged={pageFrom !== null}
            busy={busy !== null}
            markOf={(dueAt) => schedules.some((schedule) => schedule.dueAt === dueAt && holdsItsDate(schedule)) ? "already planned" : null}
            onSelect={select}
            onLater={(from) => { void loadOccurrences(from); }}
            onFirst={() => { void loadOccurrences(null); }}
          />
          <Button type="submit" isPending={busy !== null} isDisabled={page?.selected == null} {...(isPlanned || holder !== null || idHolder !== null ? { "aria-disabled": true } : {})}>
            {busy === "create" ? "Creating…" : "Create schedule"}
          </Button>
          <div className={styles.waiting} role="status">
            {isPlanned ? (
              <p>{isStoredOnly ? "A schedule for this date is stored. Read the message below before you count on it." : "The schedule for this date is created."} Choose another date to create a further one.</p>
            ) : holder !== null && "cancelling" in holder && holder.cancelling ? (
              <p>
                The planned start <code>{holder.scheduleId}</code> still has this date, since its cancellation is not confirmed yet. Refresh it in the list below. Once
                it is told as cancelled, the date can be planned again.
              </p>
            ) : holder !== null ? (
              <p>
                This version already has the planned start <code>{holder.scheduleId}</code> for this date, and a date takes only one. The list below tells how it
                stands. If somebody may have cancelled it since, choose “Refresh schedules”. To plan a further one, choose another date.
              </p>
            ) : idHolder !== null ? (
              <p>
                Nothing is planned with this ID: it belongs to the {holdsItsDate(idHolder) ? "" : "cancelled "}planned start for <time dateTime={idHolder.dueAt}>{idHolder.dueAt}</time> and
                stays with it. Enter another ID to plan the chosen date.
              </p>
            ) : freed === null ? null : (
              <p>The planned start <code>{freed.scheduleId}</code> for this date was cancelled. You can plan the date again.</p>
            )}
          </div>
        </form>
      ) : <ScheduleCreationNotice creation={creation.kind} />}

      {[listError, error].map((told, index) => told === null ? null : <p key={index} className={styles.error} role="alert">{told}</p>)}
      {removed === null ? null : (
        <p className={styles.notice} role="status">
          Schedule <code>{removed}</code> was removed from the list. It is not known whether it started an instance.
        </p>
      )}
      <UnnamedEntries count={unnamed} one="schedule" many="schedules">Whether it starts its instance cannot be seen here.</UnnamedEntries>
      {isKnownEmpty ? <p className={styles.empty}>No schedules exist for this exact definition version.</p> : null}
      {schedules.length === 0 ? null : (
        <ul className={styles.list} aria-label="Definition schedules">
          {plans.map(({ schedule, place }) => (
            <DefinitionScheduleItem
              key={schedule.scheduleId}
              schedule={schedule}
              place={place}
              busy={busy !== null}
              working={busy === schedule.scheduleId}
              onRefresh={() => { void refresh(schedule); }}
              dropped={clicks.told(schedule.scheduleId)}
              onCancel={(click) => {
                if (!clicks.takes(click, schedule.scheduleId)) return;
                if (schedule.status === DefinitionScheduleStatus.OutcomeUnknown) void cancel(schedule);
                else setAsked(schedule);
              }}
            />
          ))}
        </ul>
      )}
      <ConfirmationDialog
        cancelLabel="Keep it planned"
        confirmLabel="Cancel planned start"
        isOpen={asked !== null}
        title="Cancel this planned start?"
        onCancel={() => { setAsked(null); }}
        onConfirm={() => {
          setAsked(null);
          if (asked !== null) void cancel(asked);
        }}
      >
        <p style={{ overflowWrap: "anywhere" }}>
          Planned start <code>{asked?.scheduleId}</code> of {definition.processId}, version {String(definition.version)}, for <time dateTime={asked?.dueAt}>{asked?.dueAt}</time>.
        </p>
        <p>Once its cancellation is confirmed, it starts no instance on this date, and the date can be planned again with another ID.</p>
        <p>If the timer of the process itself is active, it still starts an instance on this date. Operations, Timers, shows whether it is.</p>
      </ConfirmationDialog>
    </section>
  );
}

function ScheduleCreationNotice({
  creation,
}: Readonly<{ creation: Exclude<ScheduleCreationKind, typeof ScheduleCreationKind.Available> }>) {
  switch (creation) {
    case ScheduleCreationKind.NoTimerStart:
      return null;
    case ScheduleCreationKind.MultipleTimerStarts:
      return (
        <p className={styles.notice}>
          Creation is unavailable because this version publishes multiple Timer Start capabilities.
        </p>
      );
  }
}
