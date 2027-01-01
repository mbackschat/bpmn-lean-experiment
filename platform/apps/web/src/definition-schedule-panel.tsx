import type { DeployedDefinitionVersion } from "@bpmn-lean/platform-contracts";
import { Button, ButtonVariant } from "@bpmn-lean/platform-ui-kit";

import type { DefinitionScheduleApiClient } from "./definition-schedule-api";
import { ScheduleCreationKind, scheduleCreation } from "./definition-schedule-creation.ts";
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
    schedules, unnamed, isListed, isKnownEmpty, listError, scheduleId, setScheduleId, page, pageFrom, isPlanned, isStoredOnly, select, busy, error, removed, refreshList, loadOccurrences, create, refresh, cancel,
  } = useDefinitionSchedules(api, definition, creation.kind === ScheduleCreationKind.Available);
  /* “Cancel” and “Remove from the list” act at once. The status and a pending cancellation decide an entry's text and buttons. */
  const clicks = useListClicks(
    isListed ? JSON.stringify([listError, error, removed, isPlanned, page?.occurrences]) : undefined,
    schedules.map((schedule): ListEntry => [schedule.scheduleId, JSON.stringify([schedule.status, "cancelling" in schedule && schedule.cancelling])]),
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
            onSelect={select}
            onLater={(from) => { void loadOccurrences(from); }}
            onFirst={() => { void loadOccurrences(null); }}
          />
          <Button type="submit" isPending={busy !== null} isDisabled={page?.selected == null} {...(isPlanned ? { "aria-disabled": true } : {})}>
            {busy === "create" ? "Creating…" : "Create schedule"}
          </Button>
          <div className={styles.waiting} role="status">
            {isPlanned ? <p>{isStoredOnly ? "A schedule for this date is stored. Read the message below before you count on it." : "The schedule for this date is created."} Choose another date to create a further one.</p> : null}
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
          {schedules.map((schedule) => (
            <DefinitionScheduleItem
              key={schedule.scheduleId}
              schedule={schedule}
              busy={busy !== null}
              working={busy === schedule.scheduleId}
              onRefresh={() => { void refresh(schedule); }}
              dropped={clicks.told(schedule.scheduleId)}
              onCancel={(click) => { if (clicks.takes(click, schedule.scheduleId)) void cancel(schedule); }}
            />
          ))}
        </ul>
      )}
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
