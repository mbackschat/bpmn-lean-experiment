import { DefinitionScheduleStatus } from "@bpmn-lean/platform-contracts";
import type { DefinitionSchedule } from "@bpmn-lean/platform-contracts";
import { Button, ButtonVariant } from "@bpmn-lean/platform-ui-kit";
import type { ReactNode } from "react";

import { useHasPassed } from "./answer-age.ts";
import styles from "./definition-schedule-panel.module.css";
import { PlanPlace } from "./definition-schedule-dates.ts";
import { refusedDateMessage } from "./start-refusal.ts";

export type DefinitionScheduleItemProps = Readonly<{
  schedule: DefinitionSchedule;
  place: PlanPlace;
  busy: boolean;
  /** Whether the running request is this schedule's. */
  working: boolean;
  onRefresh: () => void;
  /** Told the click, since a button of a further entry may have just moved to where it was made. */
  onCancel: (click: Readonly<{ detail: number; timeStamp: number }>) => void;
  /** What is told of a click that was not taken. */
  dropped?: ReactNode;
}>;

/** A date fires with its next whole second, and the engine needs a moment to answer it. */
const answeredWithinMs = 60_000;

/** What a person reads for the status. */
function label(schedule: DefinitionSchedule): string {
  switch (schedule.status) {
    case DefinitionScheduleStatus.OutcomeUnknown:
      return "Outcome no longer known";
    case DefinitionScheduleStatus.IdTaken:
      return schedule.cancelling ? "Cancelled, but its ID is in use" : "ID already in use";
    case DefinitionScheduleStatus.Unserved:
      return schedule.cancelling ? "Cancelled, but not confirmed" : "Not taken by the engine";
    case DefinitionScheduleStatus.Unconfirmed:
      return schedule.cancelling ? "Cancelled, but not confirmed" : "Not confirmed";
    default:
      return schedule.status;
  }
}

/** One schedule with what may be done to it. */
export function DefinitionScheduleItem({ schedule, place, busy, working, onRefresh, onCancel, dropped = null }: DefinitionScheduleItemProps) {
  const outcomeUnknown = schedule.status === DefinitionScheduleStatus.OutcomeUnknown;
  const isUnanswered = useHasPassed(schedule.status === DefinitionScheduleStatus.Scheduled ? Date.parse(schedule.dueAt) + answeredWithinMs : undefined);
  const hasPassed = useHasPassed(place === PlanPlace.Freed ? Date.parse(schedule.dueAt) : undefined);
  const canCancel = schedule.status === DefinitionScheduleStatus.Scheduled || ("cancelling" in schedule && !schedule.cancelling);
  return (
    <li className={place === PlanPlace.Earlier ? styles.earlier : undefined}>
      <div className={styles.identity}>
        <strong>{label(schedule)}</strong>
        <code>{schedule.scheduleId}</code>
      </div>
      <dl className={styles.facts}>
        <div>
          <dt>Due</dt>
          <dd><time dateTime={schedule.dueAt}>{schedule.dueAt}</time></dd>
        </div>
        <div>
          <dt>Timer Start</dt>
          <dd><code>{schedule.timerStart.startEventId}</code></dd>
        </div>
        {schedule.status === DefinitionScheduleStatus.Refused ? (
          <div>
            <dt>Engine refusal</dt>
            <dd><code>{schedule.refusal}</code></dd>
          </div>
        ) : null}
        {schedule.status === DefinitionScheduleStatus.Started ? (
          <div>
            <dt>Process instance</dt>
            <dd>
              <code>{schedule.instance.processInstanceId}</code>
              <span>{schedule.instance.definition.processId}, version {schedule.instance.definition.version}</span>
            </dd>
          </div>
        ) : null}
      </dl>
      {schedule.status === DefinitionScheduleStatus.Refused ? <p className={styles.hint}>{refusedDateMessage(schedule.refusal, "planned", schedule.refusalReason)}</p> : null}
      {isUnanswered ? (
        <p className={styles.hint}>
          Its date has passed, and the engine has not said yet whether an instance started. Refresh to ask again. If it is still so after some minutes, tell whoever runs the platform.
        </p>
      ) : null}
      {outcomeUnknown ? (
        <p className={styles.hint}>
          Its date has passed, and the engine no longer holds anything that tells whether it started an instance.
        </p>
      ) : null}
      {schedule.status === DefinitionScheduleStatus.IdTaken ? (
        <p className={styles.hint}>
          The engine does not have this start, because one with the same ID is already planned there for the same process and version number, by another
          installation on the same engine or by an earlier one of your own, as from before an update. That one can stay there even after its date, so ask whoever
          runs the platform to end it.{" "}
          {schedule.cancelling
            ? "Its cancellation is stored, so it is not planned later either. It stays in this list at least until the ID is free."
            : "Until then, do not count on its date: start the process by hand, or plan another date with another ID. Cancel keeps it from being planned once the ID is free, and it stays in this list at least until then."}
          {" "}Where it was planned in the engine before, the list of Process instances tells whether it began one.
        </p>
      ) : null}
      {schedule.status === DefinitionScheduleStatus.Unserved ? (
        <p className={styles.hint}>
          The engine has not taken this start, because it lacks something that this version of the process needs. So it starts nothing. Tell whoever runs the
          platform, whose log says more. Once the engine has what it needs, Refresh plans the start if its date is still to come. Do not count on the date until
          this entry says scheduled.
        </p>
      ) : null}
      {schedule.status === DefinitionScheduleStatus.Unconfirmed ? (
        <p className={styles.hint}>
          What the engine has does not fit what is stored here, so nobody can say whether {schedule.cancelling ? "the cancellation took effect or the process still starts at this date" : "the process starts at this date"}.
          Tell whoever runs the platform, whose log says more. Before you start the process by hand, look in the list of Process instances whether it began one.{" "}
          {schedule.cancelling
            ? "Its cancellation is stored. Refresh tells whether it is confirmed by now."
            : "Cancel stores the cancellation, which can stay unconfirmed as well until that is repaired."}
        </p>
      ) : null}
      {place === PlanPlace.Earlier ? (
        <p className={styles.hint}>An earlier plan for this date, which was cancelled. The entry above for the same date counts.</p>
      ) : place === PlanPlace.Freed && !hasPassed ? (
        <p className={styles.hint}>
          No start is planned for this date now. You can plan it again above. If the timer of the process is active, it still starts an instance then.
        </p>
      ) : null}
      <div className={styles.actions}>
        <Button
          variant={ButtonVariant.Secondary}
          isPending={busy}
          onPress={onRefresh}
        >
          {working ? "Working…" : "Refresh"}
        </Button>
        {canCancel ? (
          <Button
            variant={ButtonVariant.Danger}
            isPending={busy}
            onClick={onCancel}
          >
            Cancel
          </Button>
        ) : null}
        {outcomeUnknown ? (
          <Button
            variant={ButtonVariant.Secondary}
            isPending={busy}
            onClick={onCancel}
          >
            Remove from the list
          </Button>
        ) : null}
      </div>
      {/* A row of its own below, so that no button moves. */}
      {dropped === null ? null : <div className={styles.hint}>{dropped}</div>}
    </li>
  );
}
