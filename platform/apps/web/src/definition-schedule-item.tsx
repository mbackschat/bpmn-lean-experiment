import { DefinitionScheduleStatus } from "@bpmn-lean/platform-contracts";
import type { DefinitionSchedule } from "@bpmn-lean/platform-contracts";
import { Button, ButtonVariant } from "@bpmn-lean/platform-ui-kit";

import styles from "./definition-schedule-panel.module.css";
import { refusedDateMessage } from "./start-refusal.ts";

export type DefinitionScheduleItemProps = Readonly<{
  schedule: DefinitionSchedule;
  busy: boolean;
  /** Whether the running request is this schedule's. */
  working: boolean;
  onRefresh: () => void;
  onCancel: () => void;
}>;

/** A date fires with its next whole second, and the engine needs a moment to answer it. */
const answeredWithinMs = 60_000;

/** One schedule with what may be done to it. */
export function DefinitionScheduleItem({ schedule, busy, working, onRefresh, onCancel }: DefinitionScheduleItemProps) {
  const outcomeUnknown = schedule.status === DefinitionScheduleStatus.OutcomeUnknown;
  return (
    <li>
      <div className={styles.identity}>
        <strong>{outcomeUnknown ? "Outcome no longer known" : schedule.status}</strong>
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
      {schedule.status === DefinitionScheduleStatus.Scheduled && Date.parse(schedule.dueAt) + answeredWithinMs < Date.now() ? (
        <p className={styles.hint}>
          Its date has passed, and the engine has not said yet whether an instance started. Refresh to ask again. If it is still so after some minutes, tell whoever runs the platform.
        </p>
      ) : null}
      {outcomeUnknown ? (
        <p className={styles.hint}>
          Its date has passed, and the engine no longer holds anything that tells whether it started an instance.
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
        {schedule.status === DefinitionScheduleStatus.Scheduled ? (
          <Button
            variant={ButtonVariant.Danger}
            isPending={busy}
            onPress={onCancel}
          >
            Cancel
          </Button>
        ) : null}
        {outcomeUnknown ? (
          <Button
            variant={ButtonVariant.Secondary}
            isPending={busy}
            onPress={onCancel}
          >
            Remove from the list
          </Button>
        ) : null}
      </div>
    </li>
  );
}
