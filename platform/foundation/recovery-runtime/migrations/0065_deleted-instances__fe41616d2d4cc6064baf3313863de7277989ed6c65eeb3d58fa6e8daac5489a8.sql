-- An ended instance whose days are over can be deleted. First a decision marks its records in all three modules, in one transaction, and only then
-- its data is cleared. Nothing decides that yet.

-- The note of a deleted instance: the row of its start, which stays so that its identity begins no second instance. It says when the instance was
-- deleted and how many days its version keeps an ended one. Clearing empties what it was started with and by whom.
ALTER TABLE bpmn_platform.confirmed_process_instances
  ADD COLUMN deleted_at_epoch_ms bigint CHECK (deleted_at_epoch_ms BETWEEN 0 AND 9007199254740991),
  ADD COLUMN deleted_after_days integer CHECK (deleted_after_days >= 0),
  DROP CONSTRAINT confirmed_process_instances_state_check,
  ADD CONSTRAINT confirmed_process_instances_state_check CHECK (
    state IN ('reserved', 'starting', 'indeterminate', 'confirmed', 'integrityFailure', 'addressTaken', 'deleted')
  ),
  DROP CONSTRAINT confirmed_process_instances_direct_start_command,
  ADD CONSTRAINT confirmed_process_instances_direct_start_command CHECK (
    (direct_start_command IS NULL AND state IN ('confirmed', 'deleted'))
    OR (
      direct_intent_json IS NOT NULL
      AND direct_start_command IS NOT NULL
      AND octet_length(direct_start_command) > 0
    )
  ),
  ADD CONSTRAINT confirmed_process_instances_deletion_check CHECK (
    (state = 'deleted') = (deleted_at_epoch_ms IS NOT NULL) AND (state = 'deleted') = (deleted_after_days IS NOT NULL)
  );

-- From the decision on no reader of the other two modules finds a registration, as if it were gone, which it is once its data is cleared.
ALTER TABLE bpmn_platform.operate_process_instances
  DROP CONSTRAINT operate_process_instances_observation_check,
  ADD CONSTRAINT operate_process_instances_observation_check CHECK (observation IN ('active', 'closed', 'indeterminate', 'deleted'));

ALTER TABLE bpmn_platform.work_processes
  DROP CONSTRAINT work_processes_observation_check,
  ADD CONSTRAINT work_processes_observation_check CHECK (observation IN ('active', 'closed', 'indeterminate', 'deleted'));

-- The decision counts a deleted registration as settled, while its row is still there. So the row does not count beside it, or it would hide a loss.
CREATE OR REPLACE VIEW bpmn_platform.lost_instance_records (work_records, operate_records) AS
  SELECT
    (
      SELECT GREATEST(
        control.population_head - control.settled_losses
          - (SELECT count(*) FROM bpmn_platform.work_processes)
          + (SELECT count(*) FROM bpmn_platform.work_processes WHERE observation = 'deleted'),
        0
      )
      FROM bpmn_platform.work_snapshot_control AS control WHERE control.singleton = true
    ),
    (
      SELECT GREATEST(
        control.population_head - control.settled_losses
          - (SELECT count(*) FROM bpmn_platform.operate_process_instances)
          + (SELECT count(*) FROM bpmn_platform.operate_process_instances WHERE observation = 'deleted'),
        0
      )
      FROM bpmn_platform.operate_incident_snapshot_control AS control WHERE control.singleton = true
    );

-- An ended instance that could not be deleted when its days were over: why, how often that was found, and when it is looked at again, NULL once it may
-- be picked again. The registration says it too, so that the index of those that are due holds none of them and they never stand before the others.
CREATE TABLE bpmn_platform.operate_history_deletion_held_back (
  process_instance_id bytea PRIMARY KEY REFERENCES bpmn_platform.operate_process_instances (process_instance_id),
  obstacle text NOT NULL CHECK (obstacle IN ('stateUncertain', 'historyBeingRead', 'entryNotCopied', 'actionUndecided', 'engineNotAsked')),
  tries bigint NOT NULL CHECK (tries BETWEEN 1 AND 9007199254740991),
  asks_at_epoch_ms bigint CHECK (asks_at_epoch_ms BETWEEN 0 AND 9007199254740991)
);

CREATE INDEX operate_history_deletion_held_back_asks_at_idx
  ON bpmn_platform.operate_history_deletion_held_back (asks_at_epoch_ms) WHERE asks_at_epoch_ms IS NOT NULL;

ALTER TABLE bpmn_platform.operate_process_instances ADD COLUMN deletion_held boolean NOT NULL DEFAULT false;

DROP INDEX bpmn_platform.operate_process_instances_ended_idx;
CREATE INDEX operate_process_instances_ended_idx
  ON bpmn_platform.operate_process_instances (process_id, definition_version, ended_at_epoch_ms)
  WHERE counted AND ended_at_epoch_ms IS NOT NULL AND observation <> 'deleted' AND NOT deletion_held;

-- Each decision asks for the actions of its instances.
CREATE INDEX operate_incident_actions_host_idx ON bpmn_platform.operate_incident_actions (hosting_process_instance_id);

-- When the engine last said whether a released instance runs, NULL where it never did or where that was before this migration.
ALTER TABLE bpmn_platform.operate_released_instance_watch
  ADD COLUMN answered_at_epoch_ms bigint CHECK (answered_at_epoch_ms BETWEEN 0 AND 9007199254740991);

ALTER TABLE bpmn_platform_meta.schema_epoch
  DROP CONSTRAINT schema_epoch_epoch_check;

DO $migration$
DECLARE
  updated_rows integer;
  retained_rows integer;
BEGIN
  UPDATE bpmn_platform_meta.schema_epoch
  SET epoch = 65
  WHERE singleton = true AND epoch = 64;
  GET DIAGNOSTICS updated_rows = ROW_COUNT;
  SELECT count(*) INTO retained_rows
  FROM bpmn_platform_meta.schema_epoch;
  IF updated_rows <> 1 OR retained_rows <> 1 THEN
    RAISE EXCEPTION 'unexpected schema epoch before migration 0065';
  END IF;
END
$migration$;

ALTER TABLE bpmn_platform_meta.schema_epoch
  ADD CONSTRAINT schema_epoch_epoch_check CHECK (epoch = 65);
