-- The due steps of an instance that wait until calls of it have ended, as canonical JSON. NULL says that none does, also for every
-- reading stored before this migration.
ALTER TABLE bpmn_platform.operate_instance_readings
  ADD COLUMN waiting_steps_json text CHECK (length(waiting_steps_json) > 0);

ALTER TABLE bpmn_platform.operate_instance_readings
  ADD CONSTRAINT operate_instance_readings_unread_without_waiting CHECK (unread_cause IS NULL OR waiting_steps_json IS NULL);

ALTER TABLE bpmn_platform_meta.schema_epoch
  DROP CONSTRAINT schema_epoch_epoch_check;

DO $migration$
DECLARE
  updated_rows integer;
  retained_rows integer;
BEGIN
  UPDATE bpmn_platform_meta.schema_epoch
  SET epoch = 53
  WHERE singleton = true AND epoch = 52;
  GET DIAGNOSTICS updated_rows = ROW_COUNT;
  SELECT count(*) INTO retained_rows
  FROM bpmn_platform_meta.schema_epoch;
  IF updated_rows <> 1 OR retained_rows <> 1 THEN
    RAISE EXCEPTION 'unexpected schema epoch before migration 0053';
  END IF;
END
$migration$;

ALTER TABLE bpmn_platform_meta.schema_epoch
  ADD CONSTRAINT schema_epoch_epoch_check CHECK (epoch = 53);
