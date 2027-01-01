-- The date of a cancelled planned start can be planned again. An instance belongs to one planned start, and to none that is stored as
-- cancelled, since such a one starts nothing any more. Cancelled entries stay as they are.
ALTER TABLE bpmn_platform.definition_schedules
  DROP CONSTRAINT definition_schedules_process_instance_id_key;

CREATE UNIQUE INDEX definition_schedules_live_process_instance_id
  ON bpmn_platform.definition_schedules (process_instance_id) WHERE state <> 'cancelled';

-- Finds every entry of an instance, whatever its state.
CREATE INDEX definition_schedules_process_instance_id_idx
  ON bpmn_platform.definition_schedules (process_instance_id);

ALTER TABLE bpmn_platform_meta.schema_epoch
  DROP CONSTRAINT schema_epoch_epoch_check;

DO $migration$
DECLARE
  updated_rows integer;
  retained_rows integer;
BEGIN
  UPDATE bpmn_platform_meta.schema_epoch
  SET epoch = 55
  WHERE singleton = true AND epoch = 54;
  GET DIAGNOSTICS updated_rows = ROW_COUNT;
  SELECT count(*) INTO retained_rows
  FROM bpmn_platform_meta.schema_epoch;
  IF updated_rows <> 1 OR retained_rows <> 1 THEN
    RAISE EXCEPTION 'unexpected schema epoch before migration 0055';
  END IF;
END
$migration$;

ALTER TABLE bpmn_platform_meta.schema_epoch
  ADD CONSTRAINT schema_epoch_epoch_check CHECK (epoch = 55);
