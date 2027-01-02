-- An instance that the search found in the engine is taken up. Its start tells the intent that the engine retained of a direct one,
-- and has no command, because nobody can tell the values by it; a start of the platform's own keeps both, and one of a Schedule or a
-- Message has neither. Every existing row satisfies the replaced constraint, so no row changes.
ALTER TABLE bpmn_platform.confirmed_process_instances
  DROP CONSTRAINT confirmed_process_instances_direct_start_command,
  ADD CONSTRAINT confirmed_process_instances_direct_start_command CHECK (
    (direct_start_command IS NULL AND state = 'confirmed')
    OR (
      direct_intent_json IS NOT NULL
      AND direct_start_command IS NOT NULL
      AND octet_length(direct_start_command) > 0
    )
  );

-- The instances that were taken up. Whoever reads one is told so for good, since who started it and when is not known here.
CREATE TABLE bpmn_platform.operate_taken_up_instances (
  process_instance_id bytea PRIMARY KEY REFERENCES bpmn_platform.operate_process_instances (process_instance_id)
);

ALTER TABLE bpmn_platform_meta.schema_epoch
  DROP CONSTRAINT schema_epoch_epoch_check;

DO $migration$
DECLARE
  updated_rows integer;
  retained_rows integer;
BEGIN
  UPDATE bpmn_platform_meta.schema_epoch
  SET epoch = 38
  WHERE singleton = true AND epoch = 37;
  GET DIAGNOSTICS updated_rows = ROW_COUNT;
  SELECT count(*) INTO retained_rows
  FROM bpmn_platform_meta.schema_epoch;
  IF updated_rows <> 1 OR retained_rows <> 1 THEN
    RAISE EXCEPTION 'unexpected schema epoch before migration 0038';
  END IF;
END
$migration$;

ALTER TABLE bpmn_platform_meta.schema_epoch
  ADD CONSTRAINT schema_epoch_epoch_check CHECK (epoch = 38);
