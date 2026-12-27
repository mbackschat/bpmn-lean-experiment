-- The open incidents Product 2 cannot present, as canonical JSON notices of step and reason. Generations completed before
-- this migration read as having none until their next observation.
ALTER TABLE bpmn_platform.operate_incident_snapshot_generation_items
  ADD COLUMN unsupported_incidents_json text NOT NULL DEFAULT '[]' CHECK (length(unsupported_incidents_json) > 0);

ALTER TABLE bpmn_platform_meta.schema_epoch
  DROP CONSTRAINT schema_epoch_epoch_check;

DO $migration$
DECLARE
  updated_rows integer;
  retained_rows integer;
BEGIN
  UPDATE bpmn_platform_meta.schema_epoch
  SET epoch = 19
  WHERE singleton = true AND epoch = 18;
  GET DIAGNOSTICS updated_rows = ROW_COUNT;
  SELECT count(*) INTO retained_rows
  FROM bpmn_platform_meta.schema_epoch;
  IF updated_rows <> 1 OR retained_rows <> 1 THEN
    RAISE EXCEPTION 'unexpected schema epoch before migration 0019';
  END IF;
END
$migration$;

ALTER TABLE bpmn_platform_meta.schema_epoch
  ADD CONSTRAINT schema_epoch_epoch_check CHECK (epoch = 19);
