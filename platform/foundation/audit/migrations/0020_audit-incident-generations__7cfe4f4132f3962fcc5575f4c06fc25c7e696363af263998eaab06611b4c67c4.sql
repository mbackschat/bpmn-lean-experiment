-- A step that failed again after a Retry opens the next incident generation, and each action on it is recorded with that
-- generation. The bounds are those of operate_incident_actions: an event this table refuses would hold up every later one.
ALTER TABLE bpmn_platform.audit_incident_events
  DROP CONSTRAINT audit_incident_events_incident_generation_check;

ALTER TABLE bpmn_platform.audit_incident_events
  ALTER COLUMN incident_generation TYPE bigint;

ALTER TABLE bpmn_platform.audit_incident_events
  ADD CONSTRAINT audit_incident_events_incident_generation_check CHECK (
    incident_generation BETWEEN 1 AND 9007199254740991
  );

ALTER TABLE bpmn_platform_meta.schema_epoch
  DROP CONSTRAINT schema_epoch_epoch_check;

DO $migration$
DECLARE
  updated_rows integer;
  retained_rows integer;
BEGIN
  UPDATE bpmn_platform_meta.schema_epoch
  SET epoch = 20
  WHERE singleton = true AND epoch = 19;
  GET DIAGNOSTICS updated_rows = ROW_COUNT;
  SELECT count(*) INTO retained_rows
  FROM bpmn_platform_meta.schema_epoch;
  IF updated_rows <> 1 OR retained_rows <> 1 THEN
    RAISE EXCEPTION 'unexpected schema epoch before migration 0020';
  END IF;
END
$migration$;

ALTER TABLE bpmn_platform_meta.schema_epoch
  ADD CONSTRAINT schema_epoch_epoch_check CHECK (epoch = 20);
