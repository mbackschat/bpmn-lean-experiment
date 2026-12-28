-- The steps of an instance that no Worker has taken, as canonical JSON with whether that is known in full. NULL says that no
-- observation told it: for an instance that is closed or could not be read, and for every item stored before this migration,
-- which a list tells as not known until the instance is read again.
ALTER TABLE bpmn_platform.operate_incident_snapshot_generation_items
  DROP CONSTRAINT operate_incident_snapshot_generation_items_unread_shape;

ALTER TABLE bpmn_platform.operate_incident_snapshot_generation_items
  ADD COLUMN untaken_steps_json text CHECK (length(untaken_steps_json) > 0),
  ADD CONSTRAINT operate_incident_snapshot_generation_items_unread_shape CHECK (
    (unread_cause IS NULL) = (unread_since_at IS NULL)
    AND (state <> 'pending' OR observed_at IS NULL)
    AND (state <> 'succeeded' OR unread_cause IS NULL)
    AND (state <> 'unread' OR (
      unread_cause IS NOT NULL
      AND unsupported_incidents_json = '[]'
      AND held_steps_json = '[]'
      AND untaken_steps_json IS NULL
      AND (observed_at IS NULL OR unread_cause = 'unreadable')
    ))
  );

ALTER TABLE bpmn_platform_meta.schema_epoch
  DROP CONSTRAINT schema_epoch_epoch_check;

DO $migration$
DECLARE
  updated_rows integer;
  retained_rows integer;
BEGIN
  UPDATE bpmn_platform_meta.schema_epoch
  SET epoch = 29
  WHERE singleton = true AND epoch = 28;
  GET DIAGNOSTICS updated_rows = ROW_COUNT;
  SELECT count(*) INTO retained_rows
  FROM bpmn_platform_meta.schema_epoch;
  IF updated_rows <> 1 OR retained_rows <> 1 THEN
    RAISE EXCEPTION 'unexpected schema epoch before migration 0029';
  END IF;
END
$migration$;

ALTER TABLE bpmn_platform_meta.schema_epoch
  ADD CONSTRAINT schema_epoch_epoch_check CHECK (epoch = 29);
