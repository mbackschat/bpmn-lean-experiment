-- An instance whose incidents could not be read no longer keeps the list from completing: its item settles as unread, with the
-- cause and the time of the first failed reading. `observed_at` tells whether the engine answered in this generation, which
-- an unreadable answer does; an item without it is asked on. No stored row changes.
ALTER TABLE bpmn_platform.operate_incident_snapshot_generation_items
  DROP CONSTRAINT operate_incident_snapshot_generation_items_state_check;

ALTER TABLE bpmn_platform.operate_incident_snapshot_generation_items
  ADD COLUMN unread_cause text CHECK (unread_cause IN ('unanswered', 'unknown', 'unreadable')),
  ADD COLUMN unread_since_at timestamptz,
  ADD CONSTRAINT operate_incident_snapshot_generation_items_state_check CHECK (state IN ('pending', 'succeeded', 'unread')),
  ADD CONSTRAINT operate_incident_snapshot_generation_items_unread_shape CHECK (
    (unread_cause IS NULL) = (unread_since_at IS NULL)
    AND (state <> 'pending' OR observed_at IS NULL)
    AND (state <> 'succeeded' OR unread_cause IS NULL)
    AND (state <> 'unread' OR (
      unread_cause IS NOT NULL
      AND unsupported_incidents_json = '[]'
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
  SET epoch = 24
  WHERE singleton = true AND epoch = 23;
  GET DIAGNOSTICS updated_rows = ROW_COUNT;
  SELECT count(*) INTO retained_rows
  FROM bpmn_platform_meta.schema_epoch;
  IF updated_rows <> 1 OR retained_rows <> 1 THEN
    RAISE EXCEPTION 'unexpected schema epoch before migration 0024';
  END IF;
END
$migration$;

ALTER TABLE bpmn_platform_meta.schema_epoch
  ADD CONSTRAINT schema_epoch_epoch_check CHECK (epoch = 24);
