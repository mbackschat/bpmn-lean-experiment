-- The engine holds a step whose attempt brought something it could not use, and an operator may allow that step one more
-- attempt. The release is an action beside Retry and Cancel: the incident columns name the occurrence of its step, and the
-- hold's life and number stand in the place of an incident's generation. No stored row changes.
ALTER TABLE bpmn_platform.operate_incident_actions
  DROP CONSTRAINT operate_incident_actions_action_kind_check;

ALTER TABLE bpmn_platform.operate_incident_actions
  ALTER COLUMN incident_generation DROP NOT NULL,
  ADD COLUMN held_step_life bytea CHECK (octet_length(held_step_life) > 0),
  ADD COLUMN held_step_number bigint CHECK (held_step_number BETWEEN 1 AND 9007199254740991),
  ADD CONSTRAINT operate_incident_actions_action_kind_check CHECK (
    action_kind IN ('retryIncident', 'cancelIncidentProcess', 'releaseHeldStep')
  ),
  ADD CONSTRAINT operate_incident_actions_subject_shape CHECK (
    (incident_generation IS NULL) = (action_kind = 'releaseHeldStep')
    AND (held_step_life IS NULL) = (action_kind <> 'releaseHeldStep')
    AND (held_step_number IS NULL) = (action_kind <> 'releaseHeldStep')
  );

ALTER TABLE bpmn_platform.audit_incident_events
  DROP CONSTRAINT audit_incident_events_action_kind_check;

ALTER TABLE bpmn_platform.audit_incident_events
  ALTER COLUMN incident_generation DROP NOT NULL,
  ADD COLUMN held_step_life bytea CHECK (octet_length(held_step_life) > 0),
  ADD COLUMN held_step_number bigint CHECK (held_step_number BETWEEN 1 AND 9007199254740991),
  ADD CONSTRAINT audit_incident_events_action_kind_check CHECK (
    action_kind IN ('retryIncident', 'cancelIncidentProcess', 'releaseHeldStep')
  ),
  ADD CONSTRAINT audit_incident_events_subject_shape CHECK (
    (incident_generation IS NULL) = (action_kind = 'releaseHeldStep')
    AND (held_step_life IS NULL) = (action_kind <> 'releaseHeldStep')
    AND (held_step_number IS NULL) = (action_kind <> 'releaseHeldStep')
  );

-- The held steps of an instance, as canonical JSON. Generations completed before this migration read as having none until
-- their next observation.
ALTER TABLE bpmn_platform.operate_incident_snapshot_generation_items
  DROP CONSTRAINT operate_incident_snapshot_generation_items_unread_shape;

ALTER TABLE bpmn_platform.operate_incident_snapshot_generation_items
  ADD COLUMN held_steps_json text NOT NULL DEFAULT '[]' CHECK (length(held_steps_json) > 0),
  ADD CONSTRAINT operate_incident_snapshot_generation_items_unread_shape CHECK (
    (unread_cause IS NULL) = (unread_since_at IS NULL)
    AND (state <> 'pending' OR observed_at IS NULL)
    AND (state <> 'succeeded' OR unread_cause IS NULL)
    AND (state <> 'unread' OR (
      unread_cause IS NOT NULL
      AND unsupported_incidents_json = '[]'
      AND held_steps_json = '[]'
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
  SET epoch = 28
  WHERE singleton = true AND epoch = 27;
  GET DIAGNOSTICS updated_rows = ROW_COUNT;
  SELECT count(*) INTO retained_rows
  FROM bpmn_platform_meta.schema_epoch;
  IF updated_rows <> 1 OR retained_rows <> 1 THEN
    RAISE EXCEPTION 'unexpected schema epoch before migration 0028';
  END IF;
END
$migration$;

ALTER TABLE bpmn_platform_meta.schema_epoch
  ADD CONSTRAINT schema_epoch_epoch_check CHECK (epoch = 28);
