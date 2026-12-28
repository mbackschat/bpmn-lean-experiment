-- The operations group may end a running instance itself, not only through an incident of it. The cancellation is an action
-- beside the others and is about no step: the columns that name a step stay empty for it, and the hosting instance is its
-- subject. No stored row changes.
ALTER TABLE bpmn_platform.operate_incident_actions
  DROP CONSTRAINT operate_incident_actions_action_kind_check,
  DROP CONSTRAINT operate_incident_actions_subject_shape;

ALTER TABLE bpmn_platform.operate_incident_actions
  ALTER COLUMN incident_process_instance_id DROP NOT NULL,
  ALTER COLUMN incident_element_id DROP NOT NULL,
  ALTER COLUMN incident_activation DROP NOT NULL,
  ADD CONSTRAINT operate_incident_actions_action_kind_check CHECK (
    action_kind IN ('retryIncident', 'cancelIncidentProcess', 'cancelInstance', 'releaseHeldStep')
  ),
  ADD CONSTRAINT operate_incident_actions_subject_shape CHECK (
    (incident_process_instance_id IS NULL) = (action_kind = 'cancelInstance')
    AND (incident_element_id IS NULL) = (action_kind = 'cancelInstance')
    AND (incident_activation IS NULL) = (action_kind = 'cancelInstance')
    AND (incident_generation IS NULL) = (action_kind IN ('cancelInstance', 'releaseHeldStep'))
    AND (held_step_life IS NULL) = (action_kind <> 'releaseHeldStep')
    AND (held_step_number IS NULL) = (action_kind <> 'releaseHeldStep')
  );

ALTER TABLE bpmn_platform.audit_incident_events
  DROP CONSTRAINT audit_incident_events_action_kind_check,
  DROP CONSTRAINT audit_incident_events_subject_shape;

ALTER TABLE bpmn_platform.audit_incident_events
  ALTER COLUMN incident_process_instance_id DROP NOT NULL,
  ALTER COLUMN incident_element_id DROP NOT NULL,
  ALTER COLUMN incident_activation DROP NOT NULL,
  ADD CONSTRAINT audit_incident_events_action_kind_check CHECK (
    action_kind IN ('retryIncident', 'cancelIncidentProcess', 'cancelInstance', 'releaseHeldStep')
  ),
  ADD CONSTRAINT audit_incident_events_subject_shape CHECK (
    (incident_process_instance_id IS NULL) = (action_kind = 'cancelInstance')
    AND (incident_element_id IS NULL) = (action_kind = 'cancelInstance')
    AND (incident_activation IS NULL) = (action_kind = 'cancelInstance')
    AND (incident_generation IS NULL) = (action_kind IN ('cancelInstance', 'releaseHeldStep'))
    AND (held_step_life IS NULL) = (action_kind <> 'releaseHeldStep')
    AND (held_step_number IS NULL) = (action_kind <> 'releaseHeldStep')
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
