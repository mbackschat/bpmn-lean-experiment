-- An action whose first answer was lost, and which the engine refuses by now without remembering it, ends with its outcome
-- unknown. No stored row changes: the open ones get it, where it applies, from their next submission.
ALTER TABLE bpmn_platform.operate_incident_actions
  DROP CONSTRAINT operate_incident_actions_state_check;

ALTER TABLE bpmn_platform.operate_incident_actions
  ADD CONSTRAINT operate_incident_actions_state_check CHECK (
    state IN ('reserved', 'submitting', 'committed', 'rejected', 'indeterminate', 'outcomeUnknown')
  );

ALTER TABLE bpmn_platform.operate_incident_action_audit_outbox
  DROP CONSTRAINT operate_incident_action_audit_outbox_action_outcome_check;

ALTER TABLE bpmn_platform.operate_incident_action_audit_outbox
  ADD CONSTRAINT operate_incident_action_audit_outbox_action_outcome_check CHECK (
    action_outcome IN ('reserved', 'committed', 'rejected', 'indeterminate', 'outcomeUnknown')
  );

ALTER TABLE bpmn_platform.audit_incident_events
  DROP CONSTRAINT audit_incident_events_outcome_check;

ALTER TABLE bpmn_platform.audit_incident_events
  ADD CONSTRAINT audit_incident_events_outcome_check CHECK (
    outcome IN ('reserved', 'committed', 'rejected', 'indeterminate', 'outcomeUnknown')
  );

-- What is retained of an instance that was ended outside the engine and can be read no more is the last there is. No stored
-- row changes: one marked unavailable is asked for again and gets it then.
ALTER TABLE bpmn_platform.operate_execution_publications
  DROP CONSTRAINT operate_execution_publications_status_check;

ALTER TABLE bpmn_platform.operate_execution_publications
  ADD CONSTRAINT operate_execution_publications_status_check CHECK (
    status IN ('healthy', 'gap', 'unavailable', 'endedOutside')
  );

ALTER TABLE bpmn_platform.operate_flow_node_occurrence_publications
  DROP CONSTRAINT operate_flow_node_occurrence_publications_status_check;

ALTER TABLE bpmn_platform.operate_flow_node_occurrence_publications
  ADD CONSTRAINT operate_flow_node_occurrence_publications_status_check CHECK (
    status IN ('healthy', 'gap', 'unavailable', 'endedOutside')
  );

ALTER TABLE bpmn_platform_meta.schema_epoch
  DROP CONSTRAINT schema_epoch_epoch_check;

DO $migration$
DECLARE
  updated_rows integer;
  retained_rows integer;
BEGIN
  UPDATE bpmn_platform_meta.schema_epoch
  SET epoch = 23
  WHERE singleton = true AND epoch = 22;
  GET DIAGNOSTICS updated_rows = ROW_COUNT;
  SELECT count(*) INTO retained_rows
  FROM bpmn_platform_meta.schema_epoch;
  IF updated_rows <> 1 OR retained_rows <> 1 THEN
    RAISE EXCEPTION 'unexpected schema epoch before migration 0023';
  END IF;
END
$migration$;

ALTER TABLE bpmn_platform_meta.schema_epoch
  ADD CONSTRAINT schema_epoch_epoch_check CHECK (epoch = 23);
