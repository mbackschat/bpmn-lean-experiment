-- What recovery's lists look for among everything that is finished. Each list is asked again every few seconds for as long as a
-- Worker runs, so it must never read what is finished to find what is not. Of the stored executions and steps the first two hold
-- only those with a status that asks for more; the other instances a list finds by what is open and what is not counted.
CREATE INDEX operate_execution_publications_unusual_idx
  ON bpmn_platform.operate_execution_publications (process_instance_id)
  WHERE status NOT IN ('healthy', 'released');

CREATE INDEX operate_flow_node_occurrence_publications_unusual_idx
  ON bpmn_platform.operate_flow_node_occurrence_publications (process_instance_id)
  WHERE status NOT IN ('healthy', 'lost');

CREATE INDEX operate_incident_actions_open_idx
  ON bpmn_platform.operate_incident_actions (action_id)
  WHERE state IN ('reserved', 'submitting', 'indeterminate');

CREATE INDEX operate_incident_action_audit_outbox_undelivered_idx
  ON bpmn_platform.operate_incident_action_audit_outbox (ordinal)
  WHERE NOT delivered;

CREATE INDEX work_audit_outbox_undelivered_idx
  ON bpmn_platform.work_audit_outbox (ordinal)
  WHERE NOT delivered;

ALTER TABLE bpmn_platform_meta.schema_epoch
  DROP CONSTRAINT schema_epoch_epoch_check;

DO $migration$
DECLARE
  updated_rows integer;
  retained_rows integer;
BEGIN
  UPDATE bpmn_platform_meta.schema_epoch
  SET epoch = 43
  WHERE singleton = true AND epoch = 42;
  GET DIAGNOSTICS updated_rows = ROW_COUNT;
  SELECT count(*) INTO retained_rows
  FROM bpmn_platform_meta.schema_epoch;
  IF updated_rows <> 1 OR retained_rows <> 1 THEN
    RAISE EXCEPTION 'unexpected schema epoch before migration 0043';
  END IF;
END
$migration$;

ALTER TABLE bpmn_platform_meta.schema_epoch
  ADD CONSTRAINT schema_epoch_epoch_check CHECK (epoch = 43);
