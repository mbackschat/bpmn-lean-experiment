-- What both lists have to know beyond their own module: the actions that the engine committed after an instance was read, and
-- how many records of instances are lost. The views are the one place that names the tables of both modules. Whoever adds a
-- source of audited actions adds it to the first two.
CREATE VIEW bpmn_platform.committed_instance_actions (source, ordinal, hosting_process_instance_id, action_kind, event_json) AS
  SELECT 'work'::text, event.ordinal, completion.hosting_process_instance_id, 'completeTask'::text, event.event_json
  FROM bpmn_platform.work_audit_outbox AS event
  JOIN bpmn_platform.work_completions AS completion ON completion.action_id = event.action_id
  WHERE event.action_outcome = 'committed'
  UNION ALL
  SELECT 'operate'::text, event.ordinal, action.hosting_process_instance_id, action.action_kind, event.event_json
  FROM bpmn_platform.operate_incident_action_audit_outbox AS event
  JOIN bpmn_platform.operate_incident_actions AS action ON action.action_id = event.action_id
  WHERE event.action_outcome = 'committed';

CREATE VIEW bpmn_platform.instance_action_heads (work_action_head, operate_action_head) AS
  SELECT
    COALESCE((SELECT head FROM bpmn_platform.work_audit_source_head WHERE singleton = true), 0),
    COALESCE((SELECT head FROM bpmn_platform.operate_incident_action_audit_source_head WHERE singleton = true), 0);

-- The numbers of the newest audit events from before the engine was asked. A reading stored before this migration counts as
-- one that knows everything done until now; the next round replaces it.
ALTER TABLE bpmn_platform.work_snapshot_generation_items
  ADD COLUMN work_action_head bigint,
  ADD COLUMN operate_action_head bigint;

ALTER TABLE bpmn_platform.operate_incident_snapshot_generation_items
  ADD COLUMN work_action_head bigint,
  ADD COLUMN operate_action_head bigint;

UPDATE bpmn_platform.work_snapshot_generation_items AS item
SET work_action_head = head.work_action_head, operate_action_head = head.operate_action_head
FROM bpmn_platform.instance_action_heads AS head
WHERE item.observed_at IS NOT NULL;

UPDATE bpmn_platform.operate_incident_snapshot_generation_items AS item
SET work_action_head = head.work_action_head, operate_action_head = head.operate_action_head
FROM bpmn_platform.instance_action_heads AS head
WHERE item.observed_at IS NOT NULL;

ALTER TABLE bpmn_platform.work_snapshot_generation_items
  ADD CONSTRAINT work_snapshot_generation_items_action_heads CHECK (
    observed_at IS NULL OR (work_action_head IS NOT NULL AND operate_action_head IS NOT NULL)
  );

ALTER TABLE bpmn_platform.operate_incident_snapshot_generation_items
  ADD CONSTRAINT operate_incident_snapshot_generation_items_action_heads CHECK (
    observed_at IS NULL OR (work_action_head IS NOT NULL AND operate_action_head IS NOT NULL)
  );

-- How many of the missing records are dealt with. A record that is made again gets a new number, and nothing tells whose the
-- missing ones were, so only a person can say it. Whoever deletes records on purpose adds their number in the same transaction.
ALTER TABLE bpmn_platform.work_snapshot_control
  ADD COLUMN settled_losses bigint NOT NULL DEFAULT 0 CHECK (settled_losses BETWEEN 0 AND 9007199254740991);

ALTER TABLE bpmn_platform.operate_incident_snapshot_control
  ADD COLUMN settled_losses bigint NOT NULL DEFAULT 0 CHECK (settled_losses BETWEEN 0 AND 9007199254740991);

CREATE VIEW bpmn_platform.lost_instance_records (work_records, operate_records) AS
  SELECT
    (
      SELECT GREATEST(control.population_head - control.settled_losses - (SELECT count(*) FROM bpmn_platform.work_processes), 0)
      FROM bpmn_platform.work_snapshot_control AS control WHERE control.singleton = true
    ),
    (
      SELECT GREATEST(control.population_head - control.settled_losses - (SELECT count(*) FROM bpmn_platform.operate_process_instances), 0)
      FROM bpmn_platform.operate_incident_snapshot_control AS control WHERE control.singleton = true
    );

ALTER TABLE bpmn_platform_meta.schema_epoch
  DROP CONSTRAINT schema_epoch_epoch_check;

DO $migration$
DECLARE
  updated_rows integer;
  retained_rows integer;
BEGIN
  UPDATE bpmn_platform_meta.schema_epoch
  SET epoch = 47
  WHERE singleton = true AND epoch = 46;
  GET DIAGNOSTICS updated_rows = ROW_COUNT;
  SELECT count(*) INTO retained_rows
  FROM bpmn_platform_meta.schema_epoch;
  IF updated_rows <> 1 OR retained_rows <> 1 THEN
    RAISE EXCEPTION 'unexpected schema epoch before migration 0047';
  END IF;
END
$migration$;

ALTER TABLE bpmn_platform_meta.schema_epoch
  ADD CONSTRAINT schema_epoch_epoch_check CHECK (epoch = 47);
