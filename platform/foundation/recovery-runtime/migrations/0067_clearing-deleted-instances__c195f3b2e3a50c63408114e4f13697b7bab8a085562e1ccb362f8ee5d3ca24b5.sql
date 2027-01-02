-- The data of an ended instance is cleared an hour after the decision to delete it, by one recovery Worker at a time. Nothing decides that yet.

-- The instance that the answer to a sent Message names, as far as the engine told it: the one that it reached, or the only one that it could have reached.
-- The Message goes with it.
ALTER TABLE bpmn_platform.operate_sent_commands
  ADD COLUMN named_process_instance_id bytea CHECK (octet_length(named_process_instance_id) > 0),
  ADD CONSTRAINT operate_sent_commands_named_check CHECK (named_process_instance_id IS NULL OR (kind = 'message' AND answered_at_epoch_ms IS NOT NULL));

-- An answer that cannot be read names nobody, and so its row stays.
UPDATE bpmn_platform.operate_sent_commands AS sent
SET named_process_instance_id = convert_to(answer.hosting, 'UTF8')
FROM (
  SELECT kind, command_id, CASE WHEN pg_input_is_valid(result_json, 'jsonb') THEN NULLIF(result_json::jsonb #>> '{instance,hostingProcessInstanceId}', '') END AS hosting
  FROM bpmn_platform.operate_sent_commands WHERE kind = 'message' AND result_json IS NOT NULL
) AS answer
WHERE answer.hosting IS NOT NULL AND sent.kind = answer.kind AND sent.command_id = answer.command_id;

CREATE INDEX operate_sent_commands_named_idx
  ON bpmn_platform.operate_sent_commands (named_process_instance_id) WHERE named_process_instance_id IS NOT NULL;

-- The others, and every Signal, go by the time of their answer.
CREATE INDEX operate_sent_commands_by_age_idx
  ON bpmn_platform.operate_sent_commands (kind, answered_at_epoch_ms) WHERE named_process_instance_id IS NULL AND answered_at_epoch_ms IS NOT NULL;

-- The actions of one instance are looked up when it is deleted.
CREATE INDEX work_actions_host_idx ON bpmn_platform.work_actions (hosting_process_instance_id);
CREATE INDEX work_completions_host_idx ON bpmn_platform.work_completions (hosting_process_instance_id);
-- And those without an answer among them, without reading the others of an instance that has very many.
CREATE INDEX operate_incident_actions_open_host_idx
  ON bpmn_platform.operate_incident_actions (hosting_process_instance_id) WHERE state IN ('reserved', 'submitting', 'indeterminate');

-- Until when nobody decides or clears: a pause after each transaction, and longer where nothing was found.
CREATE TABLE bpmn_platform.operate_history_deletion_rest (
  singleton boolean PRIMARY KEY DEFAULT true CHECK (singleton),
  rests_until_epoch_ms bigint NOT NULL CHECK (rests_until_epoch_ms BETWEEN 0 AND 9007199254740991)
);

-- How many instances of a version were cleared whole. The sums of its steps go on counting them, and their registrations are gone.
CREATE TABLE bpmn_platform.operate_deleted_instances (
  process_id bytea NOT NULL CHECK (octet_length(process_id) > 0),
  definition_version bigint NOT NULL CHECK (definition_version BETWEEN 1 AND 9007199254740991),
  deleted bigint NOT NULL CHECK (deleted BETWEEN 1 AND 9007199254740991),
  PRIMARY KEY (process_id, definition_version)
);

-- Which entries of the two action histories were deleted with their instances: a bit for each of a thousand numbers, from the left, and the time of
-- the last deletion among them. It is written in the transaction that removes the entry from both records.
CREATE TABLE bpmn_platform.action_history_marks (
  history text NOT NULL CHECK (history IN ('work', 'incident')),
  thousand bigint NOT NULL CHECK (thousand BETWEEN 0 AND 9007199254740),
  deleted bit(1000) NOT NULL,
  last_deleted_at_epoch_ms bigint NOT NULL CHECK (last_deleted_at_epoch_ms BETWEEN 0 AND 9007199254740991),
  PRIMARY KEY (history, thousand)
);

-- Fifty instances may go each second. PostgreSQL clears up a table by itself only after a part of ALL its rows changed, 20 % unless it is told,
-- and until then the old rows lie between those that are read.
DO $migration$
DECLARE
  cleared text;
BEGIN
  FOREACH cleared IN ARRAY ARRAY[
    'operate_released_instance_watch', 'operate_released_instances', 'operate_taken_up_instances', 'operate_business_keys', 'operate_step_contributions',
    'operate_execution_history_gaps', 'operate_execution_publication_records', 'operate_execution_publication_batches', 'operate_execution_publications',
    'operate_flow_node_occurrences', 'operate_flow_node_occurrence_batches', 'operate_flow_node_occurrence_publications', 'operate_history_faults',
    'operate_reading_wishes', 'operate_unrecorded_instances', 'operate_history_deletion_held_back', 'operate_incident_action_audit_outbox',
    'operate_incident_actions', 'operate_sent_commands', 'audit_incident_events', 'work_audit_outbox', 'audit_work_events', 'work_processes', 'work_actions', 'work_completions', 'work_claims',
    'confirmed_process_instances', 'definition_starts_by_hand', 'message_start_publications', 'recovery_leases', 'action_history_damage',
    'operate_instance_readings', 'operate_open_incidents', 'work_instance_readings', 'work_open_tasks'
  ] LOOP
    EXECUTE format('ALTER TABLE bpmn_platform.%I SET (autovacuum_vacuum_scale_factor = 0.01, autovacuum_analyze_scale_factor = 0.01)', cleared);
  END LOOP;
END
$migration$;

-- The second record of an entry is never changed, so PostgreSQL would look at the table only after a fifth of it is new, and until then no index alone
-- answers for an entry. Whether the two records agree about an instance is asked of the indexes alone.
ALTER TABLE bpmn_platform.audit_work_events SET (autovacuum_vacuum_insert_scale_factor = 0.01);
ALTER TABLE bpmn_platform.audit_incident_events SET (autovacuum_vacuum_insert_scale_factor = 0.01);

-- Three reasons more: PostgreSQL refused to decide on the instance or to clear it, a Message whose answer names it has to stay for as long as Temporal
-- could still be told the same one, or one of its entries has the number of an entry of another instance in the other record.
ALTER TABLE bpmn_platform.operate_history_deletion_held_back
  DROP CONSTRAINT operate_history_deletion_held_back_obstacle_check,
  ADD CONSTRAINT operate_history_deletion_held_back_obstacle_check CHECK (
    obstacle IN ('stateUncertain', 'historyBeingRead', 'entryNotCopied', 'actionUndecided', 'engineNotAsked', 'failed', 'messageKept', 'entriesDisagree')
  );

-- The notes of deleted instances go by the time of the decision, long after it. Every start waits for this table from here to the end.
CREATE INDEX confirmed_process_instances_notes_idx
  ON bpmn_platform.confirmed_process_instances (deleted_at_epoch_ms) WHERE state = 'deleted';

-- When the instance was decided on, and whether its data began to go. One whose data is whole can still come back. It comes last, as every start and every
-- step waits for this table from here to the end, and filling the answers of the Messages above takes minutes where there are very many.
ALTER TABLE bpmn_platform.operate_process_instances
  ADD COLUMN deleted_at_epoch_ms bigint CHECK (deleted_at_epoch_ms BETWEEN 0 AND 9007199254740991),
  ADD COLUMN clearing_began boolean NOT NULL DEFAULT false,
  ADD CONSTRAINT operate_process_instances_deletion_check CHECK (
    (observation = 'deleted') = (deleted_at_epoch_ms IS NOT NULL) AND (observation = 'deleted' OR NOT clearing_began)
  );

-- The instances whose data is still to go: those of which some went, and the others by their decision. None that is held back is among them.
CREATE INDEX operate_process_instances_to_clear_idx
  ON bpmn_platform.operate_process_instances (clearing_began, deleted_at_epoch_ms)
  WHERE observation = 'deleted' AND NOT deletion_held;

ALTER TABLE bpmn_platform_meta.schema_epoch
  DROP CONSTRAINT schema_epoch_epoch_check;

DO $migration$
DECLARE
  updated_rows integer;
  retained_rows integer;
BEGIN
  UPDATE bpmn_platform_meta.schema_epoch
  SET epoch = 67
  WHERE singleton = true AND epoch = 66;
  GET DIAGNOSTICS updated_rows = ROW_COUNT;
  SELECT count(*) INTO retained_rows
  FROM bpmn_platform_meta.schema_epoch;
  IF updated_rows <> 1 OR retained_rows <> 1 THEN
    RAISE EXCEPTION 'unexpected schema epoch before migration 0067';
  END IF;
END
$migration$;

ALTER TABLE bpmn_platform_meta.schema_epoch
  ADD CONSTRAINT schema_epoch_epoch_check CHECK (epoch = 67);
