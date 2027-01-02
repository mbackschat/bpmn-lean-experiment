-- Which entries of the two action histories the daily check found damaged or missing, the first 1,000 of each check. A look reads those again that its
-- page reaches and marks the ones that still are, so one that was repaired loses its mark at once; the others it counts as they were found. Only the
-- recovery Workers write here, each attempt of a check for the entries that it read.
CREATE TABLE bpmn_platform.action_history_damage (
  history text NOT NULL CHECK (history IN ('work', 'incident')),
  ordinal bigint NOT NULL CHECK (ordinal BETWEEN 1 AND 9007199254740991),
  kind text NOT NULL CHECK (kind IN ('damaged', 'missing')),
  PRIMARY KEY (history, ordinal)
);

-- When the last check that ended began. What was lost after that it need not have seen, as it reads each entry once.
ALTER TABLE bpmn_platform.action_history_checks
  ADD COLUMN result_began_at_epoch_ms bigint CHECK (result_began_at_epoch_ms BETWEEN 0 AND 9007199254740991),
  -- Once every entry is compared they are counted through each index by which a look finds them: how many each holds, and how far the next is counted.
  ADD COLUMN counting jsonb,
  -- The indexes that held fewer entries than their table, or that could not be read.
  ADD COLUMN result_index_losses jsonb CHECK (jsonb_typeof(result_index_losses) = 'array'),
  -- The tables with an entry that the database cannot read, so that some of their indexes could not be counted.
  ADD COLUMN result_uncounted_tables jsonb CHECK (jsonb_typeof(result_uncounted_tables) = 'array');

-- Both histories are checked anew at once, since the checks of before did not store which entries they found. Each keeps a row that says when one was
-- due, here as if it had begun a day ago, so that a check that never begins is noticed like one that never ends.
DELETE FROM bpmn_platform.action_history_checks;
INSERT INTO bpmn_platform.action_history_checks (history, began_at_epoch_ms)
SELECT history, floor(extract(epoch FROM statement_timestamp()) * 1000)::bigint - 86400000 FROM (VALUES ('work'), ('incident')) AS named (history);

ALTER TABLE bpmn_platform.action_history_checks
  ADD CONSTRAINT action_history_checks_counting_check CHECK (num_nulls(through_ordinal, counting) IN (0, 2)),
  ADD CONSTRAINT action_history_checks_result_began_check CHECK (num_nulls(result_at_epoch_ms, result_began_at_epoch_ms, result_index_losses, result_uncounted_tables) IN (0, 4));

-- Whoever has so many entries that an index takes longer than a migration may builds them before the update, as its README says.
-- A page of one kind of a person's actions is read from its end, and no longer from among all that the person ever did.
CREATE INDEX IF NOT EXISTS audit_work_actor_kind_ordinal_idx ON bpmn_platform.audit_work_events (actor_id, action_kind, ordinal);
CREATE INDEX IF NOT EXISTS audit_incident_actor_kind_ordinal_idx ON bpmn_platform.audit_incident_events (actor_id, action_kind, ordinal);
-- The operators' actions can be asked for by their kind alone.
CREATE INDEX IF NOT EXISTS audit_incident_kind_ordinal_idx ON bpmn_platform.audit_incident_events (action_kind, ordinal);
-- Both can be asked for by the instance of the task or the incident, which is the called one where a Call Activity runs it, and not the hosting one.
CREATE INDEX IF NOT EXISTS audit_work_task_process_ordinal_idx ON bpmn_platform.audit_work_events (task_process_instance_id, ordinal);
CREATE INDEX IF NOT EXISTS audit_incident_process_ordinal_idx ON bpmn_platform.audit_incident_events (incident_process_instance_id, ordinal);

-- The history of one instance is read from both records, and so needs the first ones by instance too.
CREATE INDEX IF NOT EXISTS work_audit_outbox_host_ordinal_idx ON bpmn_platform.work_audit_outbox (hosting_process_instance_id, ordinal);
CREATE INDEX IF NOT EXISTS operate_incident_action_audit_outbox_host_ordinal_idx ON bpmn_platform.operate_incident_action_audit_outbox (hosting_process_instance_id, ordinal);

-- IF NOT EXISTS compares the name alone. One that was built before the update can be unfinished, which PostgreSQL never reads, or have other columns,
-- which nobody would ever notice: the daily check counts the entries under the name.
DO $migration$
DECLARE
  unusable text;
BEGIN
  -- The text of a definition depends on this setting, and on no search_path.
  PERFORM set_config('quote_all_identifiers', 'off', true);
  SELECT string_agg(expected.name, ', ' ORDER BY expected.name) INTO unusable
  FROM (VALUES
    ('audit_work_actor_kind_ordinal_idx', 'audit_work_events', '(actor_id, action_kind, ordinal)'),
    ('audit_incident_actor_kind_ordinal_idx', 'audit_incident_events', '(actor_id, action_kind, ordinal)'),
    ('audit_incident_kind_ordinal_idx', 'audit_incident_events', '(action_kind, ordinal)'),
    ('audit_work_task_process_ordinal_idx', 'audit_work_events', '(task_process_instance_id, ordinal)'),
    ('audit_incident_process_ordinal_idx', 'audit_incident_events', '(incident_process_instance_id, ordinal)'),
    ('work_audit_outbox_host_ordinal_idx', 'work_audit_outbox', '(hosting_process_instance_id, ordinal)'),
    ('operate_incident_action_audit_outbox_host_ordinal_idx', 'operate_incident_action_audit_outbox', '(hosting_process_instance_id, ordinal)')
  ) AS expected (name, of_table, columns)
  LEFT JOIN pg_index ON indexrelid = to_regclass('bpmn_platform.' || expected.name)
  WHERE indisvalid IS NOT TRUE
    OR pg_get_indexdef(indexrelid) IS DISTINCT FROM format('CREATE INDEX %s ON bpmn_platform.%s USING btree %s', expected.name, expected.of_table, expected.columns);
  IF unusable IS NOT NULL THEN
    RAISE EXCEPTION 'these indexes of the action history are unfinished or have another definition: %. Drop each and build it again as the README of the migrations says, then run the update again', unusable;
  END IF;
END
$migration$;

ALTER TABLE bpmn_platform_meta.schema_epoch
  DROP CONSTRAINT schema_epoch_epoch_check;

DO $migration$
DECLARE
  updated_rows integer;
  retained_rows integer;
BEGIN
  UPDATE bpmn_platform_meta.schema_epoch
  SET epoch = 60
  WHERE singleton = true AND epoch = 59;
  GET DIAGNOSTICS updated_rows = ROW_COUNT;
  SELECT count(*) INTO retained_rows
  FROM bpmn_platform_meta.schema_epoch;
  IF updated_rows <> 1 OR retained_rows <> 1 THEN
    RAISE EXCEPTION 'unexpected schema epoch before migration 0060';
  END IF;
END
$migration$;

ALTER TABLE bpmn_platform_meta.schema_epoch
  ADD CONSTRAINT schema_epoch_epoch_check CHECK (epoch = 60);
