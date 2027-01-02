-- When the platform had all of the history of an ended instance that it will ever have, from which on the days of its version count. That is
-- mostly the whole history. It is less where the instance ended outside the engine, where the rest of its steps was given up, and where an
-- operator released it, as the engine did not know it; the time is then that of this finding, and a released instance may still run.
-- It holds only together with counted, which says the same without a time. Nobody knows the time of the instances that were counted before this
-- migration, and a Worker from before it writes none: a recovery Worker gives these the time at which it finds them, which is later than their
-- end. Such an old Worker may also take counted back and leave the time, so no constraint refuses that: it would fail until it is replaced. If
-- it then sets counted again, the first time stays, which is earlier than the end that it found. All old Workers are stopped for an update.
-- Nothing is deleted by it yet.
ALTER TABLE bpmn_platform.operate_process_instances
  ADD COLUMN ended_at_epoch_ms bigint CHECK (ended_at_epoch_ms BETWEEN 0 AND 9007199254740991);

-- The ended instances of a version by their age, so that those past their days are found without the others.
CREATE INDEX operate_process_instances_ended_idx
  ON bpmn_platform.operate_process_instances (process_id, definition_version, ended_at_epoch_ms) WHERE counted AND ended_at_epoch_ms IS NOT NULL;

-- Those that wait for a time, in the order in which they began. It is empty but after an update, and a recovery Worker asks several times a second.
CREATE INDEX operate_process_instances_without_end_idx
  ON bpmn_platform.operate_process_instances (ordinal) WHERE counted AND ended_at_epoch_ms IS NULL;

-- What the history of each version's instances is kept for, for the modules that do not own the versions. One without a row is not read.
CREATE VIEW bpmn_platform.version_history_days AS
  SELECT process_id, version, kind, days FROM bpmn_platform.definition_history_days;

-- Each change of whether ended instances are deleted, and after how many days where the model names none. The last row is the setting; no row
-- means that nothing is deleted and that there is no default. No row is changed or removed again.
CREATE TABLE bpmn_platform.operate_history_deletion_changes (
  revision bigint PRIMARY KEY CHECK (revision BETWEEN 1 AND 9007199254740991),
  actor_id bytea NOT NULL CHECK (octet_length(actor_id) > 0),
  changed_at_epoch_ms bigint NOT NULL CHECK (changed_at_epoch_ms BETWEEN 0 AND 9007199254740991),
  is_on boolean NOT NULL,
  default_days integer CHECK (default_days >= 0),
  deletes_from_epoch_ms bigint CHECK (deletes_from_epoch_ms BETWEEN 0 AND 9007199254740991),
  CHECK (is_on = (deletes_from_epoch_ms IS NOT NULL)),
  -- No release can delete an instance yet. The migration of the first one that can drops this.
  CONSTRAINT operate_history_deletion_changes_not_yet_check CHECK (NOT is_on)
);

-- What a recovery Worker counted last, so that no page counts. Each number stops at 10,000.
CREATE TABLE bpmn_platform.operate_history_deletion_count (
  singleton boolean PRIMARY KEY DEFAULT true CHECK (singleton),
  counted_at_epoch_ms bigint NOT NULL CHECK (counted_at_epoch_ms BETWEEN 0 AND 9007199254740991),
  -- The change that it was made for, 0 for none.
  revision bigint NOT NULL CHECK (revision BETWEEN 0 AND 9007199254740991),
  due bigint NOT NULL CHECK (due BETWEEN 0 AND 10000),
  due_soon bigint NOT NULL CHECK (due_soon BETWEEN 0 AND 10000),
  -- Of models that name no days, where there is no default.
  without_days bigint NOT NULL CHECK (without_days BETWEEN 0 AND 10000),
  not_understood bigint NOT NULL CHECK (not_understood BETWEEN 0 AND 10000),
  -- The first versions with instances of that kind, here and below, each as its Process and number.
  not_understood_versions_json text NOT NULL CHECK (length(not_understood_versions_json) > 0),
  not_read bigint NOT NULL CHECK (not_read BETWEEN 0 AND 10000),
  not_read_versions_json text NOT NULL CHECK (length(not_read_versions_json) > 0),
  not_whole bigint NOT NULL CHECK (not_whole BETWEEN 0 AND 10000)
);

-- PostgreSQL knows nothing of a new column until its table is analyzed.
ANALYZE bpmn_platform.operate_process_instances;

ALTER TABLE bpmn_platform_meta.schema_epoch
  DROP CONSTRAINT schema_epoch_epoch_check;

DO $migration$
DECLARE
  updated_rows integer;
  retained_rows integer;
BEGIN
  UPDATE bpmn_platform_meta.schema_epoch
  SET epoch = 64
  WHERE singleton = true AND epoch = 63;
  GET DIAGNOSTICS updated_rows = ROW_COUNT;
  SELECT count(*) INTO retained_rows
  FROM bpmn_platform_meta.schema_epoch;
  IF updated_rows <> 1 OR retained_rows <> 1 THEN
    RAISE EXCEPTION 'unexpected schema epoch before migration 0064';
  END IF;
END
$migration$;

ALTER TABLE bpmn_platform_meta.schema_epoch
  ADD CONSTRAINT schema_epoch_epoch_check CHECK (epoch = 64);
