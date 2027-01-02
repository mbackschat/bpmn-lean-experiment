-- The lists of open tasks read one page by an index instead of all open instances. For that each stored task has beside it all that decides who
-- may see it, where it stands and what a search looks at, and the text in which it is shown. The reading of its instance writes these columns and
-- compares every one of them each time; holder alone is also written with the claim, in the same transaction.

-- Nothing is filled from what is stored. Every open instance counts as not read yet and is read anew, which the lists say of each.
TRUNCATE bpmn_platform.work_instance_readings CASCADE;
UPDATE bpmn_platform.work_processes SET has_part = false WHERE has_part AND observation IN ('active', 'indeterminate');

ALTER TABLE bpmn_platform.work_open_tasks
  -- The group that the model names, and no byte where it names none.
  ADD COLUMN group_id bytea NOT NULL,
  -- Who holds the task, by the claim or because the model names them and nobody freed it yet. The claim itself stays the truth.
  ADD COLUMN holder bytea CHECK (octet_length(holder) > 0),
  ADD COLUMN named_person bytea CHECK (octet_length(named_person) > 0),
  -- 100 less the priority, so that all columns of the order go up.
  ADD COLUMN rank smallint NOT NULL CHECK (rank BETWEEN 0 AND 100),
  -- Whether enough tasks of the same instance and group come before it for it to stand behind those of other instances.
  ADD COLUMN stands_back boolean NOT NULL,
  -- The number of the instance in the order of registration.
  ADD COLUMN place bigint NOT NULL CHECK (place BETWEEN 1 AND 9007199254740991),
  -- All that a search looks at, in the form in which it compares, but for who holds the task; and whether a business key is missing in it, as it could not be read.
  ADD COLUMN search_text text NOT NULL,
  ADD COLUMN lacks_keys boolean NOT NULL,
  -- The task as everybody gets it, but for the claim. The form is the number of the code that wrote it, and a text of another form is not used.
  -- The checksum also covers the key, the group and the named person, by which a server decides who may see it.
  ADD COLUMN shown_json text NOT NULL CHECK (length(shown_json) > 0),
  ADD COLUMN shown_form integer NOT NULL CHECK (shown_form > 0),
  ADD COLUMN shown_hash bytea NOT NULL CHECK (octet_length(shown_hash) = 32);

-- An entry of an index has room for about 2,700 bytes, and a group and a person can each have a name of 1,024 and more. So the indexes have a name of
-- up to 232 bytes as it is, and of a longer one the beginning, for the order, with the checksum of the whole (`boundedKey` in the Work module).
ALTER TABLE bpmn_platform.work_open_tasks
  ADD COLUMN group_key bytea NOT NULL GENERATED ALWAYS AS (CASE WHEN octet_length(group_id) <= 232 THEN group_id ELSE substr(group_id, 1, 200) || sha256(group_id) END) STORED,
  ADD COLUMN holder_key bytea GENERATED ALWAYS AS (CASE WHEN octet_length(holder) <= 232 THEN holder ELSE substr(holder, 1, 200) || sha256(holder) END) STORED,
  -- Whether the model itself names who holds the task, who then needs no group for it.
  ADD COLUMN is_named boolean NOT NULL GENERATED ALWAYS AS (COALESCE(named_person = holder, false)) STORED,
  -- The text for a search, where an entry of the index has room for it beside the rest. A longer one is looked for in the row.
  ADD COLUMN find_text text GENERATED ALWAYS AS (CASE WHEN octet_length(search_text) + octet_length(task_process_instance_id) + octet_length(element_id) <= 2200 THEN search_text END) STORED;

-- The registration is found by the place, so its name needs no room in the entries: with it they would be longer than those of the primary key.
-- The tasks that nobody holds, of each group in the order in which they are to be worked on, and the held ones of each person in the same order.
CREATE INDEX work_open_tasks_free_idx
  ON bpmn_platform.work_open_tasks (group_key, rank, stands_back, place, task_process_instance_id, element_id, activation)
  WHERE holder_key IS NULL;
CREATE INDEX work_open_tasks_held_idx
  ON bpmn_platform.work_open_tasks (holder_key, rank, stands_back, place, task_process_instance_id, element_id, activation) INCLUDE (group_key, is_named)
  WHERE holder_key IS NOT NULL;

-- What a search of the free tasks goes through without reading a row, in the same order, and the few tasks whose text is too long for that.
CREATE INDEX work_open_tasks_text_idx
  ON bpmn_platform.work_open_tasks (group_key, rank, stands_back, place, task_process_instance_id, element_id, activation) INCLUDE (find_text)
  WHERE holder_key IS NULL AND find_text IS NOT NULL;
CREATE INDEX work_open_tasks_long_text_idx
  ON bpmn_platform.work_open_tasks (group_key, rank, stands_back, place, task_process_instance_id, element_id, activation)
  WHERE holder_key IS NULL AND find_text IS NULL;
-- Hardly any task lacks a business key that could not be read, and a search has to say of each that it may have missed it.
CREATE INDEX work_open_tasks_lacks_keys_idx ON bpmn_platform.work_open_tasks (group_key) WHERE lacks_keys;

-- PostgreSQL clears up and analyzes a table by itself only after a fifth and a tenth of its rows changed. The count of a page is only cheap while
-- it knows the rows as cleared, and tasks come and go all the time (as migration 0056 did for the readings).
ALTER TABLE bpmn_platform.work_open_tasks SET (autovacuum_vacuum_scale_factor = 0.01, autovacuum_analyze_scale_factor = 0.01, autovacuum_vacuum_insert_scale_factor = 0.01);

-- The few instances that a list tells of beside its tasks: those of which a reading could not be used, the oldest first, and those with tasks that cannot be shown.
CREATE INDEX work_instance_readings_unread_idx ON bpmn_platform.work_instance_readings (unread_cause, unread_since_epoch_ms) WHERE unread_cause IS NOT NULL;
CREATE INDEX work_instance_readings_notices_idx ON bpmn_platform.work_instance_readings (process_instance_id) WHERE unsupported_tasks_json <> '[]';

-- How old a list is: the instances that the engine's list showed with another step than was read, the one that is behind for longest first, and when a page of
-- that list was asked for last. For both, every look went through all that are behind, or all readings there are while the looks stand still.
-- Those that ended are left out, as in the index of what is due (migration 0056): they stay behind until a whole look finds them gone. The second index has
-- the same for the times of the readings, by which a list says how old it is while the looks stand still.
CREATE INDEX instance_readings_behind_since_idx ON bpmn_platform.instance_readings (behind_since_epoch_ms, process_instance_id)
  WHERE behind_since_epoch_ms IS NOT NULL AND (read_mark = 'missing' AND incomplete_readings = 0) IS NOT TRUE;
CREATE INDEX instance_readings_listed_read_at_idx ON bpmn_platform.instance_readings (read_at_epoch_ms, process_instance_id)
  WHERE (read_mark = 'missing' AND incomplete_readings = 0) IS NOT TRUE;
ALTER TABLE bpmn_platform.instance_look ADD COLUMN listed_at_epoch_ms bigint CHECK (listed_at_epoch_ms BETWEEN 0 AND 9007199254740991);
-- Up to when Temporal was asked what has ended, between two whole looks at its list. Without it the next question begins where the last whole look did.
ALTER TABLE bpmn_platform.instance_look ADD COLUMN ended_asked_to_epoch_ms bigint CHECK (ended_asked_to_epoch_ms BETWEEN 0 AND 9007199254740991);

ANALYZE bpmn_platform.work_processes;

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
