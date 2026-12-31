-- When the last whole look at the engine's list of running instances began, and until when no other is due. One row at most. An
-- instance that is not behind is as fresh as this look, so a look writes this one row and those of the instances it tells something new of.
CREATE TABLE bpmn_platform.instance_look (
  singleton boolean PRIMARY KEY DEFAULT true CHECK (singleton),
  began_at_epoch_ms bigint NOT NULL CHECK (began_at_epoch_ms BETWEEN 0 AND 9007199254740991),
  rests_until_epoch_ms bigint NOT NULL CHECK (rests_until_epoch_ms BETWEEN began_at_epoch_ms AND 9007199254740991)
);

-- The last whole reading of each open instance, and what the engine's list showed of it since. A mark is only ever compared for equality.
CREATE TABLE bpmn_platform.instance_readings (
  process_instance_id bytea PRIMARY KEY CHECK (octet_length(process_instance_id) > 0),
  -- When the reading began, in the time of this database.
  read_at_epoch_ms bigint NOT NULL CHECK (read_at_epoch_ms BETWEEN 0 AND 9007199254740991),
  -- The mark the engine told with the reading, NULL where it told none.
  read_mark text CHECK (length(read_mark) > 0),
  -- What the last look that told something new found: the mark in the list, 'none' where the list showed the instance without one,
  -- 'missing' where a whole look did not find it; NULL before the first.
  listed_mark text CHECK (length(listed_mark) > 0),
  -- The listed_mark that the reading found: the list told nothing new for as long as both are the same.
  answered_mark text CHECK (length(answered_mark) > 0),
  -- Since when the stored reading may no longer be what the engine has, NULL while the list shows the mark that was read.
  behind_since_epoch_ms bigint CHECK (behind_since_epoch_ms BETWEEN 0 AND 9007199254740991),
  -- How many readings in a row the list did not catch up with, and when the instance is read again although it told nothing new.
  readings_in_vain integer NOT NULL CHECK (readings_in_vain >= 0),
  read_again_at_epoch_ms bigint CHECK (read_again_at_epoch_ms BETWEEN 0 AND 9007199254740991),
  -- When something changes in the instance without a step of it, as a step that nobody takes becomes one that waits for too long.
  look_again_at_epoch_ms bigint CHECK (look_again_at_epoch_ms BETWEEN 0 AND 9007199254740991),
  -- The numbers of the newest audit events from before the engine was asked (migration 0047).
  work_action_head bigint NOT NULL CHECK (work_action_head BETWEEN 0 AND 9007199254740991),
  operate_action_head bigint NOT NULL CHECK (operate_action_head BETWEEN 0 AND 9007199254740991),
  -- The schema of the release that stored the reading. Another one may read more or store it in another form, so it reads the instance anew.
  schema_epoch integer NOT NULL CHECK (schema_epoch > 0),
  CHECK ((readings_in_vain = 0) = (read_again_at_epoch_ms IS NULL))
);

-- The instances that one of the two modules knows as open.
CREATE VIEW bpmn_platform.open_instances (process_instance_id) AS
  SELECT process_instance_id FROM bpmn_platform.operate_process_instances WHERE observation IN ('active', 'indeterminate')
  UNION
  SELECT process_instance_id FROM bpmn_platform.work_processes WHERE observation IN ('active', 'indeterminate');

ALTER TABLE bpmn_platform_meta.schema_epoch
  DROP CONSTRAINT schema_epoch_epoch_check;

DO $migration$
DECLARE
  updated_rows integer;
  retained_rows integer;
BEGIN
  UPDATE bpmn_platform_meta.schema_epoch
  SET epoch = 52
  WHERE singleton = true AND epoch = 51;
  GET DIAGNOSTICS updated_rows = ROW_COUNT;
  SELECT count(*) INTO retained_rows
  FROM bpmn_platform_meta.schema_epoch;
  IF updated_rows <> 1 OR retained_rows <> 1 THEN
    RAISE EXCEPTION 'unexpected schema epoch before migration 0052';
  END IF;
END
$migration$;

ALTER TABLE bpmn_platform_meta.schema_epoch
  ADD CONSTRAINT schema_epoch_epoch_check CHECK (epoch = 52);
