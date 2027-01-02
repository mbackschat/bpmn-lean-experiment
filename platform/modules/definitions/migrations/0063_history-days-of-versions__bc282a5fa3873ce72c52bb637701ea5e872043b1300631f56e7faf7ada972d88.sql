-- How many days the file of a version lets the history of an ended instance be kept, as the engine reads it: days, none, or a text that is
-- no number of days. A version from before this migration waits, as 'notRead', for a recovery Worker that reads its stored file; one whose
-- file cannot be read stays so and is looked at again only at read_again_at_epoch_ms. 'none' alone means that the file names no days: an
-- operator's default will count for it and for no other kind. Nothing is deleted by this row yet. A version can also have no row, since a
-- server from before this migration can still store one: it counts as 'notRead', and a recovery Worker adds the row within about a day.
-- stated holds UTF-8, since the text can have characters that text refuses.
CREATE TABLE bpmn_platform.definition_history_days (
  process_id bytea NOT NULL,
  version bigint NOT NULL,
  kind text NOT NULL CHECK (kind IN ('days', 'none', 'notUnderstood', 'notRead')),
  days integer CHECK (days >= 0),
  stated bytea,
  read_again_at_epoch_ms bigint CHECK (read_again_at_epoch_ms >= 0),
  CHECK ((kind = 'days') = (days IS NOT NULL)),
  CHECK ((kind = 'notUnderstood') = (stated IS NOT NULL)),
  CHECK ((kind = 'notRead') = (read_again_at_epoch_ms IS NOT NULL)),
  PRIMARY KEY (process_id, version),
  FOREIGN KEY (process_id, version)
    REFERENCES bpmn_platform.definition_versions (process_id, version)
);

INSERT INTO bpmn_platform.definition_history_days (process_id, version, kind, read_again_at_epoch_ms)
SELECT process_id, version, 'notRead', 0 FROM bpmn_platform.definition_versions AS one
-- A version of which no other record tells can have a name that a disk damaged. A row under it would keep the repair in the backup guide
-- from writing the right one. A recovery Worker adds the row once the engine has taken the version.
WHERE EXISTS (SELECT 1 FROM bpmn_platform.definition_processes AS other WHERE other.process_id = one.process_id AND other.version = one.version)
  OR EXISTS (SELECT 1 FROM bpmn_platform.definition_engine_registrations AS other WHERE other.process_id = one.process_id AND other.version = one.version);

-- Every recovery Worker asks several times a second what is to be read, which this answers without the versions that were read.
CREATE INDEX definition_history_days_unread
  ON bpmn_platform.definition_history_days (read_again_at_epoch_ms) WHERE kind = 'notRead';

ALTER TABLE bpmn_platform_meta.schema_epoch
  DROP CONSTRAINT schema_epoch_epoch_check;

DO $migration$
DECLARE
  updated_rows integer;
  retained_rows integer;
BEGIN
  UPDATE bpmn_platform_meta.schema_epoch
  SET epoch = 63
  WHERE singleton = true AND epoch = 62;
  GET DIAGNOSTICS updated_rows = ROW_COUNT;
  SELECT count(*) INTO retained_rows
  FROM bpmn_platform_meta.schema_epoch;
  IF updated_rows <> 1 OR retained_rows <> 1 THEN
    RAISE EXCEPTION 'unexpected schema epoch before migration 0063';
  END IF;
END
$migration$;

ALTER TABLE bpmn_platform_meta.schema_epoch
  ADD CONSTRAINT schema_epoch_epoch_check CHECK (epoch = 63);
