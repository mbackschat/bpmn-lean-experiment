-- A start of a process that asks for its starter holds the name, and so does the intent that its row keeps. A server or recovery Worker
-- from before that compares the stored start with the same one without the name, takes the difference for damage and ends the start for
-- good. Nothing that is stored changes: the new epoch alone keeps such a program from starting beside this version or after it.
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
