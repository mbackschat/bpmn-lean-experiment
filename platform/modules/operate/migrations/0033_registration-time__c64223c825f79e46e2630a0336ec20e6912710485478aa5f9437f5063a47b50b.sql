-- When an instance was registered, by the database's clock. The rows of the time before keep none: nobody knows it any more.
ALTER TABLE bpmn_platform.operate_process_instances
  ADD COLUMN registered_at_epoch_ms bigint CHECK (registered_at_epoch_ms BETWEEN 0 AND 9007199254740991);

-- Set apart from the column, so that it is no value of the rows that exist.
ALTER TABLE bpmn_platform.operate_process_instances
  ALTER COLUMN registered_at_epoch_ms SET DEFAULT floor(extract(epoch FROM clock_timestamp()) * 1000)::bigint;

ALTER TABLE bpmn_platform_meta.schema_epoch
  DROP CONSTRAINT schema_epoch_epoch_check;

DO $migration$
DECLARE
  updated_rows integer;
  retained_rows integer;
BEGIN
  UPDATE bpmn_platform_meta.schema_epoch
  SET epoch = 33
  WHERE singleton = true AND epoch = 32;
  GET DIAGNOSTICS updated_rows = ROW_COUNT;
  SELECT count(*) INTO retained_rows
  FROM bpmn_platform_meta.schema_epoch;
  IF updated_rows <> 1 OR retained_rows <> 1 THEN
    RAISE EXCEPTION 'unexpected schema epoch before migration 0033';
  END IF;
END
$migration$;

ALTER TABLE bpmn_platform_meta.schema_epoch
  ADD CONSTRAINT schema_epoch_epoch_check CHECK (epoch = 33);
