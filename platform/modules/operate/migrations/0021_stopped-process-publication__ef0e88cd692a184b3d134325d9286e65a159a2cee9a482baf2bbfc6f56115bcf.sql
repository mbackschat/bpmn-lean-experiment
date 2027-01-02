-- Why an instance whose last state is still running goes on no more, as its state in current_json tells it too. Without
-- it recovery would read such an instance again and again. Rows from before this migration get it from their next reading.
ALTER TABLE bpmn_platform.operate_execution_publications
  ADD COLUMN current_stopped text CHECK (
    current_stopped IS NULL OR (
      current_stopped IN ('stoppedByEngine', 'endedOutsideEngine', 'stoppedUnknown')
      AND current_process_status IS NOT DISTINCT FROM 'running'
    )
  );

ALTER TABLE bpmn_platform_meta.schema_epoch
  DROP CONSTRAINT schema_epoch_epoch_check;

DO $migration$
DECLARE
  updated_rows integer;
  retained_rows integer;
BEGIN
  UPDATE bpmn_platform_meta.schema_epoch
  SET epoch = 21
  WHERE singleton = true AND epoch = 20;
  GET DIAGNOSTICS updated_rows = ROW_COUNT;
  SELECT count(*) INTO retained_rows
  FROM bpmn_platform_meta.schema_epoch;
  IF updated_rows <> 1 OR retained_rows <> 1 THEN
    RAISE EXCEPTION 'unexpected schema epoch before migration 0021';
  END IF;
END
$migration$;

ALTER TABLE bpmn_platform_meta.schema_epoch
  ADD CONSTRAINT schema_epoch_epoch_check CHECK (epoch = 21);
