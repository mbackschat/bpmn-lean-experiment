-- A Message start can name its Message without an Operation, as models made for CIB Seven do. Such a publication has neither an
-- Interface nor an Operation. Every stored publication has both and stays as it is.
ALTER TABLE bpmn_platform.message_start_publications
  ALTER COLUMN message_interface_id DROP NOT NULL,
  ALTER COLUMN message_interface_operation_id DROP NOT NULL,
  ADD CONSTRAINT message_start_publications_operation_check
    CHECK ((message_interface_id IS NULL) = (message_interface_operation_id IS NULL));

ALTER TABLE bpmn_platform_meta.schema_epoch
  DROP CONSTRAINT schema_epoch_epoch_check;

DO $migration$
DECLARE
  updated_rows integer;
  retained_rows integer;
BEGIN
  UPDATE bpmn_platform_meta.schema_epoch
  SET epoch = 57
  WHERE singleton = true AND epoch = 56;
  GET DIAGNOSTICS updated_rows = ROW_COUNT;
  SELECT count(*) INTO retained_rows
  FROM bpmn_platform_meta.schema_epoch;
  IF updated_rows <> 1 OR retained_rows <> 1 THEN
    RAISE EXCEPTION 'unexpected schema epoch before migration 0057';
  END IF;
END
$migration$;

ALTER TABLE bpmn_platform_meta.schema_epoch
  ADD CONSTRAINT schema_epoch_epoch_check CHECK (epoch = 57);
