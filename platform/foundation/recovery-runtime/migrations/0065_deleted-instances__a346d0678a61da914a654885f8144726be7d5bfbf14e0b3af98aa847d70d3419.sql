-- An ended instance whose days are over can be deleted. First a decision marks its records in all three modules, in one transaction, and only then
-- its data is cleared. Nothing decides that yet.

-- The note of a deleted instance: the row of its start, which stays so that its identity begins no second instance. It says when the instance was
-- deleted and how many days its version keeps an ended one. Clearing empties what it was started with and by whom.
ALTER TABLE bpmn_platform.confirmed_process_instances
  ADD COLUMN deleted_at_epoch_ms bigint CHECK (deleted_at_epoch_ms BETWEEN 0 AND 9007199254740991),
  ADD COLUMN deleted_after_days integer CHECK (deleted_after_days >= 0),
  DROP CONSTRAINT confirmed_process_instances_state_check,
  ADD CONSTRAINT confirmed_process_instances_state_check CHECK (
    state IN ('reserved', 'starting', 'indeterminate', 'confirmed', 'integrityFailure', 'addressTaken', 'deleted')
  ),
  DROP CONSTRAINT confirmed_process_instances_direct_start_command,
  ADD CONSTRAINT confirmed_process_instances_direct_start_command CHECK (
    (direct_start_command IS NULL AND state IN ('confirmed', 'deleted'))
    OR (
      direct_intent_json IS NOT NULL
      AND direct_start_command IS NOT NULL
      AND octet_length(direct_start_command) > 0
    )
  ),
  ADD CONSTRAINT confirmed_process_instances_deletion_check CHECK (
    (state = 'deleted') = (deleted_at_epoch_ms IS NOT NULL) AND (state = 'deleted') = (deleted_after_days IS NOT NULL)
  );

-- The notes, for the modules that do not own the starts.
CREATE VIEW bpmn_platform.deleted_instances (process_instance_id, deleted_at_epoch_ms, deleted_after_days) AS
  SELECT process_instance_id, deleted_at_epoch_ms, deleted_after_days FROM bpmn_platform.confirmed_process_instances WHERE state = 'deleted';

ALTER TABLE bpmn_platform_meta.schema_epoch
  DROP CONSTRAINT schema_epoch_epoch_check;

DO $migration$
DECLARE
  updated_rows integer;
  retained_rows integer;
BEGIN
  UPDATE bpmn_platform_meta.schema_epoch
  SET epoch = 65
  WHERE singleton = true AND epoch = 64;
  GET DIAGNOSTICS updated_rows = ROW_COUNT;
  SELECT count(*) INTO retained_rows
  FROM bpmn_platform_meta.schema_epoch;
  IF updated_rows <> 1 OR retained_rows <> 1 THEN
    RAISE EXCEPTION 'unexpected schema epoch before migration 0065';
  END IF;
END
$migration$;

ALTER TABLE bpmn_platform_meta.schema_epoch
  ADD CONSTRAINT schema_epoch_epoch_check CHECK (epoch = 65);
