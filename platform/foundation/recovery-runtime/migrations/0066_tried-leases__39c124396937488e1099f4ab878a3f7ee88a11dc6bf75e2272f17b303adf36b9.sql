-- The items of which an attempt settled nothing, in the order in which they are due again. While the engine answers nobody, the others gather in
-- their thousands, and the statement that looks for these several times a second would go through all of them.
CREATE INDEX recovery_leases_tried_idx
  ON bpmn_platform.recovery_leases (family, state, next_attempt_at, lease_expires_at, item_key)
  WHERE attempt_count > 0;

ALTER TABLE bpmn_platform_meta.schema_epoch
  DROP CONSTRAINT schema_epoch_epoch_check;

DO $migration$
DECLARE
  updated_rows integer;
  retained_rows integer;
BEGIN
  UPDATE bpmn_platform_meta.schema_epoch
  SET epoch = 66
  WHERE singleton = true AND epoch = 65;
  GET DIAGNOSTICS updated_rows = ROW_COUNT;
  SELECT count(*) INTO retained_rows
  FROM bpmn_platform_meta.schema_epoch;
  IF updated_rows <> 1 OR retained_rows <> 1 THEN
    RAISE EXCEPTION 'unexpected schema epoch before migration 0066';
  END IF;
END
$migration$;

ALTER TABLE bpmn_platform_meta.schema_epoch
  ADD CONSTRAINT schema_epoch_epoch_check CHECK (epoch = 66);
