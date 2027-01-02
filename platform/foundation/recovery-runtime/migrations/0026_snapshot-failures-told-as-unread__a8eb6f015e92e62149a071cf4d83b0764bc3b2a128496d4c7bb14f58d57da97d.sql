-- An earlier worker failed the snapshot item of a damaged instance for good, and every later list waited for it. Such an
-- instance is now told as unread and read again with every list. The failed items of the two snapshot families move to a
-- family no worker claims, where their diagnoses stay as they are.
DO $migration$
BEGIN
  -- An earlier worker that still runs would fail such items anew. One it holds now gives it away.
  IF EXISTS (
    SELECT 1
    FROM bpmn_platform.recovery_leases
    WHERE family IN ('work.snapshot', 'operate.incident-snapshot')
      AND state = 'leased'
      AND lease_expires_at > clock_timestamp()
  ) THEN
    RAISE EXCEPTION 'a recovery worker still holds a snapshot item before migration 0026: stop every earlier worker, wait for its leases to expire and migrate again';
  END IF;
END
$migration$;

UPDATE bpmn_platform.recovery_leases
SET family = family || '.before-epoch-26'
WHERE family IN ('work.snapshot', 'operate.incident-snapshot')
  AND state = 'failed';

ALTER TABLE bpmn_platform_meta.schema_epoch
  DROP CONSTRAINT schema_epoch_epoch_check;

DO $migration$
DECLARE
  updated_rows integer;
  retained_rows integer;
BEGIN
  UPDATE bpmn_platform_meta.schema_epoch
  SET epoch = 26
  WHERE singleton = true AND epoch = 25;
  GET DIAGNOSTICS updated_rows = ROW_COUNT;
  SELECT count(*) INTO retained_rows
  FROM bpmn_platform_meta.schema_epoch;
  IF updated_rows <> 1 OR retained_rows <> 1 THEN
    RAISE EXCEPTION 'unexpected schema epoch before migration 0026';
  END IF;
END
$migration$;

ALTER TABLE bpmn_platform_meta.schema_epoch
  ADD CONSTRAINT schema_epoch_epoch_check CHECK (epoch = 26);
