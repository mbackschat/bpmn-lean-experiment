-- An earlier worker failed the snapshot item of an instance over one task or incident Product 2 cannot show. A failed item
-- is never claimed again, so every later list waited for it. The failed items of the two snapshot families move to a
-- family no worker claims: their diagnoses stay as they are, and each instance is read once more. One that is really
-- damaged fails again, under its own family, and stays failed.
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
    RAISE EXCEPTION 'a recovery worker still holds a snapshot item before migration 0022: stop every earlier worker, wait for its leases to expire and migrate again';
  END IF;
END
$migration$;

UPDATE bpmn_platform.recovery_leases
SET family = family || '.before-epoch-22'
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
  SET epoch = 22
  WHERE singleton = true AND epoch = 21;
  GET DIAGNOSTICS updated_rows = ROW_COUNT;
  SELECT count(*) INTO retained_rows
  FROM bpmn_platform_meta.schema_epoch;
  IF updated_rows <> 1 OR retained_rows <> 1 THEN
    RAISE EXCEPTION 'unexpected schema epoch before migration 0022';
  END IF;
END
$migration$;

ALTER TABLE bpmn_platform_meta.schema_epoch
  ADD CONSTRAINT schema_epoch_epoch_check CHECK (epoch = 22);
