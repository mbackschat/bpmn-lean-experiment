-- Finds the instances of one exact business key. The index is over the key's digest, because a key that a Call Activity computed can be
-- longer than what an index entry should carry, and the key itself is compared afterwards.
CREATE INDEX operate_business_keys_digest_idx
  ON bpmn_platform.operate_business_keys (sha256(business_key), hosting_process_instance_id);

-- The business key that a Message start was published with. A repeat is compared with it, and a start that recovery sends takes it from
-- here. It is empty for a start without a key and for every one from before this migration.
ALTER TABLE bpmn_platform.message_start_publications
  ADD COLUMN business_key bytea CHECK (octet_length(business_key) > 0);

ALTER TABLE bpmn_platform_meta.schema_epoch
  DROP CONSTRAINT schema_epoch_epoch_check;

DO $migration$
DECLARE
  updated_rows integer;
  retained_rows integer;
BEGIN
  UPDATE bpmn_platform_meta.schema_epoch
  SET epoch = 50
  WHERE singleton = true AND epoch = 49;
  GET DIAGNOSTICS updated_rows = ROW_COUNT;
  SELECT count(*) INTO retained_rows
  FROM bpmn_platform_meta.schema_epoch;
  IF updated_rows <> 1 OR retained_rows <> 1 THEN
    RAISE EXCEPTION 'unexpected schema epoch before migration 0050';
  END IF;
END
$migration$;

ALTER TABLE bpmn_platform_meta.schema_epoch
  ADD CONSTRAINT schema_epoch_epoch_check CHECK (epoch = 50);
