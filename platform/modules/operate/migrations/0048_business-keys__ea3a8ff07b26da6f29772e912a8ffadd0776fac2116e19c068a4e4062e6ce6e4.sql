-- What a business calls an instance, such as an order number: the key of a started instance and the own key of each one it calls, only
-- where there is one. Several instances may have the same key. The keys of called instances are also in the stored steps, but a list
-- would have to read whole histories for them. Instances from before this migration have no row.
CREATE TABLE bpmn_platform.operate_business_keys (
  hosting_process_instance_id bytea NOT NULL REFERENCES bpmn_platform.operate_process_instances (process_instance_id),
  process_instance_id bytea NOT NULL CHECK (octet_length(process_instance_id) > 0),
  process_id bytea NOT NULL CHECK (octet_length(process_id) > 0),
  business_key bytea NOT NULL CHECK (octet_length(business_key) > 0),
  PRIMARY KEY (hosting_process_instance_id, process_instance_id)
);

ALTER TABLE bpmn_platform_meta.schema_epoch
  DROP CONSTRAINT schema_epoch_epoch_check;

DO $migration$
DECLARE
  updated_rows integer;
  retained_rows integer;
BEGIN
  UPDATE bpmn_platform_meta.schema_epoch
  SET epoch = 48
  WHERE singleton = true AND epoch = 47;
  GET DIAGNOSTICS updated_rows = ROW_COUNT;
  SELECT count(*) INTO retained_rows
  FROM bpmn_platform_meta.schema_epoch;
  IF updated_rows <> 1 OR retained_rows <> 1 THEN
    RAISE EXCEPTION 'unexpected schema epoch before migration 0048';
  END IF;
END
$migration$;

ALTER TABLE bpmn_platform_meta.schema_epoch
  ADD CONSTRAINT schema_epoch_epoch_check CHECK (epoch = 48);
