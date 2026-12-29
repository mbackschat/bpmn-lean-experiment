-- Which instances somebody looks at whose stored history is too old for the page, or soon will be. The servers write a wish, and the
-- recovery Workers read such an instance before its turn. A wish counts for a minute, and the writes of later ones delete it. It
-- refers to no registration: the check of that would wait for whoever just stores a reading of the instance, and a wish must not wait.
CREATE TABLE bpmn_platform.operate_reading_wishes (
  process_instance_id bytea PRIMARY KEY CHECK (octet_length(process_instance_id) > 0),
  asked_at_epoch_ms bigint NOT NULL CHECK (asked_at_epoch_ms BETWEEN 0 AND 9007199254740991)
);

CREATE INDEX operate_reading_wishes_asked_at_idx
  ON bpmn_platform.operate_reading_wishes (asked_at_epoch_ms);

ALTER TABLE bpmn_platform_meta.schema_epoch
  DROP CONSTRAINT schema_epoch_epoch_check;

DO $migration$
DECLARE
  updated_rows integer;
  retained_rows integer;
BEGIN
  UPDATE bpmn_platform_meta.schema_epoch
  SET epoch = 45
  WHERE singleton = true AND epoch = 44;
  GET DIAGNOSTICS updated_rows = ROW_COUNT;
  SELECT count(*) INTO retained_rows
  FROM bpmn_platform_meta.schema_epoch;
  IF updated_rows <> 1 OR retained_rows <> 1 THEN
    RAISE EXCEPTION 'unexpected schema epoch before migration 0045';
  END IF;
END
$migration$;

ALTER TABLE bpmn_platform_meta.schema_epoch
  ADD CONSTRAINT schema_epoch_epoch_check CHECK (epoch = 45);
