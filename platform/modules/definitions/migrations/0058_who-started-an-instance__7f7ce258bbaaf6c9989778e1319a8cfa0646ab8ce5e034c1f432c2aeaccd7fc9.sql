-- A start tells who began it. An instance was started by a person or program with a name, or by nobody, as a planned date or a
-- Timer begins one. Every stored start has neither and says by that that its starter is not known.
ALTER TABLE bpmn_platform.confirmed_process_instances
  ADD COLUMN starter_kind text CHECK (starter_kind IN ('person', 'nobody')),
  ADD COLUMN started_by bytea CHECK (octet_length(started_by) > 0),
  ADD CONSTRAINT confirmed_process_instances_starter_check
    CHECK ((starter_kind IS NOT DISTINCT FROM 'person') = (started_by IS NOT NULL));

ALTER TABLE bpmn_platform.message_start_publications
  ADD COLUMN started_by bytea CHECK (octet_length(started_by) > 0);

ALTER TABLE bpmn_platform_meta.schema_epoch
  DROP CONSTRAINT schema_epoch_epoch_check;

DO $migration$
DECLARE
  updated_rows integer;
  retained_rows integer;
BEGIN
  UPDATE bpmn_platform_meta.schema_epoch
  SET epoch = 58
  WHERE singleton = true AND epoch = 57;
  GET DIAGNOSTICS updated_rows = ROW_COUNT;
  SELECT count(*) INTO retained_rows
  FROM bpmn_platform_meta.schema_epoch;
  IF updated_rows <> 1 OR retained_rows <> 1 THEN
    RAISE EXCEPTION 'unexpected schema epoch before migration 0058';
  END IF;
END
$migration$;

ALTER TABLE bpmn_platform_meta.schema_epoch
  ADD CONSTRAINT schema_epoch_epoch_check CHECK (epoch = 58);
