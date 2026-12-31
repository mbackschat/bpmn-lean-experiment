-- What a stored version declares and calls, and once it is registered the engine's own numbers of its processes and the versions its
-- calls reach. A version stored before this migration has no row: it calls no process of another file, since its deployment would
-- have been refused.
CREATE TABLE bpmn_platform.definition_processes (
  process_id bytea NOT NULL,
  version bigint NOT NULL,
  declared_json text NOT NULL CHECK (jsonb_typeof(declared_json::jsonb) = 'array'),
  called_json text NOT NULL CHECK (jsonb_typeof(called_json::jsonb) = 'array'),
  engine_versions_json text CHECK (jsonb_typeof(engine_versions_json::jsonb) = 'array'),
  calls_json text CHECK (jsonb_typeof(calls_json::jsonb) = 'array'),
  PRIMARY KEY (process_id, version),
  FOREIGN KEY (process_id, version)
    REFERENCES bpmn_platform.definition_versions (process_id, version)
);

ALTER TABLE bpmn_platform_meta.schema_epoch
  DROP CONSTRAINT schema_epoch_epoch_check;

DO $migration$
DECLARE
  updated_rows integer;
  retained_rows integer;
BEGIN
  UPDATE bpmn_platform_meta.schema_epoch
  SET epoch = 49
  WHERE singleton = true AND epoch = 48;
  GET DIAGNOSTICS updated_rows = ROW_COUNT;
  SELECT count(*) INTO retained_rows
  FROM bpmn_platform_meta.schema_epoch;
  IF updated_rows <> 1 OR retained_rows <> 1 THEN
    RAISE EXCEPTION 'unexpected schema epoch before migration 0049';
  END IF;
END
$migration$;

ALTER TABLE bpmn_platform_meta.schema_epoch
  ADD CONSTRAINT schema_epoch_epoch_check CHECK (epoch = 49);
