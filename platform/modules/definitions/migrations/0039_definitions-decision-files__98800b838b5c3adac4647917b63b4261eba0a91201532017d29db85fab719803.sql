-- The DMN files deployed with a definition version, by name. Their bytes stand in the artifact store like the source's. A version
-- deployed before this migration has no row and lists no file: it calls no decision, since its deployment would have been refused.
CREATE TABLE bpmn_platform.definition_decision_files (
  process_id bytea NOT NULL,
  version bigint NOT NULL,
  name text NOT NULL CHECK (length(name) > 0),
  sha256 text NOT NULL REFERENCES bpmn_platform.exact_artifacts (sha256),
  byte_length integer NOT NULL CHECK (byte_length > 0),
  decisions_json text NOT NULL CHECK (jsonb_typeof(decisions_json::jsonb) = 'array'),
  PRIMARY KEY (process_id, version, name),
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
  SET epoch = 39
  WHERE singleton = true AND epoch = 38;
  GET DIAGNOSTICS updated_rows = ROW_COUNT;
  SELECT count(*) INTO retained_rows
  FROM bpmn_platform_meta.schema_epoch;
  IF updated_rows <> 1 OR retained_rows <> 1 THEN
    RAISE EXCEPTION 'unexpected schema epoch before migration 0039';
  END IF;
END
$migration$;

ALTER TABLE bpmn_platform_meta.schema_epoch
  ADD CONSTRAINT schema_epoch_epoch_check CHECK (epoch = 39);
