-- The number under which an engine, named by its first Run, registered a definition version: all that an instance which it began by
-- itself tells of its version. A version without a row was not asked for there yet. An engine never changes a number.
CREATE TABLE bpmn_platform.definition_engine_deployments (
  first_run_id text NOT NULL CHECK (length(first_run_id) > 0),
  process_id bytea NOT NULL,
  version bigint NOT NULL,
  deployment_id bigint NOT NULL CHECK (deployment_id BETWEEN 0 AND 9007199254740991),
  PRIMARY KEY (first_run_id, process_id, version),
  UNIQUE (first_run_id, deployment_id),
  FOREIGN KEY (process_id, version)
    REFERENCES bpmn_platform.definition_versions (process_id, version)
);

-- When the running instances that the engine began by itself in the last minutes are looked for again. One row at most.
CREATE TABLE bpmn_platform.operate_short_instance_search (
  singleton boolean PRIMARY KEY DEFAULT true CHECK (singleton),
  rests_until_epoch_ms bigint NOT NULL CHECK (rests_until_epoch_ms BETWEEN 0 AND 9007199254740991)
);

-- What the engine told of deployments whose number belongs to no version here.
CREATE TABLE bpmn_platform.operate_unrecorded_deployments (
  deployment_id bigint PRIMARY KEY CHECK (deployment_id BETWEEN 0 AND 9007199254740991),
  process_id text NOT NULL CHECK (length(process_id) > 0),
  source_sha256 text NOT NULL CHECK (source_sha256 ~ '^[0-9a-f]{64}$')
);

ALTER TABLE bpmn_platform_meta.schema_epoch
  DROP CONSTRAINT schema_epoch_epoch_check;

DO $migration$
DECLARE
  updated_rows integer;
  retained_rows integer;
BEGIN
  UPDATE bpmn_platform_meta.schema_epoch
  SET epoch = 40
  WHERE singleton = true AND epoch = 39;
  GET DIAGNOSTICS updated_rows = ROW_COUNT;
  SELECT count(*) INTO retained_rows
  FROM bpmn_platform_meta.schema_epoch;
  IF updated_rows <> 1 OR retained_rows <> 1 THEN
    RAISE EXCEPTION 'unexpected schema epoch before migration 0040';
  END IF;
END
$migration$;

ALTER TABLE bpmn_platform_meta.schema_epoch
  ADD CONSTRAINT schema_epoch_epoch_check CHECK (epoch = 40);
