-- What each instance adds to the step statistics of its definition version, and the sums over the instances that are final.
-- The transaction that writes a projection writes them. The tables begin empty: recovery counts the instances that are stored
-- already, one in each transaction, and a reader counts those still missing from their histories.
CREATE TABLE bpmn_platform.operate_step_contributions (
  process_instance_id bytea PRIMARY KEY REFERENCES bpmn_platform.operate_process_instances (process_instance_id),
  contribution_json text NOT NULL CHECK (length(contribution_json) > 0)
);

-- Whether the sums hold the instance. A reader looks for the others of one version and recovery for those among them that
-- were never counted, so neither passes over the finished ones.
ALTER TABLE bpmn_platform.operate_process_instances ADD COLUMN counted boolean NOT NULL DEFAULT false;
CREATE INDEX operate_process_instances_not_counted_idx
  ON bpmn_platform.operate_process_instances (process_id, definition_version, source_sha256, population_ordinal)
  WHERE NOT counted;

-- The sums have no CHECK against negative values: an upsert that takes an instance out proposes a negative row, which
-- PostgreSQL would check before it finds the stored one. A reader refuses a negative sum.
CREATE TABLE bpmn_platform.operate_step_population_totals (
  process_id bytea NOT NULL CHECK (octet_length(process_id) > 0),
  definition_version bigint NOT NULL CHECK (definition_version BETWEEN 1 AND 9007199254740991),
  source_sha256 text NOT NULL CHECK (source_sha256 ~ '^[0-9a-f]{64}$'),
  instances bigint NOT NULL,
  stopped_by_engine bigint NOT NULL,
  ended_outside_engine bigint NOT NULL,
  stopped_unknown bigint NOT NULL,
  without_steps bigint NOT NULL,
  PRIMARY KEY (process_id, definition_version, source_sha256)
);

CREATE TABLE bpmn_platform.operate_step_totals (
  process_id bytea NOT NULL,
  definition_version bigint NOT NULL,
  source_sha256 text NOT NULL,
  element_id bytea NOT NULL CHECK (octet_length(element_id) > 0),
  open_count bigint NOT NULL,
  completed_count bigint NOT NULL,
  cancelled_count bigint NOT NULL,
  PRIMARY KEY (process_id, definition_version, source_sha256, element_id)
);

ALTER TABLE bpmn_platform_meta.schema_epoch
  DROP CONSTRAINT schema_epoch_epoch_check;

DO $migration$
DECLARE
  updated_rows integer;
  retained_rows integer;
BEGIN
  UPDATE bpmn_platform_meta.schema_epoch
  SET epoch = 32
  WHERE singleton = true AND epoch = 31;
  GET DIAGNOSTICS updated_rows = ROW_COUNT;
  SELECT count(*) INTO retained_rows
  FROM bpmn_platform_meta.schema_epoch;
  IF updated_rows <> 1 OR retained_rows <> 1 THEN
    RAISE EXCEPTION 'unexpected schema epoch before migration 0032';
  END IF;
END
$migration$;

ALTER TABLE bpmn_platform_meta.schema_epoch
  ADD CONSTRAINT schema_epoch_epoch_check CHECK (epoch = 32);
