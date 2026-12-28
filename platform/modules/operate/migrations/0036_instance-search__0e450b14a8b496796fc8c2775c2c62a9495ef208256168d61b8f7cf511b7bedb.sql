-- How far the engine's instances were searched for those the platform has no record of. One row at most. The times belong to the
-- engine of `first_run_id` and begin anew with another one. They lie in the database that a restore puts back, so a restored one
-- searches again from its own time on.
CREATE TABLE bpmn_platform.operate_instance_search (
  singleton boolean PRIMARY KEY DEFAULT true CHECK (singleton),
  revision bigint NOT NULL CHECK (revision BETWEEN 1 AND 9007199254740991),
  rests_until_epoch_ms bigint NOT NULL CHECK (rests_until_epoch_ms BETWEEN 0 AND 9007199254740991),
  first_run_id text CHECK (length(first_run_id) > 0),
  searched_to_epoch_ms bigint CHECK (searched_to_epoch_ms BETWEEN 0 AND 9007199254740991),
  daily_at_epoch_ms bigint CHECK (daily_at_epoch_ms BETWEEN 0 AND 9007199254740991),
  foreign_workflows bigint NOT NULL CHECK (foreign_workflows BETWEEN 0 AND 9007199254740991),
  -- Whether no round came through since the search began, or since the engine was not the known one or gave no answer.
  away boolean NOT NULL,
  -- The round that is under way, all NULL without one; `round_from_epoch_ms` is NULL as well where it searches everything.
  round_began_at_epoch_ms bigint CHECK (round_began_at_epoch_ms BETWEEN 0 AND 9007199254740991),
  round_from_epoch_ms bigint CHECK (round_from_epoch_ms BETWEEN 0 AND 9007199254740991),
  round_page text CHECK (length(round_page) > 0),
  round_foreign_workflows bigint CHECK (round_foreign_workflows BETWEEN 0 AND 9007199254740991),
  CHECK (first_run_id IS NOT NULL OR (searched_to_epoch_ms IS NULL AND round_began_at_epoch_ms IS NULL)),
  CHECK (searched_to_epoch_ms IS NOT NULL OR away),
  CHECK ((round_began_at_epoch_ms IS NULL) = (round_foreign_workflows IS NULL)),
  CHECK (round_began_at_epoch_ms IS NOT NULL OR (round_from_epoch_ms IS NULL AND round_page IS NULL))
);

-- The instances of that engine without a record. One that a caller started has its definition, one the engine began by itself its
-- deployment's number. `asks_at_epoch_ms` is when the engine is asked for its start, `unasked` until then.
CREATE TABLE bpmn_platform.operate_unrecorded_instances (
  process_instance_id bytea PRIMARY KEY CHECK (octet_length(process_instance_id) > 0),
  definition_json text CHECK (length(definition_json) > 0),
  deployment_id bigint CHECK (deployment_id BETWEEN 0 AND 9007199254740991),
  start_state text NOT NULL CHECK (start_state IN ('unasked','undecided','committed')),
  asks_at_epoch_ms bigint NOT NULL CHECK (asks_at_epoch_ms BETWEEN 0 AND 9007199254740991),
  CHECK ((definition_json IS NULL) <> (deployment_id IS NULL))
);

CREATE INDEX operate_unrecorded_instances_due
  ON bpmn_platform.operate_unrecorded_instances (asks_at_epoch_ms, process_instance_id);

ALTER TABLE bpmn_platform_meta.schema_epoch
  DROP CONSTRAINT schema_epoch_epoch_check;

DO $migration$
DECLARE
  updated_rows integer;
  retained_rows integer;
BEGIN
  UPDATE bpmn_platform_meta.schema_epoch
  SET epoch = 36
  WHERE singleton = true AND epoch = 35;
  GET DIAGNOSTICS updated_rows = ROW_COUNT;
  SELECT count(*) INTO retained_rows
  FROM bpmn_platform_meta.schema_epoch;
  IF updated_rows <> 1 OR retained_rows <> 1 THEN
    RAISE EXCEPTION 'unexpected schema epoch before migration 0036';
  END IF;
END
$migration$;

ALTER TABLE bpmn_platform_meta.schema_epoch
  ADD CONSTRAINT schema_epoch_epoch_check CHECK (epoch = 36);
