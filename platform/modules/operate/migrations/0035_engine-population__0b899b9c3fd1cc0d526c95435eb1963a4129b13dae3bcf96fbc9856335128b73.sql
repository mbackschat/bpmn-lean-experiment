-- The engine this store belongs to: the first Run of its ingress in Temporal, and how far the ingress was seen. One row at most,
-- written with each look at Temporal that was answered; `first_run_id` is NULL while no engine was ever met.
CREATE TABLE bpmn_platform.operate_engine_population (
  singleton boolean PRIMARY KEY DEFAULT true CHECK (singleton),
  revision bigint NOT NULL CHECK (revision BETWEEN 1 AND 9007199254740991),
  looked_at_epoch_ms bigint NOT NULL CHECK (looked_at_epoch_ms BETWEEN 0 AND 9007199254740991),
  first_run_id text CHECK (length(first_run_id) > 0),
  recorded_at_epoch_ms bigint CHECK (recorded_at_epoch_ms BETWEEN 0 AND 9007199254740991),
  -- Since when every look that was answered found this engine, NULL where the last one did not.
  same_since_epoch_ms bigint CHECK (same_since_epoch_ms BETWEEN 0 AND 9007199254740991),
  seen_run_started_at_epoch_ms bigint CHECK (seen_run_started_at_epoch_ms BETWEEN 0 AND 9007199254740991),
  seen_history_length bigint CHECK (seen_history_length BETWEEN 0 AND 9007199254740991),
  seen_at_epoch_ms bigint CHECK (seen_at_epoch_ms BETWEEN 0 AND 9007199254740991),
  -- Since when Temporal shows less of the ingress than was seen, NULL while it does not.
  older_since_epoch_ms bigint CHECK (older_since_epoch_ms BETWEEN 0 AND 9007199254740991),
  CHECK (num_nonnulls(first_run_id, recorded_at_epoch_ms, seen_run_started_at_epoch_ms, seen_history_length, seen_at_epoch_ms) IN (0, 5)),
  CHECK (first_run_id IS NOT NULL OR (same_since_epoch_ms IS NULL AND older_since_epoch_ms IS NULL))
);

ALTER TABLE bpmn_platform_meta.schema_epoch
  DROP CONSTRAINT schema_epoch_epoch_check;

DO $migration$
DECLARE
  updated_rows integer;
  retained_rows integer;
BEGIN
  UPDATE bpmn_platform_meta.schema_epoch
  SET epoch = 35
  WHERE singleton = true AND epoch = 34;
  GET DIAGNOSTICS updated_rows = ROW_COUNT;
  SELECT count(*) INTO retained_rows
  FROM bpmn_platform_meta.schema_epoch;
  IF updated_rows <> 1 OR retained_rows <> 1 THEN
    RAISE EXCEPTION 'unexpected schema epoch before migration 0035';
  END IF;
END
$migration$;

ALTER TABLE bpmn_platform_meta.schema_epoch
  ADD CONSTRAINT schema_epoch_epoch_check CHECK (epoch = 35);
