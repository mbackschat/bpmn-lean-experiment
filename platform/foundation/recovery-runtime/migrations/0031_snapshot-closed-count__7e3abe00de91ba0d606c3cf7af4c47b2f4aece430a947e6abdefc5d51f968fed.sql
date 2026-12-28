-- A snapshot of the Work or the incident list has rows for the instances it found open alone. How many closed ones it passed
-- over stands in closed_count, so that its rows and this number together still cover every instance; a snapshot from before
-- has a row for each and passed over none. The index finds the open instances, and counts the closed ones, without reading
-- those that ended.
ALTER TABLE bpmn_platform.operate_incident_snapshot_generations
  ADD COLUMN closed_count bigint NOT NULL DEFAULT 0
    CONSTRAINT operate_incident_snapshot_generations_closed_bounds CHECK (closed_count BETWEEN 0 AND succeeded_count);

ALTER TABLE bpmn_platform.work_snapshot_generations
  ADD COLUMN closed_count bigint NOT NULL DEFAULT 0
    CONSTRAINT work_snapshot_generations_closed_bounds CHECK (closed_count BETWEEN 0 AND succeeded_count);

CREATE INDEX operate_process_instances_observation_population_idx
  ON bpmn_platform.operate_process_instances (observation, population_ordinal);

CREATE INDEX work_processes_observation_population_idx
  ON bpmn_platform.work_processes (observation, population_ordinal);

ALTER TABLE bpmn_platform_meta.schema_epoch
  DROP CONSTRAINT schema_epoch_epoch_check;

DO $migration$
DECLARE
  updated_rows integer;
  retained_rows integer;
BEGIN
  UPDATE bpmn_platform_meta.schema_epoch
  SET epoch = 31
  WHERE singleton = true AND epoch = 30;
  GET DIAGNOSTICS updated_rows = ROW_COUNT;
  SELECT count(*) INTO retained_rows
  FROM bpmn_platform_meta.schema_epoch;
  IF updated_rows <> 1 OR retained_rows <> 1 THEN
    RAISE EXCEPTION 'unexpected schema epoch before migration 0031';
  END IF;
END
$migration$;

ALTER TABLE bpmn_platform_meta.schema_epoch
  ADD CONSTRAINT schema_epoch_epoch_check CHECK (epoch = 31);
