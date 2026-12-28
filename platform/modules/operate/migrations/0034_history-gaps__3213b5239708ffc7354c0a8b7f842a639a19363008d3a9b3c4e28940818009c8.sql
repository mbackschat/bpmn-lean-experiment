-- Asked first, since what follows keeps every reader out until the end.
DO $migration$
BEGIN
  -- An earlier worker that still runs would fail such items anew. One it holds now gives it away.
  IF EXISTS (
    SELECT 1
    FROM bpmn_platform.recovery_leases
    WHERE family IN ('operate.committed-execution', 'operate.flow-node-occurrence')
      AND state = 'leased'
      AND lease_expires_at > clock_timestamp()
  ) THEN
    RAISE EXCEPTION 'a recovery worker still holds a history item before migration 0034: stop every earlier worker, wait for its leases to expire and migrate again';
  END IF;
END
$migration$;

-- What the engine could no longer reach of an instance when the platform came to read it. The batches after a gap follow on
-- `through_revision`, and the occurrences of that instance stop before its first gap for good (`lost`).
CREATE TABLE bpmn_platform.operate_execution_history_gaps (
  process_instance_id bytea NOT NULL
    REFERENCES bpmn_platform.operate_execution_publications (process_instance_id),
  after_revision bigint NOT NULL CHECK (after_revision BETWEEN 0 AND 9007199254740991),
  through_revision bigint NOT NULL CHECK (through_revision BETWEEN 1 AND 9007199254740991),
  noticed_at_epoch_ms bigint NOT NULL CHECK (noticed_at_epoch_ms BETWEEN 0 AND 9007199254740991),
  early boolean NOT NULL,
  PRIMARY KEY (process_instance_id, after_revision),
  CHECK (through_revision > after_revision)
);

-- Lists the gaps noticed last first.
CREATE INDEX operate_execution_history_gaps_noticed_at_idx
  ON bpmn_platform.operate_execution_history_gaps (noticed_at_epoch_ms);

ALTER TABLE bpmn_platform.operate_flow_node_occurrence_publications
  DROP CONSTRAINT operate_flow_node_occurrence_publications_status_check;

ALTER TABLE bpmn_platform.operate_flow_node_occurrence_publications
  ADD CONSTRAINT operate_flow_node_occurrence_publications_status_check CHECK (
    status IN ('healthy', 'gap', 'unavailable', 'endedOutside', 'lost')
  );

ALTER TABLE bpmn_platform.operate_step_population_totals
  ADD COLUMN with_gap bigint NOT NULL DEFAULT 0;

-- Until when the execution of an instance is known to be read whole, `NULL` once nothing can follow. It may lie minutes back.
-- 0 is a time nobody knows, which the next reading replaces.
ALTER TABLE bpmn_platform.operate_process_instances
  ADD COLUMN history_read_at_epoch_ms bigint CHECK (history_read_at_epoch_ms BETWEEN 0 AND 9007199254740991);

UPDATE bpmn_platform.operate_process_instances AS process
SET history_read_at_epoch_ms = COALESCE(
  (
    SELECT execution.last_complete_observed_at_epoch_ms
    FROM bpmn_platform.operate_execution_publications AS execution
    WHERE execution.process_instance_id = process.process_instance_id
  ),
  process.registered_at_epoch_ms,
  0
)
WHERE NOT EXISTS (
  SELECT 1
  FROM bpmn_platform.operate_execution_publications AS execution
  WHERE execution.process_instance_id = process.process_instance_id
    AND (execution.status = 'endedOutside' OR (
      execution.status = 'healthy'
      AND execution.current_json IS NOT NULL
      AND execution.head_revision = execution.producer_head_revision
      AND (execution.current_process_status <> 'running' OR execution.current_stopped IS NOT NULL)
    ))
);

ALTER TABLE bpmn_platform.operate_process_instances
  ALTER COLUMN history_read_at_epoch_ms SET DEFAULT floor(extract(epoch FROM clock_timestamp()) * 1000)::bigint;

-- Since when the engine does not know the instance, `NULL` while it does. It is asked for again and again: Temporal may have
-- deleted the instance after its end, but a Worker may as well have been connected to another server.
ALTER TABLE bpmn_platform.operate_process_instances
  ADD COLUMN unknown_to_engine_since_epoch_ms bigint CHECK (unknown_to_engine_since_epoch_ms BETWEEN 0 AND 9007199254740991);

CREATE INDEX operate_process_instances_history_read_at_idx
  ON bpmn_platform.operate_process_instances (history_read_at_epoch_ms)
  WHERE history_read_at_epoch_ms IS NOT NULL AND unknown_to_engine_since_epoch_ms IS NULL;

CREATE INDEX operate_process_instances_unknown_to_engine_idx
  ON bpmn_platform.operate_process_instances (unknown_to_engine_since_epoch_ms)
  WHERE unknown_to_engine_since_epoch_ms IS NOT NULL;

-- An earlier worker failed the history of an instance for good where steps were gone, and under one other code where the
-- engine did not know the instance or refused its history. The failed items move to a family no worker claims, where their
-- diagnoses stay as they are, and each history is read once more: what is retained of it is whole up to its head, so that
-- the gap can be entered there, and a history that is still refused is given up again.
UPDATE bpmn_platform.recovery_leases
SET family = family || '.before-epoch-34'
WHERE family IN ('operate.committed-execution', 'operate.flow-node-occurrence')
  AND state = 'failed'
  AND failure_code IN ('producerGap', 'impossibleAuthority');

ALTER TABLE bpmn_platform_meta.schema_epoch
  DROP CONSTRAINT schema_epoch_epoch_check;

DO $migration$
DECLARE
  updated_rows integer;
  retained_rows integer;
BEGIN
  UPDATE bpmn_platform_meta.schema_epoch
  SET epoch = 34
  WHERE singleton = true AND epoch = 33;
  GET DIAGNOSTICS updated_rows = ROW_COUNT;
  SELECT count(*) INTO retained_rows
  FROM bpmn_platform_meta.schema_epoch;
  IF updated_rows <> 1 OR retained_rows <> 1 THEN
    RAISE EXCEPTION 'unexpected schema epoch before migration 0034';
  END IF;
END
$migration$;

ALTER TABLE bpmn_platform_meta.schema_epoch
  ADD CONSTRAINT schema_epoch_epoch_check CHECK (epoch = 34);
