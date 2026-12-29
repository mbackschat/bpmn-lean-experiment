-- Asked first, since what follows keeps every reader out until the end.
DO $migration$
BEGIN
  -- An earlier worker that still runs does not know the status of a released instance and would give its history up for good.
  IF EXISTS (
    SELECT 1
    FROM bpmn_platform.recovery_leases
    WHERE family IN ('operate.committed-execution', 'operate.flow-node-occurrence')
      AND state = 'leased'
      AND lease_expires_at > clock_timestamp()
  ) THEN
    RAISE EXCEPTION 'a recovery worker still holds a history item before migration 0041: stop every earlier worker, wait for its leases to expire and migrate again';
  END IF;
END
$migration$;

-- An operator's release of instances that the engine does not know: who, when and against which engine. No row here is changed or
-- removed again.
CREATE TABLE bpmn_platform.operate_instance_releases (
  release_id text PRIMARY KEY CHECK (release_id ~ '^[0-9a-f]{8}(-[0-9a-f]{4}){3}-[0-9a-f]{12}$'),
  actor_id bytea NOT NULL CHECK (octet_length(actor_id) > 0),
  recorded_at_epoch_ms bigint NOT NULL CHECK (recorded_at_epoch_ms BETWEEN 0 AND 9007199254740991),
  first_run_id text NOT NULL CHECK (length(first_run_id) > 0),
  temporal_put_back boolean NOT NULL,
  instances bigint NOT NULL CHECK (instances BETWEEN 1 AND 200)
);

CREATE INDEX operate_instance_releases_recorded_at_idx
  ON bpmn_platform.operate_instance_releases (recorded_at_epoch_ms);

-- What was known of each instance when it was released. An instance is released once.
CREATE TABLE bpmn_platform.operate_released_instances (
  process_instance_id bytea PRIMARY KEY REFERENCES bpmn_platform.operate_process_instances (process_instance_id),
  release_id text NOT NULL REFERENCES bpmn_platform.operate_instance_releases (release_id),
  cause text NOT NULL CHECK (cause IN ('expected', 'tooEarly')),
  unknown_since_epoch_ms bigint NOT NULL CHECK (unknown_since_epoch_ms BETWEEN 0 AND 9007199254740991),
  last_read_at_epoch_ms bigint CHECK (last_read_at_epoch_ms BETWEEN 1 AND 9007199254740991)
);

CREATE INDEX operate_released_instances_release_idx
  ON bpmn_platform.operate_released_instances (release_id);

-- When the engine is asked again for a released instance, and since when it runs there after all.
CREATE TABLE bpmn_platform.operate_released_instance_watch (
  process_instance_id bytea PRIMARY KEY REFERENCES bpmn_platform.operate_released_instances (process_instance_id),
  asks_at_epoch_ms bigint NOT NULL CHECK (asks_at_epoch_ms BETWEEN 0 AND 9007199254740991),
  running_since_epoch_ms bigint CHECK (running_since_epoch_ms BETWEEN 0 AND 9007199254740991)
);

CREATE INDEX operate_released_instance_watch_asks_at_idx
  ON bpmn_platform.operate_released_instance_watch (asks_at_epoch_ms);

CREATE INDEX operate_released_instance_watch_running_idx
  ON bpmn_platform.operate_released_instance_watch (running_since_epoch_ms) WHERE running_since_epoch_ms IS NOT NULL;

ALTER TABLE bpmn_platform.operate_execution_publications
  DROP CONSTRAINT operate_execution_publications_status_check;

ALTER TABLE bpmn_platform.operate_execution_publications
  ADD CONSTRAINT operate_execution_publications_status_check CHECK (
    status IN ('healthy', 'gap', 'unavailable', 'endedOutside', 'released')
  );

ALTER TABLE bpmn_platform.operate_step_population_totals
  ADD COLUMN released bigint NOT NULL DEFAULT 0;

ALTER TABLE bpmn_platform_meta.schema_epoch
  DROP CONSTRAINT schema_epoch_epoch_check;

DO $migration$
DECLARE
  updated_rows integer;
  retained_rows integer;
BEGIN
  UPDATE bpmn_platform_meta.schema_epoch
  SET epoch = 41
  WHERE singleton = true AND epoch = 40;
  GET DIAGNOSTICS updated_rows = ROW_COUNT;
  SELECT count(*) INTO retained_rows
  FROM bpmn_platform_meta.schema_epoch;
  IF updated_rows <> 1 OR retained_rows <> 1 THEN
    RAISE EXCEPTION 'unexpected schema epoch before migration 0041';
  END IF;
END
$migration$;

ALTER TABLE bpmn_platform_meta.schema_epoch
  ADD CONSTRAINT schema_epoch_epoch_check CHECK (epoch = 41);
