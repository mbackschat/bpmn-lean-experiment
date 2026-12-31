DO $migration$
BEGIN
  -- An earlier worker that still runs would write a stop without its time, which is refused below, and the item would fail.
  IF EXISTS (
    SELECT 1
    FROM bpmn_platform.recovery_leases
    WHERE family = 'operate.committed-execution'
      AND state = 'leased'
      AND lease_expires_at > clock_timestamp()
  ) THEN
    RAISE EXCEPTION 'a recovery worker still holds a history item before migration 0049: stop every earlier worker, wait for its leases to expire and migrate again';
  END IF;
END
$migration$;

-- When an instance was first read as one that goes on no more although its Process did not end. The first such header keeps
-- its time. One from before this migration gets the time of its last whole reading, after which nothing was read of it, or else
-- the time of this migration. An instance that an operator released stands in the list of the releases and not here.
ALTER TABLE bpmn_platform.operate_execution_publications
  ADD COLUMN stop_noticed_at_epoch_ms bigint CHECK (stop_noticed_at_epoch_ms BETWEEN 0 AND 9007199254740991);

UPDATE bpmn_platform.operate_execution_publications
SET stop_noticed_at_epoch_ms = COALESCE(last_complete_observed_at_epoch_ms, floor(extract(epoch FROM clock_timestamp()) * 1000)::bigint)
WHERE status = 'endedOutside' OR (current_stopped IS NOT NULL AND status <> 'released');

ALTER TABLE bpmn_platform.operate_execution_publications
  ADD CONSTRAINT operate_execution_publications_stop_noticed_check CHECK (
    (stop_noticed_at_epoch_ms IS NOT NULL) = (status = 'endedOutside' OR (current_stopped IS NOT NULL AND status <> 'released'))
  );

-- Holds the stopped instances alone, so that all of them are counted and named, the one noticed last first, however many others
-- there are.
CREATE INDEX operate_execution_publications_stop_noticed_at_idx
  ON bpmn_platform.operate_execution_publications (stop_noticed_at_epoch_ms, process_instance_id)
  WHERE stop_noticed_at_epoch_ms IS NOT NULL;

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
