-- The timer that starts instances of a stored definition version by itself: what is wanted of it, who decided that, and what the engine
-- last told of it. A version without a Timer start has no row.
CREATE TABLE bpmn_platform.definition_timer_starts (
  process_id bytea NOT NULL,
  version bigint NOT NULL,
  start_event_id text NOT NULL CHECK (length(start_event_id) > 0),
  schedule_json text,
  wanted text NOT NULL CHECK (wanted IN ('active', 'held')),
  revision bigint NOT NULL CHECK (revision BETWEEN 1 AND 9007199254740991),
  set_by text NOT NULL CHECK (set_by IN ('default', 'inherited', 'deployment', 'operator', 'engine', 'update', 'recovered')),
  set_by_actor text,
  set_from_version bigint CHECK (set_from_version > 0),
  set_at_epoch_ms bigint NOT NULL CHECK (set_at_epoch_ms BETWEEN 0 AND 9007199254740991),
  confirmed boolean NOT NULL,
  begins_held boolean NOT NULL,
  engine_state text CHECK (engine_state IN ('active', 'held', 'finished', 'replaced', 'stopped')),
  engine_timer_json text,
  next_due_epoch_ms bigint,
  read_at_epoch_ms bigint,
  engine_lacks text CHECK (engine_lacks IN ('version', 'laterVersion')),
  needs_attention boolean NOT NULL,
  writes bigint NOT NULL CHECK (writes BETWEEN 1 AND 9007199254740991),
  CHECK ((set_by_actor IS NOT NULL) = (set_by = 'operator')),
  CHECK (set_by = 'engine' OR (set_from_version IS NOT NULL) = (set_by = 'inherited')),
  CHECK ((engine_timer_json IS NULL) = (engine_state IS NULL)),
  PRIMARY KEY (process_id, version),
  FOREIGN KEY (process_id, version)
    REFERENCES bpmn_platform.definition_versions (process_id, version)
);

-- Every version stored before this migration is held: no update may start work that never ran. One that a later registered version
-- replaced runs no timer.
INSERT INTO bpmn_platform.definition_timer_starts (
  process_id, version, start_event_id, wanted, revision, set_by, set_at_epoch_ms, confirmed, begins_held, needs_attention, writes
)
SELECT definition.process_id, definition.version, definition.start_capabilities_json::jsonb #>> '{timerStarts,0,startEventId}',
  'held', 1, 'update', floor(extract(epoch FROM clock_timestamp()) * 1000)::bigint, false, true, false, 1
FROM bpmn_platform.definition_versions AS definition
LEFT JOIN (
  SELECT process_id, MAX(version) AS version
  FROM bpmn_platform.definition_engine_registrations WHERE state = 'registered' GROUP BY process_id
) AS running USING (process_id)
WHERE definition.version >= COALESCE(running.version, 0)
  AND definition.start_capabilities_json::jsonb #>> '{timerStarts,0,startEventId}' IS NOT NULL;

-- That somebody is done with the first dates that a timer started nothing for, one count for each reason.
CREATE TABLE bpmn_platform.definition_timer_start_marks (
  process_id bytea NOT NULL,
  version bigint NOT NULL,
  reason text NOT NULL CHECK (reason IN ('refused', 'skipped', 'answerLost')),
  refusal text NOT NULL,
  count bigint NOT NULL CHECK (count BETWEEN 1 AND 9007199254740991),
  actor_id text NOT NULL CHECK (length(actor_id) > 0),
  at_epoch_ms bigint NOT NULL CHECK (at_epoch_ms BETWEEN 0 AND 9007199254740991),
  CHECK ((refusal = '') = (reason <> 'refused')),
  PRIMARY KEY (process_id, version, reason, refusal),
  FOREIGN KEY (process_id, version)
    REFERENCES bpmn_platform.definition_timer_starts (process_id, version)
);

-- Who started an instance by hand of a version that a timer starts as well, also of one that the first part gave no timer. It is written
-- before the engine is asked, so an instance that never began can have a row.
CREATE TABLE bpmn_platform.definition_starts_by_hand (
  process_instance_id bytea PRIMARY KEY,
  process_id bytea NOT NULL,
  version bigint NOT NULL,
  actor_id text NOT NULL CHECK (length(actor_id) > 0),
  at_epoch_ms bigint NOT NULL CHECK (at_epoch_ms BETWEEN 0 AND 9007199254740991),
  FOREIGN KEY (process_id, version)
    REFERENCES bpmn_platform.definition_versions (process_id, version)
);

CREATE INDEX definition_starts_by_hand_latest_idx
  ON bpmn_platform.definition_starts_by_hand (process_id, version, at_epoch_ms);

ALTER TABLE bpmn_platform_meta.schema_epoch
  DROP CONSTRAINT schema_epoch_epoch_check;

DO $migration$
DECLARE
  updated_rows integer;
  retained_rows integer;
BEGIN
  UPDATE bpmn_platform_meta.schema_epoch
  SET epoch = 42
  WHERE singleton = true AND epoch = 41;
  GET DIAGNOSTICS updated_rows = ROW_COUNT;
  SELECT count(*) INTO retained_rows
  FROM bpmn_platform_meta.schema_epoch;
  IF updated_rows <> 1 OR retained_rows <> 1 THEN
    RAISE EXCEPTION 'unexpected schema epoch before migration 0042';
  END IF;
END
$migration$;

ALTER TABLE bpmn_platform_meta.schema_epoch
  ADD CONSTRAINT schema_epoch_epoch_check CHECK (epoch = 42);
