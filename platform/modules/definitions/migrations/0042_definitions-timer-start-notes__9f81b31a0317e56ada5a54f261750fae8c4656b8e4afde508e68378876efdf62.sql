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

-- Who started an instance by hand of a version that a timer starts as well. It is written before the engine is asked, so an instance
-- that never began can have a row.
CREATE TABLE bpmn_platform.definition_starts_by_hand (
  process_instance_id bytea PRIMARY KEY,
  process_id bytea NOT NULL,
  version bigint NOT NULL,
  actor_id text NOT NULL CHECK (length(actor_id) > 0),
  at_epoch_ms bigint NOT NULL CHECK (at_epoch_ms BETWEEN 0 AND 9007199254740991),
  FOREIGN KEY (process_id, version)
    REFERENCES bpmn_platform.definition_timer_starts (process_id, version)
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
