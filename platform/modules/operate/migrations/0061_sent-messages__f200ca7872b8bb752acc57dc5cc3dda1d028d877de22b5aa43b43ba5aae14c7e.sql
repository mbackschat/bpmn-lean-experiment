-- What was sent into the platform from outside by a name, each once under its identifier: a Message now, a Signal later. The row is
-- written before the sending and completed by the first answer. It keeps no value that was sent, only the names of the values, and two digests:
-- that of the request, by which a repeat is told from another Message, and that by which the engine tells its answer from another one's. The
-- longest texts are what a request can carry.
CREATE TABLE bpmn_platform.operate_sent_commands (
  kind text NOT NULL,
  command_id bytea NOT NULL,
  actor_id bytea NOT NULL,
  sent_at_epoch_ms bigint NOT NULL,
  asks_at_epoch_ms bigint NOT NULL,
  content_sha256 text NOT NULL,
  engine_sha256 text NOT NULL,
  name bytea NOT NULL,
  receivers text,
  business_key bytea,
  process_instance_id bytea,
  value_names_json text NOT NULL,
  result_json text,
  answered_at_epoch_ms bigint,
  PRIMARY KEY (kind, command_id),
  CONSTRAINT operate_sent_commands_kind CHECK (kind IN ('message', 'signal')),
  CONSTRAINT operate_sent_commands_texts CHECK (
    octet_length(command_id) BETWEEN 1 AND 1020 AND octet_length(actor_id) > 0 AND octet_length(name) BETWEEN 1 AND 65536
      AND (business_key IS NULL OR octet_length(business_key) <= 1020) AND (process_instance_id IS NULL OR octet_length(process_instance_id) <= 65536)
      AND octet_length(value_names_json) BETWEEN 1 AND 65536 AND (result_json IS NULL OR octet_length(result_json) > 0)
  ),
  CONSTRAINT operate_sent_commands_content CHECK (content_sha256 ~ '^[0-9a-f]{64}$' AND engine_sha256 ~ '^[0-9a-f]{64}$'),
  CONSTRAINT operate_sent_commands_receivers CHECK (
    (kind = 'message') = (receivers IS NOT NULL) AND (receivers IS NULL OR receivers IN ('waitingOrStart', 'waiting', 'start'))
  ),
  CONSTRAINT operate_sent_commands_times CHECK (
    sent_at_epoch_ms BETWEEN 0 AND 9007199254740991 AND asks_at_epoch_ms BETWEEN 0 AND 9007199254740991
      AND (answered_at_epoch_ms IS NULL OR answered_at_epoch_ms BETWEEN 0 AND 9007199254740991)
  ),
  CONSTRAINT operate_sent_commands_answer CHECK ((result_json IS NULL) = (answered_at_epoch_ms IS NULL))
);

-- The few without an answer, by the time at which the recovery asks for them, so that it never goes through the others.
CREATE INDEX operate_sent_commands_open_idx
  ON bpmn_platform.operate_sent_commands (kind, asks_at_epoch_ms)
  WHERE answered_at_epoch_ms IS NULL;

-- The newest of one kind first, for a list that is read in pages and never goes through those of the other kind.
CREATE INDEX operate_sent_commands_newest_idx
  ON bpmn_platform.operate_sent_commands (kind, sent_at_epoch_ms DESC, command_id);

-- Every row is written twice. The ordinary shares of a table of some millions would leave its old rows and its statistics for days.
ALTER TABLE bpmn_platform.operate_sent_commands
  SET (autovacuum_vacuum_scale_factor = 0.01, autovacuum_analyze_scale_factor = 0.01);

ALTER TABLE bpmn_platform_meta.schema_epoch
  DROP CONSTRAINT schema_epoch_epoch_check;

DO $migration$
DECLARE
  updated_rows integer;
  retained_rows integer;
BEGIN
  UPDATE bpmn_platform_meta.schema_epoch
  SET epoch = 61
  WHERE singleton = true AND epoch = 60;
  GET DIAGNOSTICS updated_rows = ROW_COUNT;
  SELECT count(*) INTO retained_rows
  FROM bpmn_platform_meta.schema_epoch;
  IF updated_rows <> 1 OR retained_rows <> 1 THEN
    RAISE EXCEPTION 'unexpected schema epoch before migration 0061';
  END IF;
END
$migration$;

ALTER TABLE bpmn_platform_meta.schema_epoch
  ADD CONSTRAINT schema_epoch_epoch_check CHECK (epoch = 61);
