-- What a stored version declares and calls, why the engine last refused it for its calls, and once it is registered the engine's own
-- numbers of its processes and the versions its calls reach. A version stored before this migration has no row: it calls no process of
-- another file, since its deployment would have been refused. It gets one with the first later version that calls it, from what the engine
-- tells of that call: its number and those of the called processes, but no declared_json, which stays empty then. saved_order tells across
-- all processes which version was stored after which; a version from before this migration has none and counts as stored before the others.
CREATE SEQUENCE bpmn_platform.definition_saved_order;
CREATE TABLE bpmn_platform.definition_processes (
  process_id bytea NOT NULL,
  version bigint NOT NULL,
  saved_order bigint CHECK (saved_order > 0),
  declared_json text CHECK (jsonb_typeof(declared_json::jsonb) = 'array'),
  called_json text NOT NULL CHECK (jsonb_typeof(called_json::jsonb) = 'array'),
  engine_versions_json text CHECK (jsonb_typeof(engine_versions_json::jsonb) = 'array'),
  calls_json text CHECK (jsonb_typeof(calls_json::jsonb) = 'object'),
  direct_json text CHECK (jsonb_typeof(direct_json::jsonb) = 'array'),
  refusal_json text,
  PRIMARY KEY (process_id, version),
  FOREIGN KEY (process_id, version)
    REFERENCES bpmn_platform.definition_versions (process_id, version)
);

-- Which version of each process the engine numbered highest. The names here are percent-encoded, so they are plain ASCII.
CREATE TABLE bpmn_platform.definition_newest_processes (
  name text COLLATE "C" PRIMARY KEY,
  number bigint NOT NULL CHECK (number > 0),
  process_id bytea NOT NULL,
  version bigint NOT NULL,
  FOREIGN KEY (process_id, version)
    REFERENCES bpmn_platform.definition_processes (process_id, version)
);

-- Which versions in other files each process of a registered version reaches, itself or through others.
CREATE TABLE bpmn_platform.definition_reached_processes (
  process_id bytea NOT NULL,
  version bigint NOT NULL,
  caller text COLLATE "C" NOT NULL,
  caller_number bigint NOT NULL CHECK (caller_number > 0),
  called text COLLATE "C" NOT NULL,
  called_number bigint NOT NULL CHECK (called_number > 0),
  PRIMARY KEY (process_id, version, caller, called, called_number),
  FOREIGN KEY (process_id, version)
    REFERENCES bpmn_platform.definition_processes (process_id, version)
);
CREATE INDEX definition_reached_by_called
  ON bpmn_platform.definition_reached_processes (called, caller, caller_number, called_number);

ALTER TABLE bpmn_platform_meta.schema_epoch
  DROP CONSTRAINT schema_epoch_epoch_check;

DO $migration$
DECLARE
  updated_rows integer;
  retained_rows integer;
BEGIN
  UPDATE bpmn_platform_meta.schema_epoch
  SET epoch = 51
  WHERE singleton = true AND epoch = 50;
  GET DIAGNOSTICS updated_rows = ROW_COUNT;
  SELECT count(*) INTO retained_rows
  FROM bpmn_platform_meta.schema_epoch;
  IF updated_rows <> 1 OR retained_rows <> 1 THEN
    RAISE EXCEPTION 'unexpected schema epoch before migration 0051';
  END IF;
END
$migration$;

ALTER TABLE bpmn_platform_meta.schema_epoch
  ADD CONSTRAINT schema_epoch_epoch_check CHECK (epoch = 51);
