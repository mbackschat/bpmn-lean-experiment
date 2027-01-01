-- What has to be read is found by indexes from here on, so that an instance at rest costs nothing, however many there are. Each reason is
-- kept where whoever learns of it writes anyway, in the same row, so no start and no action has anything more to write.

-- Since when the list lacks a step by the pages that were stored while a whole look is asked the same of all instances, which may take seconds and holds
-- up no page. The latest time there is while they told of none, and NULL while no look asks.
ALTER TABLE bpmn_platform.instance_look
  ADD COLUMN noted_since_epoch_ms bigint CHECK (noted_since_epoch_ms BETWEEN 0 AND 9007199254740991);

-- From when on the row by itself says that the instance has to be read, NULL while it does not: never answered, a part that could not be
-- used, another mark in the list than was read and answered, or a time to look again. PostgreSQL calculates it at each write, so
-- nobody can forget it. Nothing is due of an instance whose end was read as a whole: its registrations are closed with that reading.
ALTER TABLE bpmn_platform.instance_readings
  ADD COLUMN due_at_epoch_ms bigint GENERATED ALWAYS AS (LEAST(
    CASE WHEN read_at_epoch_ms IS NULL THEN 0 END,
    CASE WHEN incomplete_readings > 0 THEN COALESCE(complete_again_at_epoch_ms, 0) END,
    CASE WHEN (listed_mark = read_mark) IS NOT TRUE AND (read_mark = 'missing' AND incomplete_readings = 0) IS NOT TRUE
      THEN CASE WHEN listed_mark IS DISTINCT FROM answered_mark THEN 0 ELSE read_again_at_epoch_ms END END,
    look_again_at_epoch_ms
  )) STORED;

CREATE INDEX instance_readings_due_idx ON bpmn_platform.instance_readings (due_at_epoch_ms) WHERE due_at_epoch_ms IS NOT NULL;
CREATE INDEX instance_readings_history_idx ON bpmn_platform.instance_readings (history_again_at_epoch_ms) WHERE history_again_at_epoch_ms IS NOT NULL;
-- Those of which the list shows another step than was read: a whole look asks whether it lacks one, and that of these alone.
CREATE INDEX instance_readings_behind_idx ON bpmn_platform.instance_readings (process_instance_id) WHERE behind_since_epoch_ms IS NOT NULL;
CREATE INDEX instance_readings_schema_epoch_idx ON bpmn_platform.instance_readings (schema_epoch);

-- The ended instances whose histories are still to be read or counted. The index over all that are not counted holds every open one, too.
CREATE INDEX operate_process_instances_closed_not_counted_idx ON bpmn_platform.operate_process_instances (process_instance_id)
  WHERE NOT counted AND observation = 'closed';

-- Whether a reading stored what the list of the module shows of the instance. A start writes the two registrations one after the
-- other, so a reading may begin before the second one and end after it. It locks the registrations it found and marks those alone, and
-- the other one stays due, whoever wrote last. No row of before is marked: every instance is read anew under another schema.
ALTER TABLE bpmn_platform.operate_process_instances ADD COLUMN has_part boolean NOT NULL DEFAULT false;
ALTER TABLE bpmn_platform.work_processes ADD COLUMN has_part boolean NOT NULL DEFAULT false;

CREATE INDEX operate_process_instances_without_part_idx ON bpmn_platform.operate_process_instances (process_instance_id)
  WHERE NOT has_part AND observation IN ('active', 'indeterminate');
CREATE INDEX work_processes_without_part_idx ON bpmn_platform.work_processes (process_instance_id)
  WHERE NOT has_part AND observation IN ('active', 'indeterminate');

DROP VIEW bpmn_platform.open_instances_without_part;

-- Whether the instance has still to be read after this event. The first reading that knew the event clears it, and a whole look clears those of
-- instances that are open no more. It says nothing of an event after which nothing is read, as a claim. The events of before owe nothing, as
-- every instance is read anew; the default comes second, so that they are not written.
ALTER TABLE bpmn_platform.work_audit_outbox ADD COLUMN reading_owed boolean NOT NULL DEFAULT false;
ALTER TABLE bpmn_platform.work_audit_outbox ALTER COLUMN reading_owed SET DEFAULT true;
ALTER TABLE bpmn_platform.operate_incident_action_audit_outbox ADD COLUMN reading_owed boolean NOT NULL DEFAULT false;
ALTER TABLE bpmn_platform.operate_incident_action_audit_outbox ALTER COLUMN reading_owed SET DEFAULT true;

CREATE INDEX work_audit_outbox_owed_idx ON bpmn_platform.work_audit_outbox (hosting_process_instance_id)
  WHERE reading_owed AND action_outcome IN ('committed', 'indeterminate');
CREATE INDEX operate_incident_action_audit_outbox_owed_idx ON bpmn_platform.operate_incident_action_audit_outbox (hosting_process_instance_id)
  WHERE reading_owed AND action_outcome IN ('committed', 'indeterminate', 'outcomeUnknown');

-- Every step of an instance rewrites its row, and ended instances stay in the registrations for good. PostgreSQL clears up and analyzes a table
-- by itself only after a part of ALL its rows changed, 20 % and 10 % of them, which those in use would reach ever more seldom.
ALTER TABLE bpmn_platform.instance_readings SET (autovacuum_vacuum_scale_factor = 0.01, autovacuum_analyze_scale_factor = 0.01);
ALTER TABLE bpmn_platform.operate_process_instances SET (autovacuum_vacuum_scale_factor = 0.01, autovacuum_analyze_scale_factor = 0.01);
ALTER TABLE bpmn_platform.work_processes SET (autovacuum_vacuum_scale_factor = 0.01, autovacuum_analyze_scale_factor = 0.01);

-- PostgreSQL knows nothing of a new column until its table is analyzed, which it does by itself only after some of the rows have changed.
ANALYZE bpmn_platform.instance_readings, bpmn_platform.operate_process_instances, bpmn_platform.work_processes,
  bpmn_platform.work_audit_outbox, bpmn_platform.operate_incident_action_audit_outbox;

ALTER TABLE bpmn_platform_meta.schema_epoch
  DROP CONSTRAINT schema_epoch_epoch_check;

DO $migration$
DECLARE
  updated_rows integer;
  retained_rows integer;
BEGIN
  UPDATE bpmn_platform_meta.schema_epoch
  SET epoch = 56
  WHERE singleton = true AND epoch = 55;
  GET DIAGNOSTICS updated_rows = ROW_COUNT;
  SELECT count(*) INTO retained_rows
  FROM bpmn_platform_meta.schema_epoch;
  IF updated_rows <> 1 OR retained_rows <> 1 THEN
    RAISE EXCEPTION 'unexpected schema epoch before migration 0056';
  END IF;
END
$migration$;

ALTER TABLE bpmn_platform_meta.schema_epoch
  ADD CONSTRAINT schema_epoch_epoch_check CHECK (epoch = 56);
