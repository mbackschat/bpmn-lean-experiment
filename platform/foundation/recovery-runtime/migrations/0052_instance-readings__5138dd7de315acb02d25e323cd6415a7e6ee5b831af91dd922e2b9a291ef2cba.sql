-- When the last whole look at the engine's list of running instances began, and until when no other is due. One row at most. An
-- instance that is not behind is as fresh as this look, so a look writes this one row and those of the instances it tells something new of.
CREATE TABLE bpmn_platform.instance_look (
  singleton boolean PRIMARY KEY DEFAULT true CHECK (singleton),
  -- When the last whole look began and how long the list is left alone after it, NULL while Temporal has never given its list.
  began_at_epoch_ms bigint CHECK (began_at_epoch_ms BETWEEN 0 AND 9007199254740991),
  rests_until_epoch_ms bigint CHECK (rests_until_epoch_ms BETWEEN began_at_epoch_ms AND 9007199254740991),
  -- Since when the list lacks a step that the engine told of, NULL while nothing shows that it does. No instance counts as unchanged since.
  -- Only the same instance can show that the list has caught up: Temporal writes the list in no order, not even within one of its shards.
  unshown_since_epoch_ms bigint CHECK (unshown_since_epoch_ms BETWEEN 0 AND 9007199254740991),
  -- When Temporal was last found put back to an older state. What was read before may be of steps that are gone.
  put_back_at_epoch_ms bigint CHECK (put_back_at_epoch_ms BETWEEN 0 AND 9007199254740991),
  -- Until when the turn through all instances has gone, which all recovery Workers share. NULL before the first.
  turn_at_epoch_ms bigint CHECK (turn_at_epoch_ms BETWEEN 0 AND 9007199254740991),
  -- How many readings of ended instances the looks have deleted. Whoever holds a copy of the readings sees by it that some are gone.
  deleted_readings bigint NOT NULL DEFAULT 0 CHECK (deleted_readings BETWEEN 0 AND 9007199254740991),
  CHECK ((began_at_epoch_ms IS NULL) = (rests_until_epoch_ms IS NULL))
);

-- Since when the engine has answered no question that takes one of its Workers. No row while it answers. The list of running instances
-- comes from Temporal alone, so without this nothing would show that no Worker of the engine runs.
CREATE TABLE bpmn_platform.engine_silence (
  singleton boolean PRIMARY KEY DEFAULT true CHECK (singleton),
  since_epoch_ms bigint NOT NULL CHECK (since_epoch_ms BETWEEN 0 AND 9007199254740991)
);

-- The last whole reading of each open instance, and what the engine's list showed of it since. Another mark than the one
-- that was read has the instance read again, never a later one: of two marks nothing tells which is the newer once Temporal was put back.
CREATE TABLE bpmn_platform.instance_readings (
  process_instance_id bytea PRIMARY KEY CHECK (octet_length(process_instance_id) > 0),
  -- When the reading began, in the time of this database. NULL while no question about the instance was ever answered.
  read_at_epoch_ms bigint CHECK (read_at_epoch_ms BETWEEN 0 AND 9007199254740991),
  -- Since when its questions stay without an answer, NULL once one had one.
  unanswered_since_epoch_ms bigint CHECK (unanswered_since_epoch_ms BETWEEN 0 AND 9007199254740991),
  -- How many answers in a row had a part that could not be used, and when the instance is asked again although nothing in it changes.
  incomplete_readings integer NOT NULL DEFAULT 0 CHECK (incomplete_readings >= 0),
  complete_again_at_epoch_ms bigint CHECK (complete_again_at_epoch_ms BETWEEN 0 AND 9007199254740991),
  -- How many attempts in a row settled nothing, as their Worker ended in them or the database refused what they wrote.
  unsettled_attempts integer NOT NULL DEFAULT 0 CHECK (unsettled_attempts >= 0),
  -- The mark the engine told with the reading, NULL where it told none, and 'missing' of an instance that runs no more.
  read_mark text CHECK (length(read_mark) > 0),
  -- When a reading first told read_mark, NULL where it told none.
  told_since_epoch_ms bigint CHECK (told_since_epoch_ms BETWEEN 0 AND 9007199254740991),
  -- When a reading first told a mark that the list lacks, NULL while it lacks none.
  unshown_since_epoch_ms bigint CHECK (unshown_since_epoch_ms BETWEEN 0 AND 9007199254740991),
  -- What the last look or page that told something new found: the mark in the list, 'none' where the list showed the instance without one,
  -- 'several' where it showed two at once, 'missing' where a whole look did not find it; NULL before the first.
  listed_mark text CHECK (length(listed_mark) > 0),
  -- When the page of the list was asked for that last wrote listed_mark. A page asked for before it changes nothing here. A page writes it for
  -- an instance at rest only where it would else count as old.
  listed_at_epoch_ms bigint CHECK (listed_at_epoch_ms BETWEEN 0 AND 9007199254740991),
  -- The listed_mark that the reading found: the list told nothing new for as long as both are the same.
  answered_mark text CHECK (length(answered_mark) > 0),
  -- Since when the stored reading may no longer be what the engine has, NULL while the list shows the mark that was read.
  behind_since_epoch_ms bigint CHECK (behind_since_epoch_ms BETWEEN 0 AND 9007199254740991),
  -- How many readings in a row the list did not catch up with, and when the instance is read again although it told nothing new.
  readings_in_vain integer NOT NULL DEFAULT 0 CHECK (readings_in_vain >= 0),
  read_again_at_epoch_ms bigint CHECK (read_again_at_epoch_ms BETWEEN 0 AND 9007199254740991),
  -- When something changes in the instance without a step of it, as a step that nobody takes becomes one that waits for too long.
  look_again_at_epoch_ms bigint CHECK (look_again_at_epoch_ms BETWEEN 0 AND 9007199254740991),
  -- While the engine told of more than is stored of the instance's history: up to when the stored one is known to have been all of it, 0 where
  -- it never was. NULL while it is all that this reading told. And when the instance is read again for the rest, NULL where that was given up.
  history_whole_until_epoch_ms bigint CHECK (history_whole_until_epoch_ms BETWEEN 0 AND 9007199254740991),
  history_again_at_epoch_ms bigint CHECK (history_again_at_epoch_ms BETWEEN 0 AND 9007199254740991),
  -- The numbers of the newest audit events from before the engine was asked (migration 0047).
  work_action_head bigint NOT NULL CHECK (work_action_head BETWEEN 0 AND 9007199254740991),
  operate_action_head bigint NOT NULL CHECK (operate_action_head BETWEEN 0 AND 9007199254740991),
  -- The schema of the release that stored the reading. Another one may read more or store it in another form, so it reads the instance anew.
  schema_epoch integer NOT NULL CHECK (schema_epoch > 0),
  CHECK ((readings_in_vain = 0) = (read_again_at_epoch_ms IS NULL)),
  CHECK (incomplete_readings > 0 OR complete_again_at_epoch_ms IS NULL),
  CHECK (history_whole_until_epoch_ms IS NOT NULL OR history_again_at_epoch_ms IS NULL),
  CHECK (read_at_epoch_ms IS NOT NULL OR unanswered_since_epoch_ms IS NOT NULL OR unsettled_attempts > 0)
);

CREATE INDEX instance_readings_read_at_idx ON bpmn_platform.instance_readings (read_at_epoch_ms);

-- The instances that one of the two modules knows as open.
CREATE VIEW bpmn_platform.open_instances (process_instance_id) AS
  SELECT process_instance_id FROM bpmn_platform.operate_process_instances WHERE observation IN ('active', 'indeterminate')
  UNION
  SELECT process_instance_id FROM bpmn_platform.work_processes WHERE observation IN ('active', 'indeterminate');

-- Up to when each stored reading is known to be what the engine had. One that the list shows as unchanged was so at the last look or at the
-- page that confirmed it since, or until the first step that the list is known to lack. While the engine answers nobody, nothing is known of later than the silence.
-- A reading of a time to come is from before the clock was put back, so there is no telling its age: it counts as none.
CREATE VIEW bpmn_platform.fresh_readings (process_instance_id, fresh_at_epoch_ms) AS
  SELECT reading.process_instance_id,
    CASE WHEN silence.since_epoch_ms < reading.fresh_at_epoch_ms THEN silence.since_epoch_ms ELSE reading.fresh_at_epoch_ms END
  FROM (
    SELECT stored.process_instance_id,
      CASE
        WHEN stored.behind_since_epoch_ms IS NOT NULL THEN stored.behind_since_epoch_ms
        WHEN stored.shown_at_epoch_ms <= stored.read_at_epoch_ms OR look.unshown_since_epoch_ms <= stored.read_at_epoch_ms THEN stored.read_at_epoch_ms
        WHEN look.unshown_since_epoch_ms < stored.shown_at_epoch_ms THEN look.unshown_since_epoch_ms
        ELSE COALESCE(stored.shown_at_epoch_ms, stored.read_at_epoch_ms)
      END AS fresh_at_epoch_ms
    FROM (
      SELECT reading.process_instance_id, reading.read_at_epoch_ms, reading.behind_since_epoch_ms,
        CASE WHEN reading.listed_at_epoch_ms <= clock.now_epoch_ms AND COALESCE(whole.began_at_epoch_ms < reading.listed_at_epoch_ms, true)
          THEN reading.listed_at_epoch_ms ELSE whole.began_at_epoch_ms END AS shown_at_epoch_ms
      FROM bpmn_platform.instance_readings AS reading
      CROSS JOIN (SELECT floor(extract(epoch FROM statement_timestamp()) * 1000)::bigint AS now_epoch_ms) AS clock
      LEFT JOIN bpmn_platform.instance_look AS whole ON whole.began_at_epoch_ms <= clock.now_epoch_ms
      WHERE reading.read_at_epoch_ms <= clock.now_epoch_ms + 1000
    ) AS stored
    LEFT JOIN bpmn_platform.instance_look AS look ON look.singleton
  ) AS reading
  LEFT JOIN bpmn_platform.engine_silence AS silence ON silence.singleton;

-- What the last reading of an instance told of its open tasks. A cause stands for a part that could not be used, which then has nothing else.
CREATE TABLE bpmn_platform.work_instance_readings (
  process_instance_id bytea PRIMARY KEY REFERENCES bpmn_platform.instance_readings (process_instance_id) ON DELETE CASCADE,
  unsupported_tasks_json text NOT NULL CHECK (length(unsupported_tasks_json) > 0),
  unread_cause text CHECK (unread_cause IN ('unknown', 'unreadable')),
  unread_since_epoch_ms bigint CHECK (unread_since_epoch_ms BETWEEN 0 AND 9007199254740991),
  CHECK ((unread_cause IS NULL) = (unread_since_epoch_ms IS NULL)),
  CHECK (unread_cause IS NULL OR unsupported_tasks_json = '[]')
);

CREATE TABLE bpmn_platform.work_open_tasks (
  process_instance_id bytea NOT NULL REFERENCES bpmn_platform.work_instance_readings (process_instance_id) ON DELETE CASCADE,
  task_process_instance_id bytea NOT NULL CHECK (octet_length(task_process_instance_id) > 0),
  element_id bytea NOT NULL CHECK (octet_length(element_id) > 0),
  activation bigint NOT NULL CHECK (activation BETWEEN 1 AND 9007199254740991),
  task_json text NOT NULL CHECK (length(task_json) > 0),
  structured_task_json text,
  worklist_priority integer CHECK (worklist_priority BETWEEN 0 AND 100),
  PRIMARY KEY (process_instance_id, task_process_instance_id, element_id, activation),
  CHECK ((structured_task_json IS NULL) = (worklist_priority IS NULL))
);

-- What the last reading of an instance told of its incidents and of the steps that wait for somebody, likewise.
CREATE TABLE bpmn_platform.operate_instance_readings (
  process_instance_id bytea PRIMARY KEY REFERENCES bpmn_platform.instance_readings (process_instance_id) ON DELETE CASCADE,
  unsupported_incidents_json text NOT NULL CHECK (length(unsupported_incidents_json) > 0),
  held_steps_json text NOT NULL CHECK (length(held_steps_json) > 0),
  untaken_steps_json text CHECK (length(untaken_steps_json) > 0),
  unread_cause text CHECK (unread_cause IN ('unknown', 'unreadable')),
  unread_since_epoch_ms bigint CHECK (unread_since_epoch_ms BETWEEN 0 AND 9007199254740991),
  CHECK ((unread_cause IS NULL) = (unread_since_epoch_ms IS NULL)),
  CHECK ((unread_cause IS NULL) = (untaken_steps_json IS NOT NULL)),
  CHECK (unread_cause IS NULL OR (unsupported_incidents_json = '[]' AND held_steps_json = '[]'))
);

CREATE TABLE bpmn_platform.operate_open_incidents (
  process_instance_id bytea NOT NULL REFERENCES bpmn_platform.operate_instance_readings (process_instance_id) ON DELETE CASCADE,
  incident_process_instance_id bytea NOT NULL CHECK (octet_length(incident_process_instance_id) > 0),
  incident_element_id bytea NOT NULL CHECK (octet_length(incident_element_id) > 0),
  incident_activation bigint NOT NULL CHECK (incident_activation BETWEEN 1 AND 9007199254740991),
  incident_generation bigint NOT NULL CHECK (incident_generation BETWEEN 1 AND 9007199254740991),
  incident_json text NOT NULL CHECK (length(incident_json) > 0),
  PRIMARY KEY (process_instance_id, incident_process_instance_id, incident_element_id, incident_activation, incident_generation)
);

-- The open instances of which a module has a registration and the last reading nothing for its list. A start writes the two registrations
-- one after the other, and a lost one may come back later, so a reading can have come between them.
CREATE VIEW bpmn_platform.open_instances_without_part (process_instance_id) AS
  SELECT process.process_instance_id FROM bpmn_platform.operate_process_instances AS process
  LEFT JOIN bpmn_platform.operate_instance_readings AS part ON part.process_instance_id = process.process_instance_id
  WHERE process.observation IN ('active', 'indeterminate') AND part.process_instance_id IS NULL
  UNION ALL
  SELECT process.process_instance_id FROM bpmn_platform.work_processes AS process
  LEFT JOIN bpmn_platform.work_instance_readings AS part ON part.process_instance_id = process.process_instance_id
  WHERE process.observation IN ('active', 'indeterminate') AND part.process_instance_id IS NULL;

-- The histories that recovery gave up, the execution of an instance or its steps, and why. Nobody reads such a one on, and its instance stays
-- in the lists all the same. noticed_at_epoch_ms is NULL for those from before this table. It refers to no registration, as the leases did not.
CREATE TABLE bpmn_platform.operate_history_faults (
  process_instance_id bytea NOT NULL CHECK (octet_length(process_instance_id) > 0),
  part text NOT NULL CHECK (part IN ('execution', 'steps')),
  code text NOT NULL CHECK (octet_length(code) BETWEEN 1 AND 128),
  evidence bytea NOT NULL CHECK (octet_length(evidence) BETWEEN 1 AND 4096),
  noticed_at_epoch_ms bigint CHECK (noticed_at_epoch_ms BETWEEN 0 AND 9007199254740991),
  PRIMARY KEY (process_instance_id, part)
);

INSERT INTO bpmn_platform.operate_history_faults (process_instance_id, part, code, evidence)
SELECT item_key, CASE family WHEN 'operate.committed-execution' THEN 'execution' ELSE 'steps' END, failure_code, failure_evidence
FROM bpmn_platform.recovery_leases
WHERE family IN ('operate.committed-execution', 'operate.flow-node-occurrence') AND state = 'failed';

-- How old a stored history is, the reading of its instance tells (instance_readings), and no longer a time of its own.
ALTER TABLE bpmn_platform.operate_execution_publications
  DROP COLUMN last_complete_observed_at_epoch_ms;
ALTER TABLE bpmn_platform.operate_flow_node_occurrence_publications
  DROP COLUMN last_complete_observed_at_epoch_ms;

-- Whose action an audit event tells of. Every open instance is asked for the actions committed since it was read, and one that was not read
-- for long must not have all the later actions of all instances read for it. An index finds those of one instance behind one number. One that may have
-- changed its instance and does not name it would never be found, so none can be stored; NOT VALID, since an event without its action was never found before either.
ALTER TABLE bpmn_platform.work_audit_outbox
  ADD COLUMN hosting_process_instance_id bytea CHECK (octet_length(hosting_process_instance_id) > 0),
  ADD CONSTRAINT work_audit_outbox_hosting_check CHECK (action_outcome NOT IN ('committed', 'indeterminate') OR hosting_process_instance_id IS NOT NULL) NOT VALID;

UPDATE bpmn_platform.work_audit_outbox AS event
SET hosting_process_instance_id = completion.hosting_process_instance_id
FROM bpmn_platform.work_completions AS completion
WHERE completion.action_id = event.action_id AND event.action_outcome IN ('committed', 'indeterminate');

CREATE INDEX work_audit_outbox_instance_idx
  ON bpmn_platform.work_audit_outbox (hosting_process_instance_id, ordinal)
  WHERE action_outcome IN ('committed', 'indeterminate');

ALTER TABLE bpmn_platform.operate_incident_action_audit_outbox
  ADD COLUMN hosting_process_instance_id bytea CHECK (octet_length(hosting_process_instance_id) > 0),
  ADD CONSTRAINT operate_incident_action_audit_outbox_hosting_check CHECK (action_outcome NOT IN ('committed', 'indeterminate', 'outcomeUnknown') OR hosting_process_instance_id IS NOT NULL) NOT VALID;

UPDATE bpmn_platform.operate_incident_action_audit_outbox AS event
SET hosting_process_instance_id = action.hosting_process_instance_id
FROM bpmn_platform.operate_incident_actions AS action
WHERE action.action_id = event.action_id AND event.action_outcome IN ('committed', 'indeterminate', 'outcomeUnknown');

CREATE INDEX operate_incident_action_audit_outbox_instance_idx
  ON bpmn_platform.operate_incident_action_audit_outbox (hosting_process_instance_id, ordinal)
  WHERE action_outcome IN ('committed', 'indeterminate', 'outcomeUnknown');

-- The actions after which an instance has to be read again: those that the engine committed, and those of which nobody knows whether it did.
CREATE VIEW bpmn_platform.possible_instance_changes (source, ordinal, hosting_process_instance_id) AS
  SELECT 'work', ordinal, hosting_process_instance_id FROM bpmn_platform.work_audit_outbox
  WHERE action_outcome IN ('committed', 'indeterminate')
  UNION ALL
  SELECT 'operate', ordinal, hosting_process_instance_id FROM bpmn_platform.operate_incident_action_audit_outbox
  WHERE action_outcome IN ('committed', 'indeterminate', 'outcomeUnknown');

CREATE OR REPLACE VIEW bpmn_platform.committed_instance_actions (source, ordinal, hosting_process_instance_id, action_kind, event_json) AS
  SELECT 'work'::text, event.ordinal, event.hosting_process_instance_id, 'completeTask'::text, event.event_json
  FROM bpmn_platform.work_audit_outbox AS event
  WHERE event.action_outcome = 'committed'
  UNION ALL
  SELECT 'operate'::text, event.ordinal, event.hosting_process_instance_id, action.action_kind, event.event_json
  FROM bpmn_platform.operate_incident_action_audit_outbox AS event
  JOIN bpmn_platform.operate_incident_actions AS action ON action.action_id = event.action_id
  WHERE event.action_outcome = 'committed';

-- The rounds that asked the engine about every open instance again and again, and what they stored. Nothing of it is taken over: every
-- instance is read anew, and the lists say of each that was not read yet that it was not.
ALTER TABLE bpmn_platform.work_snapshot_control
  DROP COLUMN building_generation, DROP COLUMN completed_generation, DROP COLUMN next_generation;

ALTER TABLE bpmn_platform.operate_incident_snapshot_control
  DROP COLUMN building_generation, DROP COLUMN completed_generation, DROP COLUMN next_generation;

DROP TABLE bpmn_platform.work_snapshot_tasks;
DROP TABLE bpmn_platform.work_snapshot_generation_items;
DROP TABLE bpmn_platform.work_snapshot_generations;
DROP TABLE bpmn_platform.operate_incident_snapshot_incidents;
DROP TABLE bpmn_platform.operate_incident_snapshot_generation_items;
DROP TABLE bpmn_platform.operate_incident_snapshot_generations;

DELETE FROM bpmn_platform.recovery_leases
WHERE family IN (
  'work.snapshot', 'work.replaced-snapshots', 'operate.incident-snapshot', 'operate.replaced-snapshots', 'operate.committed-execution', 'operate.flow-node-occurrence'
);

ALTER TABLE bpmn_platform_meta.schema_epoch
  DROP CONSTRAINT schema_epoch_epoch_check;

DO $migration$
DECLARE
  updated_rows integer;
  retained_rows integer;
BEGIN
  UPDATE bpmn_platform_meta.schema_epoch
  SET epoch = 52
  WHERE singleton = true AND epoch = 51;
  GET DIAGNOSTICS updated_rows = ROW_COUNT;
  SELECT count(*) INTO retained_rows
  FROM bpmn_platform_meta.schema_epoch;
  IF updated_rows <> 1 OR retained_rows <> 1 THEN
    RAISE EXCEPTION 'unexpected schema epoch before migration 0052';
  END IF;
END
$migration$;

ALTER TABLE bpmn_platform_meta.schema_epoch
  ADD CONSTRAINT schema_epoch_epoch_check CHECK (epoch = 52);
