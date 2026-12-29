/** The timer of a stored version (`StoredTimerStart`); a version without a Timer start has no row. */
export const definitionTimerStartsTableSql = `
    CREATE TABLE IF NOT EXISTS definition_timer_starts (
      process_id TEXT NOT NULL,
      version INTEGER NOT NULL CHECK (version > 0),
      start_event_id TEXT NOT NULL CHECK (length(start_event_id) > 0),
      schedule_json TEXT,
      wanted TEXT NOT NULL CHECK (wanted IN ('active', 'held')),
      revision INTEGER NOT NULL CHECK (revision > 0),
      set_by TEXT NOT NULL CHECK (set_by IN ('default', 'inherited', 'deployment', 'operator', 'engine', 'update', 'recovered')),
      set_by_actor TEXT CHECK ((set_by_actor IS NOT NULL) = (set_by = 'operator')),
      set_from_version INTEGER CHECK (set_by = 'engine' OR (set_from_version IS NOT NULL) = (set_by = 'inherited')),
      set_at_epoch_ms INTEGER NOT NULL CHECK (set_at_epoch_ms >= 0),
      confirmed INTEGER NOT NULL CHECK (confirmed IN (0, 1)),
      begins_held INTEGER NOT NULL CHECK (begins_held IN (0, 1)),
      engine_state TEXT CHECK (engine_state IN ('active', 'held', 'finished', 'replaced', 'stopped')),
      engine_timer_json TEXT CHECK ((engine_timer_json IS NULL) = (engine_state IS NULL)),
      next_due_epoch_ms INTEGER,
      read_at_epoch_ms INTEGER,
      engine_lacks TEXT CHECK (engine_lacks IN ('version', 'laterVersion')),
      needs_attention INTEGER NOT NULL CHECK (needs_attention IN (0, 1)),
      writes INTEGER NOT NULL CHECK (writes > 0),
      PRIMARY KEY (process_id, version),
      FOREIGN KEY (process_id, version) REFERENCES definition_versions (process_id, version)
    ) STRICT
  `;

/** Who is done with which dates of a timer, and who started an instance by hand of a version that a timer starts as well. */
export const definitionTimerStartNotesTablesSql = `
    CREATE TABLE IF NOT EXISTS definition_timer_start_marks (
      process_id TEXT NOT NULL,
      version INTEGER NOT NULL,
      reason TEXT NOT NULL CHECK (reason IN ('refused', 'skipped', 'answerLost')),
      refusal TEXT NOT NULL CHECK ((refusal = '') = (reason <> 'refused')),
      count INTEGER NOT NULL CHECK (count > 0),
      actor_id TEXT NOT NULL CHECK (length(actor_id) > 0),
      at_epoch_ms INTEGER NOT NULL CHECK (at_epoch_ms >= 0),
      PRIMARY KEY (process_id, version, reason, refusal),
      FOREIGN KEY (process_id, version) REFERENCES definition_timer_starts (process_id, version)
    ) STRICT;
    CREATE TABLE IF NOT EXISTS definition_starts_by_hand (
      process_instance_id TEXT PRIMARY KEY,
      process_id TEXT NOT NULL,
      version INTEGER NOT NULL,
      actor_id TEXT NOT NULL CHECK (length(actor_id) > 0),
      at_epoch_ms INTEGER NOT NULL CHECK (at_epoch_ms >= 0),
      FOREIGN KEY (process_id, version) REFERENCES definition_versions (process_id, version)
    ) STRICT;
    CREATE INDEX IF NOT EXISTS definition_starts_by_hand_latest_idx ON definition_starts_by_hand (process_id, version, at_epoch_ms)
  `;

/** Both notes of a selected row named timer. */
export const timerStartNotesSql = `
    (SELECT json_group_array(json_object('reason', reason, 'refusal', nullif(refusal, ''), 'count', count, 'actorId', actor_id, 'atEpochMs', at_epoch_ms))
      FROM definition_timer_start_marks AS mark WHERE mark.process_id = timer.process_id AND mark.version = timer.version) AS marks_json,
    (SELECT json_object('state', instance.state, 'processInstanceId', hand.process_instance_id, 'actorId', hand.actor_id, 'atEpochMs', hand.at_epoch_ms)
      FROM definition_starts_by_hand AS hand JOIN confirmed_process_instances AS instance ON instance.process_instance_id = hand.process_instance_id
      WHERE hand.process_id = timer.process_id AND hand.version = timer.version
        AND instance.state IN ('reserved', 'starting', 'indeterminate', 'confirmed')
      ORDER BY hand.at_epoch_ms DESC, hand.process_instance_id LIMIT 1) AS start_by_hand_json
  `;

/** The newest version of each process that the engine registered. */
export const runningVersionsSql =
  "SELECT process_id, MAX(version) AS version FROM definition_engine_registrations WHERE state = 'registered' GROUP BY process_id";

/** The newest registered version of each process that has a Timer start, which is the running one or was replaced by one without. */
export const latestTimersSql = `
    SELECT process_id, MAX(version) AS version FROM definition_timer_starts JOIN definition_engine_registrations USING (process_id, version)
    WHERE state = 'registered' GROUP BY process_id
  `;

/**
 * Gives every version stored before timers started instances by themselves a held timer, but those that a later registered one replaced:
 * no update may start work that never ran.
 */
export const holdStoredTimerStartsSql = `
    INSERT INTO definition_timer_starts (process_id, version, start_event_id, wanted, revision, set_by, set_at_epoch_ms, confirmed, begins_held, needs_attention, writes)
    SELECT definition.process_id, definition.version, json_extract(definition.start_capabilities_json, '$.timerStarts[0].startEventId'),
      'held', 1, 'update', CAST(unixepoch('subsec') * 1000 AS INTEGER), 0, 1, 0, 1
    FROM definition_versions AS definition LEFT JOIN (${runningVersionsSql}) AS running USING (process_id)
    WHERE definition.version >= COALESCE(running.version, 0)
      AND json_extract(definition.start_capabilities_json, '$.timerStarts[0].startEventId') IS NOT NULL
  `;
