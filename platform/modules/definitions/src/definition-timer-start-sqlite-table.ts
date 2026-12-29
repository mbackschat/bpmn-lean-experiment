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
      set_from_version INTEGER CHECK ((set_from_version IS NOT NULL) = (set_by = 'inherited')),
      set_at_epoch_ms INTEGER NOT NULL CHECK (set_at_epoch_ms >= 0),
      confirmed INTEGER NOT NULL CHECK (confirmed IN (0, 1)),
      begins_held INTEGER NOT NULL CHECK (begins_held IN (0, 1)),
      engine_state TEXT CHECK (engine_state IN ('active', 'held', 'finished', 'replaced', 'stopped')),
      engine_timer_json TEXT CHECK ((engine_timer_json IS NULL) = (engine_state IS NULL)),
      next_due_epoch_ms INTEGER,
      read_at_epoch_ms INTEGER,
      needs_attention INTEGER NOT NULL CHECK (needs_attention IN (0, 1)),
      writes INTEGER NOT NULL CHECK (writes > 0),
      PRIMARY KEY (process_id, version),
      FOREIGN KEY (process_id, version) REFERENCES definition_versions (process_id, version)
    ) STRICT
  `;

/** The newest version of each process that the engine registered. */
export const runningVersionsSql =
  "SELECT process_id, MAX(version) AS version FROM definition_engine_registrations WHERE state = 'registered' GROUP BY process_id";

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
