-- Names the records of the definitions that a damaged disk took their process or their version from, and what belongs there.
-- It only reads. How to run it and what to do with what it shows: docs/BACKUP-AND-RESTORE-GUIDE.md, "Before every repair".
WITH versions AS (
  SELECT own.process_id, own.version, lower(hex(own.process_id)) AS stored, own.process_id AS process, own.start_capabilities_json AS starts, own.source_sha256 AS file,
    EXISTS (SELECT 1 FROM definition_versions AS one WHERE one.process_id = own.process_id AND one.version = own.version - 1) AS follows,
    EXISTS (SELECT 1 FROM definition_processes AS one WHERE one.process_id = own.process_id AND one.version = own.version) AS declared,
    EXISTS (SELECT 1 FROM definition_engine_registrations AS one WHERE one.process_id = own.process_id AND one.version = own.version) AS answered
  FROM definition_versions AS own
), named AS (
  SELECT process_id, version, lower(hex(process_id)) AS stored, process_id AS process, declared_json AS names
  FROM definition_processes
), processes AS (
  SELECT own.*, replace(own.names, '"' || own.process || '"', '') <> own.names AS fits,
    EXISTS (SELECT 1 FROM definition_versions AS one WHERE one.process_id = own.process_id AND one.version = own.version - 1) AS follows,
    EXISTS (SELECT 1 FROM definition_versions AS one WHERE one.process_id = own.process_id AND one.version = own.version) AS stands
  FROM named AS own
), used AS (
  SELECT process_id, version FROM versions UNION SELECT process_id, version FROM named UNION SELECT process_id, version FROM definition_engine_registrations
), found AS (
  SELECT 'definition_versions' AS record, damaged.stored, damaged.version, kept.process, kept.version AS number
  FROM versions AS damaged LEFT JOIN processes AS kept ON kept.fits AND NOT kept.stands
    AND ((kept.version = damaged.version AND NOT damaged.follows)
      OR (kept.process = damaged.process AND (kept.version = 1 OR kept.follows) AND damaged.version <> 1 AND NOT damaged.follows))
  WHERE NOT damaged.declared AND NOT damaged.answered
  UNION
  SELECT 'definition_processes', damaged.stored, damaged.version, kept.process, kept.version
  FROM processes AS damaged JOIN versions AS kept ON NOT kept.declared
    AND ((kept.version = damaged.version AND NOT damaged.fits AND replace(damaged.names, '"' || kept.process || '"', '') <> damaged.names)
      OR (kept.process = damaged.process AND damaged.fits AND (kept.version = 1 OR kept.follows) AND damaged.version <> 1 AND NOT damaged.follows))
  WHERE NOT damaged.stands
  UNION
  SELECT 'definition_timer_starts', lower(hex(damaged.process_id)), damaged.version, CASE WHEN kept.declared OR kept.answered THEN kept.process END, kept.version
  FROM definition_timer_starts AS damaged LEFT JOIN versions AS kept ON (kept.version = damaged.version OR kept.process_id = damaged.process_id)
    AND kept.starts LIKE '%"timerStarts":[{%"' || damaged.start_event_id || '"%'
    AND NOT EXISTS (SELECT 1 FROM definition_timer_starts AS one WHERE one.process_id = kept.process_id AND one.version = kept.version)
  WHERE NOT EXISTS (SELECT 1 FROM used WHERE used.process_id = damaged.process_id AND used.version = damaged.version)
  UNION
  SELECT 'definition_schedules', lower(hex(damaged.process_id)), damaged.version, CASE WHEN kept.declared OR kept.answered THEN kept.process END, kept.version
  FROM definition_schedules AS damaged LEFT JOIN versions AS kept ON (kept.version = damaged.version OR kept.process_id = damaged.process_id)
    AND kept.file = damaged.source_sha256
  WHERE NOT EXISTS (SELECT 1 FROM used WHERE used.process_id = damaged.process_id AND used.version = damaged.version)
), counted AS (
  SELECT found.*, count(*) OVER (PARTITION BY record, stored, version) + count(*) OVER (PARTITION BY record, process, number) = 2 AS fits FROM found
), shown AS (
  SELECT DISTINCT record, stored, version, CASE WHEN fits THEN process END AS process, CASE WHEN fits AND process IS NOT NULL THEN number END AS number FROM counted
)
SELECT record, stored, version, process, number,
  -- Another letter than those of a process that the platform takes would not be safe between the quotes.
  CASE WHEN rtrim(process, 'ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_.-') = '' THEN
    'UPDATE ' || record || ' SET process_id = ''' || process || ''', version = ' || number
      || ' WHERE lower(hex(process_id)) = ''' || stored || ''' AND version = ' || version || ';'
  END AS repair
FROM shown ORDER BY record, stored, version;
