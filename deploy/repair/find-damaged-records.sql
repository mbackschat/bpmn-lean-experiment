-- Names the records of the definitions that a damaged disk took their process or their version from. It only reads. How to run it and
-- what to do with what it shows: docs/BACKUP-AND-RESTORE-GUIDE.md, "Before every repair".
--
-- A `repair` stands there only if the whole look finds one damaged record and another record proves what belongs there. A name is proven
-- by the file's own list of its processes, whose first one is the version's, or by a version of the same number whose name alone is one
-- byte away. The name of a version is written anew only where no process can have the one that stands there. A number is proven for planned starts alone, by the file of their version. Nothing tells two versions of a process apart
-- in the other tables: each could stand where the other one was.
WITH RECURSIVE places(step) AS (
  SELECT 0 UNION ALL SELECT step + 1 FROM places WHERE step < 63
), versions AS (
  SELECT own.process_id, own.version, encode(own.process_id, 'hex') AS stored, encode(own.process_id, 'escape') AS process, own.start_capabilities_json AS starts, own.source_sha256 AS file,
    EXISTS (SELECT 1 FROM bpmn_platform.definition_processes AS one WHERE one.process_id = own.process_id AND one.version = own.version) AS declared,
    EXISTS (SELECT 1 FROM bpmn_platform.definition_engine_registrations AS one WHERE one.process_id = own.process_id AND one.version = own.version) AS answered,
    EXISTS (SELECT 1 FROM bpmn_platform.definition_processes AS one WHERE one.process_id = own.process_id AND one.version = own.version
      AND substr(encode(convert_to(one.declared_json, 'UTF8'), 'escape'), 1, length(encode(own.process_id, 'escape')) + 3) = '["' || encode(own.process_id, 'escape') || '"') AS named,
    EXISTS (SELECT 1 FROM bpmn_platform.definition_timer_starts AS one WHERE one.process_id = own.process_id AND one.version = own.version) AS timed,
    EXISTS (SELECT 1 FROM bpmn_platform.definition_schedules AS one WHERE one.process_id = own.process_id AND one.version = own.version) AS planned
  FROM bpmn_platform.definition_versions AS own
), numbers AS (
  SELECT process_id, count(*) AS total, max(version) AS newest FROM bpmn_platform.definition_versions GROUP BY process_id
), keys AS (
  SELECT 'definition_processes' AS record, process_id, version, encode(convert_to(declared_json, 'UTF8'), 'escape') AS content FROM bpmn_platform.definition_processes
  UNION ALL SELECT 'definition_engine_registrations', process_id, version, NULL FROM bpmn_platform.definition_engine_registrations
  UNION ALL SELECT 'definition_timer_starts', process_id, version, start_event_id FROM bpmn_platform.definition_timer_starts
  UNION ALL SELECT 'definition_schedules', process_id, version, source_sha256 FROM bpmn_platform.definition_schedules
), lost AS (
  SELECT record, process_id, version, encode(process_id, 'hex') AS stored, encode(process_id, 'escape') AS process, count(*) AS total, min(content) AS content, max(content) AS other_content
  FROM keys WHERE NOT EXISTS (SELECT 1 FROM bpmn_platform.definition_versions AS one WHERE one.process_id = keys.process_id AND one.version = keys.version)
  GROUP BY record, process_id, version
), bare AS (
  SELECT * FROM versions WHERE NOT declared AND NOT answered
), look AS (
  SELECT (SELECT count(*) FROM bare) AS versions, (SELECT count(*) FROM lost) AS others, (SELECT count(*) FROM (SELECT DISTINCT process_id, version FROM lost) AS one) AS keys
), near AS (
  SELECT damaged.stored, damaged.version, own.process, count(*) OVER (PARTITION BY damaged.stored, damaged.version) AS total
  FROM (SELECT stored, version FROM bare UNION SELECT stored, version FROM lost) AS damaged
  JOIN (SELECT stored, process, version FROM versions UNION SELECT stored, process, version FROM lost WHERE record = 'definition_processes') AS own
    ON own.version = damaged.version AND own.stored <> damaged.stored AND length(own.stored) = length(damaged.stored)
    AND EXISTS (SELECT 1 FROM places WHERE substr(own.stored, 1, 2 * step) = substr(damaged.stored, 1, 2 * step) AND substr(own.stored, 2 * step + 3) = substr(damaged.stored, 2 * step + 3))
), proven AS (
  SELECT 'definition_versions' AS record, damaged.stored, damaged.version, 1 AS total, kept.process, kept.version AS number
  FROM look JOIN bare AS damaged ON look.versions = 1 AND look.keys = 1 AND NOT damaged.timed AND NOT damaged.planned
  JOIN lost AS kept ON kept.record = 'definition_processes' AND kept.total = 1 AND substr(kept.content, 1, length(kept.process) + 3) = '["' || kept.process || '"'
  JOIN near ON near.stored = damaged.stored AND near.version = damaged.version AND near.total = 1 AND near.process = kept.process
  WHERE kept.version = damaged.version
    AND kept.version = (SELECT count(*) + 1 FROM versions AS one WHERE one.process_id = kept.process_id AND one.version BETWEEN 1 AND kept.version - 1)
    AND rtrim(damaged.process, 'ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_.-') <> ''
  UNION ALL
  SELECT damaged.record, damaged.stored, damaged.version, damaged.total, kept.process, kept.version
  FROM look JOIN lost AS damaged ON look.others = 1 AND damaged.content = damaged.other_content
  JOIN versions AS kept ON look.versions = CASE WHEN kept.declared OR kept.answered THEN 0 ELSE 1 END
  JOIN numbers ON numbers.process_id = kept.process_id
  LEFT JOIN near ON near.stored = damaged.stored AND near.version = damaged.version AND near.total = 1
  WHERE (damaged.record = 'definition_processes' AND damaged.total = 1 AND NOT kept.declared AND substr(damaged.content, 1, length(kept.process) + 3) = '["' || kept.process || '"'
      AND kept.version = damaged.version AND kept.version = (SELECT count(*) FROM versions AS one WHERE one.process_id = kept.process_id AND one.version BETWEEN 1 AND kept.version))
    OR (damaged.record = 'definition_timer_starts' AND damaged.total = 1 AND look.versions = 0 AND kept.named AND NOT kept.timed
      AND kept.starts LIKE '%"timerStarts":[{%' AND replace(kept.starts, '"' || damaged.content || '"', '') <> kept.starts
      AND kept.version = damaged.version AND kept.process = near.process)
    OR (damaged.record = 'definition_schedules' AND look.versions = 0 AND kept.named AND kept.file = damaged.content
      AND ((kept.version = damaged.version AND kept.process = near.process) OR (kept.process_id = damaged.process_id AND numbers.total = numbers.newest
        AND (SELECT count(*) FROM versions AS one WHERE one.process_id = kept.process_id AND one.file = kept.file) = 1)))
), shown AS (
  SELECT record, stored, version, process AS belongs, number, total FROM proven WHERE (SELECT count(*) FROM proven) = 1
  UNION ALL SELECT 'definition_versions', stored, version, NULL, NULL, 1 FROM bare WHERE (SELECT count(*) FROM proven) <> 1
  UNION ALL SELECT record, stored, version, NULL, NULL, total FROM lost WHERE (SELECT count(*) FROM proven) <> 1
)
SELECT current_database() AS database, record, stored, version,
  -- Another letter than those of a process that the platform takes would not be safe between the quotes.
  CASE WHEN rtrim(belongs, 'ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_.-') = '' THEN
    'UPDATE bpmn_platform.' || record || ' SET process_id = decode(''' || belongs || ''', ''escape''), version = ' || number
      || ' WHERE encode(process_id, ''hex'') = ''' || stored || ''' AND version = ' || version || ';'
  END AS repair,
  CASE WHEN rtrim(belongs, 'ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_.-') = '' THEN 'UPDATE ' || total END AS answer
FROM (SELECT 1 AS one) AS always LEFT JOIN shown ON 1 = 1 ORDER BY record, stored, version;
