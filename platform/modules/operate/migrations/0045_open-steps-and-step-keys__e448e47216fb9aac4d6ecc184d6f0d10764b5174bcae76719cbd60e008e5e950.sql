-- The step of recovery that adds to the stored steps of an instance reads only those that are open, and no longer all of them. The
-- first index finds these. The second refuses what the whole history showed until now: a step that starts again under the key of one
-- that ended long ago. Its value is a digest, since a key can be longer than an index entry may be.
CREATE INDEX operate_flow_node_occurrences_open_idx
  ON bpmn_platform.operate_flow_node_occurrences (hosting_process_instance_id, start_revision, start_index)
  WHERE position('"terminal":"' in occurrence_json) = 0;

DO $migration$
DECLARE
  twice text;
BEGIN
  CREATE UNIQUE INDEX operate_flow_node_occurrences_key_idx
    ON bpmn_platform.operate_flow_node_occurrences (hosting_process_instance_id, md5(split_part(occurrence_json, ',"startRevision":', 1)));
EXCEPTION WHEN unique_violation THEN
  SELECT string_agg(format('instance %s, revisions %s', instance, revisions), '; ' ORDER BY instance, revisions) INTO twice
  FROM (
    SELECT encode(hosting_process_instance_id, 'escape') AS instance, string_agg(start_revision::text, ' and ' ORDER BY start_revision, start_index) AS revisions
    FROM bpmn_platform.operate_flow_node_occurrences
    GROUP BY hosting_process_instance_id, md5(split_part(occurrence_json, ',"startRevision":', 1))
    HAVING count(*) > 1
    ORDER BY hosting_process_instance_id
    LIMIT 20
  ) AS found;
  RAISE EXCEPTION 'migration 0045: a step is stored twice, which no recovery worker writes (at most 20 are named): %', twice;
END
$migration$;

ALTER TABLE bpmn_platform_meta.schema_epoch
  DROP CONSTRAINT schema_epoch_epoch_check;

DO $migration$
DECLARE
  updated_rows integer;
  retained_rows integer;
BEGIN
  UPDATE bpmn_platform_meta.schema_epoch
  SET epoch = 45
  WHERE singleton = true AND epoch = 44;
  GET DIAGNOSTICS updated_rows = ROW_COUNT;
  SELECT count(*) INTO retained_rows
  FROM bpmn_platform_meta.schema_epoch;
  IF updated_rows <> 1 OR retained_rows <> 1 THEN
    RAISE EXCEPTION 'unexpected schema epoch before migration 0045';
  END IF;
END
$migration$;

ALTER TABLE bpmn_platform_meta.schema_epoch
  ADD CONSTRAINT schema_epoch_epoch_check CHECK (epoch = 45);
