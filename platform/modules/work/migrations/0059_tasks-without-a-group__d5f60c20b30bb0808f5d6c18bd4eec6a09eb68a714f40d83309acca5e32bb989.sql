-- A task with a form field and no group is shown to the operators as a task, so the notice that stood for it, `formWithoutGroup`, is gone. A reader
-- takes an instance whose stored notices name another reason for damaged and leaves out all of its tasks. So the notice is taken out of the
-- stored readings. The task itself needs its name, which no reading stored: every open instance is read anew after this update.

-- Where nothing else was open, the instance counts as one whose tasks were not read yet, which the list says. The text is that of
-- JSON.stringify, in which no value can hold this member, as its quotes are escaped there. A damaged text stays as it is.
WITH unread AS (
  DELETE FROM bpmn_platform.work_instance_readings AS reading
  WHERE reading.unsupported_tasks_json LIKE '%"reason":"formWithoutGroup"%'
    AND CASE WHEN reading.unsupported_tasks_json IS JSON ARRAY THEN NOT EXISTS (
      SELECT 1 FROM json_array_elements(reading.unsupported_tasks_json::json) AS entry (notice)
      WHERE entry.notice::text NOT LIKE '%"reason":"formWithoutGroup"%'
    ) ELSE false END
    AND NOT EXISTS (SELECT 1 FROM bpmn_platform.work_open_tasks AS task WHERE task.process_instance_id = reading.process_instance_id)
  RETURNING reading.process_instance_id
)
UPDATE bpmn_platform.work_processes AS process SET has_part = false
FROM unread WHERE process.process_instance_id = unread.process_instance_id;

-- Beside other tasks or notices only this one goes, since these would be missing with it until the instance is read. `json` keeps each notice as it was written.
UPDATE bpmn_platform.work_instance_readings AS reading
SET unsupported_tasks_json = (
  SELECT '[' || COALESCE(string_agg(entry.notice::text, ',' ORDER BY entry.place), '') || ']'
  FROM json_array_elements(reading.unsupported_tasks_json::json) WITH ORDINALITY AS entry (notice, place)
  WHERE entry.notice::text NOT LIKE '%"reason":"formWithoutGroup"%'
)
WHERE reading.unsupported_tasks_json LIKE '%"reason":"formWithoutGroup"%' AND reading.unsupported_tasks_json IS JSON ARRAY;

ALTER TABLE bpmn_platform_meta.schema_epoch
  DROP CONSTRAINT schema_epoch_epoch_check;

DO $migration$
DECLARE
  updated_rows integer;
  retained_rows integer;
BEGIN
  UPDATE bpmn_platform_meta.schema_epoch
  SET epoch = 59
  WHERE singleton = true AND epoch = 58;
  GET DIAGNOSTICS updated_rows = ROW_COUNT;
  SELECT count(*) INTO retained_rows
  FROM bpmn_platform_meta.schema_epoch;
  IF updated_rows <> 1 OR retained_rows <> 1 THEN
    RAISE EXCEPTION 'unexpected schema epoch before migration 0059';
  END IF;
END
$migration$;

ALTER TABLE bpmn_platform_meta.schema_epoch
  ADD CONSTRAINT schema_epoch_epoch_check CHECK (epoch = 59);
