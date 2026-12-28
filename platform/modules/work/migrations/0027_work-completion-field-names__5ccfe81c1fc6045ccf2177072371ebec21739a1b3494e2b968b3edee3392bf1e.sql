-- A structured completion keeps the names of the fields its request submitted. An earlier action holds only the resolved
-- value of every field, so which of them its user named is not known: it gets the names of all its values, the resolution
-- variable among them. No request can name that one, so a repeat of such an action is refused as different, while
-- recovery, which sends the stored values and compares no request, finishes it.
--
-- The text is changed as text. PostgreSQL's JSON functions refuse U+0000, which a value may hold, and jsonb would lose the
-- exact bytes the reader demands. Inside a JSON string every quotation mark is escaped, so no value can hold the searched
-- members. The names keep the order of the values, which is the canonical one the reader demands of both, so no collation
-- takes part. A damaged binding stays as it is.
UPDATE bpmn_platform.work_completions
SET binding_json = COALESCE(
  replace(
    binding_json,
    ',"submittedValues":[',
    ',"submittedKeys":[' || (
      SELECT string_agg(found.names[1], ',' ORDER BY found.place)
      FROM regexp_matches(binding_json, '\{"key":("(?:[^"\\]|\\.)*"),"value":', 'g') WITH ORDINALITY AS found(names, place)
    ) || '],"submittedValues":['
  ),
  binding_json
)
WHERE binding_json IS JSON OBJECT
  AND position(',"submittedValues":[' IN binding_json) > 0
  AND position(',"submittedKeys":[' IN binding_json) = 0;

ALTER TABLE bpmn_platform_meta.schema_epoch
  DROP CONSTRAINT schema_epoch_epoch_check;

DO $migration$
DECLARE
  updated_rows integer;
  retained_rows integer;
BEGIN
  UPDATE bpmn_platform_meta.schema_epoch
  SET epoch = 27
  WHERE singleton = true AND epoch = 26;
  GET DIAGNOSTICS updated_rows = ROW_COUNT;
  SELECT count(*) INTO retained_rows
  FROM bpmn_platform_meta.schema_epoch;
  IF updated_rows <> 1 OR retained_rows <> 1 THEN
    RAISE EXCEPTION 'unexpected schema epoch before migration 0027';
  END IF;
END
$migration$;

ALTER TABLE bpmn_platform_meta.schema_epoch
  ADD CONSTRAINT schema_epoch_epoch_check CHECK (epoch = 27);
