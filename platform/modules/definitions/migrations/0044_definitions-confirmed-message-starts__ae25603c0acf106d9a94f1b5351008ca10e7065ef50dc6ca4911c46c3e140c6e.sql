-- Whether recovery has seen that the instance of an accepted Message start is confirmed. Its list could otherwise find the starts that
-- are not only by comparing every start ever made with its instance. No answer looks at the mark. Every column value begins as true
-- because that writes no row, and the starts for which it is not true are few.
ALTER TABLE bpmn_platform.message_start_publications
  ADD COLUMN confirmation_stored boolean NOT NULL DEFAULT true;
ALTER TABLE bpmn_platform.message_start_publications
  ALTER COLUMN confirmation_stored SET DEFAULT false;

UPDATE bpmn_platform.message_start_publications AS publication
SET confirmation_stored = false
WHERE publication.state <> 'accepted' OR NOT EXISTS (
  SELECT 1
  FROM bpmn_platform.confirmed_process_instances AS confirmed
  WHERE confirmed.process_instance_id = publication.process_instance_id
    AND confirmed.state = 'confirmed'
);

DROP INDEX bpmn_platform.message_start_publications_reconciliation_idx;
CREATE INDEX message_start_publications_reconciliation_idx
  ON bpmn_platform.message_start_publications (publication_id)
  WHERE state IN ('reserved', 'starting', 'indeterminate')
    OR (state = 'accepted' AND NOT confirmation_stored);

ALTER TABLE bpmn_platform_meta.schema_epoch
  DROP CONSTRAINT schema_epoch_epoch_check;

DO $migration$
DECLARE
  updated_rows integer;
  retained_rows integer;
BEGIN
  UPDATE bpmn_platform_meta.schema_epoch
  SET epoch = 44
  WHERE singleton = true AND epoch = 43;
  GET DIAGNOSTICS updated_rows = ROW_COUNT;
  SELECT count(*) INTO retained_rows
  FROM bpmn_platform_meta.schema_epoch;
  IF updated_rows <> 1 OR retained_rows <> 1 THEN
    RAISE EXCEPTION 'unexpected schema epoch before migration 0044';
  END IF;
END
$migration$;

ALTER TABLE bpmn_platform_meta.schema_epoch
  ADD CONSTRAINT schema_epoch_epoch_check CHECK (epoch = 44);
