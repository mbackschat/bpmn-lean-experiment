-- What the daily check of the two action histories found and how far the one under way has come, one row for each. It is written by the
-- recovery Workers and read for the page Incidents. Deleting a row has its history checked anew at once.
CREATE TABLE bpmn_platform.action_history_checks (
  history text PRIMARY KEY CHECK (history IN ('work', 'incident')),
  began_at_epoch_ms bigint NOT NULL CHECK (began_at_epoch_ms BETWEEN 0 AND 9007199254740991),
  -- The check under way: up to which entry it goes, up to which it has come and what it found. NULL while none is.
  through_ordinal bigint CHECK (through_ordinal BETWEEN 0 AND 9007199254740991),
  checked_ordinal bigint CHECK (checked_ordinal BETWEEN 0 AND through_ordinal),
  found_damaged bigint CHECK (found_damaged >= 0),
  found_missing bigint CHECK (found_missing >= 0),
  -- The last one that ended, NULL before the first. result_compared is false where the two records could not be compared entry by entry.
  result_at_epoch_ms bigint CHECK (result_at_epoch_ms BETWEEN 0 AND 9007199254740991),
  result_entries bigint CHECK (result_entries >= 0),
  result_damaged bigint CHECK (result_damaged >= 0),
  result_missing bigint CHECK (result_missing >= 0),
  result_compared boolean,
  CHECK (num_nulls(through_ordinal, checked_ordinal, found_damaged, found_missing) IN (0, 4)),
  CHECK (num_nulls(result_at_epoch_ms, result_entries, result_damaged, result_missing, result_compared) IN (0, 5))
);

ALTER TABLE bpmn_platform_meta.schema_epoch
  DROP CONSTRAINT schema_epoch_epoch_check;

DO $migration$
DECLARE
  updated_rows integer;
  retained_rows integer;
BEGIN
  UPDATE bpmn_platform_meta.schema_epoch
  SET epoch = 54
  WHERE singleton = true AND epoch = 53;
  GET DIAGNOSTICS updated_rows = ROW_COUNT;
  SELECT count(*) INTO retained_rows
  FROM bpmn_platform_meta.schema_epoch;
  IF updated_rows <> 1 OR retained_rows <> 1 THEN
    RAISE EXCEPTION 'unexpected schema epoch before migration 0054';
  END IF;
END
$migration$;

ALTER TABLE bpmn_platform_meta.schema_epoch
  ADD CONSTRAINT schema_epoch_epoch_check CHECK (epoch = 54);
