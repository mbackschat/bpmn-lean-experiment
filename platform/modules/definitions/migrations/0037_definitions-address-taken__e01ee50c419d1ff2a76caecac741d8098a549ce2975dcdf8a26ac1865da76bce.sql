-- A sent start whose address the engine holds for another start ends as `addressTaken` and no longer as one more
-- `integrityFailure`: it is no record of the instance at that address, and the start proven to have begun it takes
-- the row's place. Every existing row satisfies the replaced constraints, so no row changes; an earlier row of this
-- kind stays `integrityFailure`, which the platform reads as no record as well.
DO $migration$
DECLARE
  replaced record;
  replaced_count integer := 0;
BEGIN
  FOR replaced IN
    SELECT owner.oid::regclass AS table_name, constraint_name.conname
    FROM pg_constraint AS constraint_name
    JOIN pg_class AS owner ON owner.oid = constraint_name.conrelid
    WHERE owner.oid IN (
        'bpmn_platform.confirmed_process_instances'::regclass,
        'bpmn_platform.message_start_publications'::regclass
      )
      AND constraint_name.contype = 'c'
      AND pg_get_constraintdef(constraint_name.oid) LIKE '%''indeterminate''::text%'
  LOOP
    EXECUTE format('ALTER TABLE %s DROP CONSTRAINT %I', replaced.table_name, replaced.conname);
    replaced_count := replaced_count + 1;
  END LOOP;
  IF replaced_count <> 2 THEN
    RAISE EXCEPTION 'the state constraints of the starts were not found';
  END IF;
END
$migration$;

ALTER TABLE bpmn_platform.confirmed_process_instances
  ADD CONSTRAINT confirmed_process_instances_state_check CHECK (
    state IN ('reserved', 'starting', 'indeterminate', 'confirmed', 'integrityFailure', 'addressTaken')
  );

ALTER TABLE bpmn_platform.message_start_publications
  ADD CONSTRAINT message_start_publications_state_check CHECK (
    state IN ('reserved', 'starting', 'accepted', 'indeterminate', 'integrityFailure', 'addressTaken')
  );

ALTER TABLE bpmn_platform_meta.schema_epoch
  DROP CONSTRAINT schema_epoch_epoch_check;

DO $migration$
DECLARE
  updated_rows integer;
  retained_rows integer;
BEGIN
  UPDATE bpmn_platform_meta.schema_epoch
  SET epoch = 37
  WHERE singleton = true AND epoch = 36;
  GET DIAGNOSTICS updated_rows = ROW_COUNT;
  SELECT count(*) INTO retained_rows
  FROM bpmn_platform_meta.schema_epoch;
  IF updated_rows <> 1 OR retained_rows <> 1 THEN
    RAISE EXCEPTION 'unexpected schema epoch before migration 0037';
  END IF;
END
$migration$;

ALTER TABLE bpmn_platform_meta.schema_epoch
  ADD CONSTRAINT schema_epoch_epoch_check CHECK (epoch = 37);
