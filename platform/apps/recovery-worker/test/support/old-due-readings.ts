/** The statements of before migration 0056, word for word but for the view that the migration drops, which stands in them by its text. */
const schemaEpoch = 56;

export function oldDueReadingsSql(now: string): string {
  const changed = (source: string, head: string) => `
    SELECT 1 FROM bpmn_platform.possible_instance_changes AS later
    WHERE later.source = '${source}' AND later.hosting_process_instance_id = reading.process_instance_id AND later.ordinal > reading.${head}
  `;
  const withoutPart = (registrations: string, parts: string) => `
    SELECT process.process_instance_id FROM bpmn_platform.${registrations} AS process
    WHERE process.observation IN ('active', 'indeterminate')
      AND (SELECT part.process_instance_id FROM bpmn_platform.${parts} AS part WHERE part.process_instance_id = process.process_instance_id) IS NULL
  `;
  return `
    SELECT open.process_instance_id AS candidate_key
    FROM bpmn_platform.open_instances AS open
    LEFT JOIN LATERAL (SELECT * FROM bpmn_platform.instance_readings AS reading WHERE reading.process_instance_id = open.process_instance_id OFFSET 0) AS reading ON true
    WHERE reading.read_at_epoch_ms IS NULL
      OR (reading.incomplete_readings > 0 AND (
        reading.complete_again_at_epoch_ms IS NULL OR reading.complete_again_at_epoch_ms <= ${now} OR reading.complete_again_at_epoch_ms > ${now} + 300000
      ))
      OR ((reading.listed_mark = reading.read_mark) IS NOT TRUE AND (
        reading.listed_mark IS DISTINCT FROM reading.answered_mark OR reading.read_again_at_epoch_ms <= ${now} OR reading.read_again_at_epoch_ms > ${now} + 300000
      ))
      OR EXISTS (SELECT 1 FROM (${withoutPart("operate_process_instances", "operate_instance_readings")} UNION ALL ${withoutPart("work_processes", "work_instance_readings")}) AS lacking
        WHERE lacking.process_instance_id = open.process_instance_id)
      OR reading.look_again_at_epoch_ms <= ${now}
      OR reading.schema_epoch <> ${String(schemaEpoch)}
      OR reading.read_at_epoch_ms > ${now} + 1000
      OR reading.read_at_epoch_ms < (SELECT older_since_epoch_ms FROM bpmn_platform.operate_engine_population WHERE older_since_epoch_ms <= ${now} + 1000)
      OR reading.read_at_epoch_ms < (SELECT put_back_at_epoch_ms FROM bpmn_platform.instance_look WHERE put_back_at_epoch_ms <= ${now} + 1000)
      OR EXISTS (${changed("work", "work_action_head")} UNION ALL ${changed("operate", "operate_action_head")})
  `;
}

/** What the last statement of a whole look found for its DELETE; `$1` are the listed instances. */
export const oldEndedSql = `
  SELECT stored.process_instance_id FROM bpmn_platform.instance_readings AS stored
  WHERE NOT EXISTS (SELECT 1 FROM bpmn_platform.open_instances AS open WHERE open.process_instance_id = stored.process_instance_id)
    AND stored.history_again_at_epoch_ms IS NULL
    AND stored.process_instance_id NOT IN (SELECT * FROM unnest($1::bytea[]))
`;
