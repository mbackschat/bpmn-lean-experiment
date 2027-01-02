import { countStoredSteps } from "@bpmn-lean/platform-operate";
import type { ExecutionPublicationProjectionImage } from "@bpmn-lean/platform-operate";

import { executionRows, storedEndRow } from "../stored-occurrence-pair-fixture.ts";

type Query = Readonly<{ text: string; values?: readonly unknown[] }>;
type StoredStep = Readonly<{ revision: number; index: number; text: string }>;
type Header = Readonly<{ identity_json: unknown; status: unknown; head_revision: unknown; producer_head_revision: unknown }>;

const numberText = (value: unknown) => value === null || value === undefined ? null : String(value);
const uniqueKey = (text: string) => text.split(',"startRevision":', 1)[0];
/** `isOpenOccurrenceSql`. */
const isOpen = (text: string) => !text.includes('"terminal":"');

/**
 * The tables of one instance's occurrences and of its count as the statements of recovery leave them, beside an execution that the test
 * sets. What a statement computes itself is done here as its text says; the PostgreSQL tests hold the text to that.
 */
export function occurrenceTables() {
  const tables = {
    execution: null as ExecutionPublicationProjectionImage | null,
    header: null as Header | null,
    batches: new Map<number, string>(),
    steps: new Map<string, StoredStep>(),
    contribution: null as string | null,
    /** The revisions of the execution's records that are missing. */
    lostRecords: new Set<number>(),
    /** The index that refuses a step whose key is stored. */
    refusingIndex: "operate_flow_node_occurrences_key_idx",
    /** How often a statement read all batches or all steps into the program. */
    wholeReads: 0,
    session: { query: async (query: Query) => answer(query) },
    /** Runs `work` as a transaction, which leaves nothing where it fails. */
    transaction: async (work: (session: never) => Promise<void>): Promise<void> => {
      const { header, contribution, batches, steps } = tables;
      const before = { header, contribution, batches: new Map(batches), steps: new Map(steps) };
      try {
        await work(tables.session as never);
      } catch (error: unknown) {
        Object.assign(tables, before);
        throw error;
      }
    },
    /** What the family of the statistics does with the instance. */
    count: async (): Promise<void> => {
      await tables.transaction(async (session) => { await countStoredSteps(session, tables.execution!.identity.processInstanceId); });
    },
  };

  const answer = ({ text, values = [] }: Query): Readonly<{ rows: readonly unknown[]; rowCount: number }> => {
    const [, second, third, fourth, fifth] = values;
    const found = (...rows: readonly unknown[]) => ({ rows, rowCount: rows.length });
    if (/occurrence_rows|occurrence_batches,/u.test(text) && !text.includes("open_occurrence_rows")) tables.wholeReads += 1;
    if (text.includes("AS open_occurrence_rows")) return found(endRow());
    if (/^\s*WITH registration/u.test(text)) return found(...executionRows(tables.execution));
    if (text.includes("AS element_json")) return found(...countedByDatabase(String(second)));
    if (text.includes("INSERT INTO bpmn_platform.operate_flow_node_occurrence_publications")) {
      tables.header = { identity_json: second, status: third, head_revision: fourth, producer_head_revision: fifth };
    } else if (text.includes("INSERT INTO bpmn_platform.operate_flow_node_occurrence_batches")) {
      tables.batches.set(Number(second), String(fifth));
    } else if (text.includes("INSERT INTO bpmn_platform.operate_flow_node_occurrences")) {
      const step = { revision: Number(second), index: Number(third), text: String(fourth) };
      if ([...tables.steps.values()].some((stored) => uniqueKey(stored.text) === uniqueKey(step.text))) {
        throw Object.assign(new Error("duplicate key value violates unique constraint"), { code: "23505", constraint: tables.refusingIndex });
      }
      tables.steps.set(`${String(second)}/${String(third)}`, step);
    } else if (text.includes("UPDATE bpmn_platform.operate_flow_node_occurrences")) {
      const place = `${String(third)}/${String(fourth)}`;
      const stored = tables.steps.get(place);
      if (stored?.text !== fifth) return found();
      tables.steps.set(place, { ...stored!, text: String(values[0]) });
    } else if (text.includes("INSERT INTO bpmn_platform.operate_step_contributions")) {
      tables.contribution = String(second);
    } else if (text.includes("DELETE FROM bpmn_platform.operate_step_contributions")) {
      tables.contribution = null;
    } else if (text.includes("SELECT contribution_json")) {
      return tables.contribution === null ? found() : found({ contribution_json: tables.contribution });
    } else if (text.includes("FROM bpmn_platform.operate_flow_node_occurrence_publications")) {
      return tables.header === null ? found() : found(headerColumns());
    }
    return { rows: [], rowCount: 1 };
  };

  const headerColumns = () => ({
    occurrence_identity_json: tables.header?.identity_json ?? null, occurrence_status: tables.header?.status ?? null,
    occurrence_head_revision: numberText(tables.header?.head_revision), occurrence_producer_head_revision: numberText(tables.header?.producer_head_revision),
  });

  const endRow = () => {
    const from = Number(tables.header?.head_revision ?? 0);
    const row = storedEndRow(tables.execution, { identity: tables.execution!.identity, status: "healthy", headRevision: from, producerHeadRevision: null, batches: [], occurrences: [] } as never, tables.contribution);
    const last = [...tables.batches.entries()].toSorted(([left], [right]) => right - left)[0];
    return {
      ...row, ...headerColumns(),
      execution_records: (row.execution_records as { revision: string }[]).filter(({ revision }) => !tables.lostRecords.has(Number(revision))),
      last_occurrence_revision: last === undefined ? null : String((JSON.parse(last[1]) as { throughRevision: number }).throughRevision),
      open_occurrence_rows: [...tables.steps.values()].filter(({ text }) => isOpen(text))
        .map(({ revision, index, text }) => ({ start_revision: String(revision), start_index: String(index), occurrence_json: text })),
    };
  };

  /** `postgresqlStepCountSql`, in the order of the last step first, since a database promises none. */
  const countedByDatabase = (own: string) => {
    const groups = new Map<string | null, { steps: number; open: number; completed: number; cancelled: number }>();
    for (const { text } of [...tables.steps.values()].toReversed()) {
      const element = text.startsWith(own) && text.includes('"role":"element"}') ? text.split('"elementId":')[1]!.split(',"activation":')[0]! : null;
      const group = groups.get(element) ?? { steps: 0, open: 0, completed: 0, cancelled: 0 };
      group.steps += 1;
      if (text.endsWith('"terminal":null}')) group.open += 1;
      if (text.endsWith('"terminal":"completed"}')) group.completed += 1;
      if (text.endsWith('"terminal":"cancelled"}')) group.cancelled += 1;
      groups.set(element, group);
    }
    return [...groups].map(([element, { steps, open, completed, cancelled }]) => ({
      element_json: element, steps: String(steps), open: String(open), completed: String(completed), cancelled: String(cancelled),
    }));
  };
  return tables;
}
