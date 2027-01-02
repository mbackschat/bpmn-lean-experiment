/** The sketch that the trial measures: the columns, indexes and statements with which the database picks a page of open tasks, and what a server makes of it. */
import { hash } from "node:crypto";

import { decodeWorkTaskSnapshot } from "@bpmn-lean/platform-contracts";
import type { PublicWorkTask } from "@bpmn-lean/platform-contracts";
import type { PostgresqlQuery, PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { joinByKeySql, laterActionsValueSql } from "@bpmn-lean/platform-recovery-runtime";

const built = async (path: string): Promise<unknown> => await import(new URL(`../../../../${path}`, import.meta.url).href);
const { FakeActorResolver, isTaskClaimable, isTaskVisible, OperationsAuthorizationPolicy, TaskAuthorizationPolicy } = await built("foundation/identity-policy/dist/index.js") as typeof import("../../../../foundation/identity-policy/src/index.ts");
const { decodeSnapshotTask } = await built("modules/work/dist/postgresql-work-snapshot-reader.js") as typeof import("../../../../modules/work/src/postgresql-work-snapshot-reader.ts");
const { decodePostgresqlRegistration } = await built("modules/work/dist/postgresql-work-values.js") as typeof import("../../../../modules/work/src/postgresql-work-values.ts");
const { projectVisibleSystemWorkTask } = await built("modules/work/dist/work-task-projection.js") as typeof import("../../../../modules/work/src/work-task-projection.ts");
const { claimInForce } = await built("modules/work/dist/work-transition-values.js") as typeof import("../../../../modules/work/src/work-transition-values.ts");
export { FakeActorResolver, OperationsAuthorizationPolicy, TaskAuthorizationPolicy };

export const operations = "operations";
const tasks = "bpmn_platform.work_open_tasks";

/** `place` is that of the instance among all that were registered, `rank` counts down from the highest priority, and a group of no byte stands for none. */
export const columns = `
  ALTER TABLE ${tasks} ADD COLUMN group_id bytea NOT NULL DEFAULT '', ADD COLUMN holder bytea, ADD COLUMN rank smallint NOT NULL DEFAULT 50,
    ADD COLUMN stands_back boolean NOT NULL DEFAULT false, ADD COLUMN place bigint NOT NULL DEFAULT 0, ADD COLUMN search_text text NOT NULL DEFAULT '',
    ADD COLUMN named_person bytea, ADD COLUMN shown_json text, ADD COLUMN shown_form smallint NOT NULL DEFAULT 0, ADD COLUMN shown_hash bytea`;
/** The form in which the public text of a task is stored. A text of another one is not used. */
export const shownForm = 1;
/**
 * Writes the public text with its checksum where the reading of the product would write it. The trial has it in the database, so that each of its
 * statements that makes a task makes the text as well.
 */
export const shownTexts = [
  `CREATE FUNCTION bpmn_platform.write_shown_task() RETURNS trigger LANGUAGE plpgsql AS $body$
    BEGIN
      NEW.shown_json := '{"task":' || CASE WHEN NEW.named_person IS NULL THEN NEW.task_json ELSE replace(NEW.task_json, ',"namedPerson":' || to_json(convert_from(NEW.named_person, 'UTF8'))::text, '') END
        || ',"hostingInstance":' || (SELECT public_instance_json FROM bpmn_platform.work_processes WHERE process_instance_id = NEW.process_instance_id) || '}';
      NEW.shown_form := ${String(shownForm)};
      NEW.shown_hash := sha256(convert_to(concat_ws(E'\\n', convert_from(NEW.task_process_instance_id, 'UTF8'), convert_from(NEW.element_id, 'UTF8'), NEW.activation, convert_from(NEW.group_id, 'UTF8'),
        coalesce(convert_from(NEW.named_person, 'UTF8'), ''), NEW.shown_json), 'UTF8'));
      RETURN NEW;
    END
  $body$`,
  `CREATE TRIGGER write_shown_task BEFORE INSERT OR UPDATE OF task_json, group_id, named_person ON ${tasks} FOR EACH ROW EXECUTE FUNCTION bpmn_platform.write_shown_task()`,
] as const;
const order = ["rank", "stands_back", "place", "task_process_instance_id", "element_id", "activation"] as const;
export const indexes = [
  `CREATE INDEX work_open_tasks_free_idx ON ${tasks} (group_id, ${order.join(", ")}) INCLUDE (process_instance_id) WHERE holder IS NULL`,
  `CREATE INDEX work_open_tasks_held_idx ON ${tasks} (holder, ${order.join(", ")}) INCLUDE (process_instance_id, group_id, named_person) WHERE holder IS NOT NULL`,
  `CREATE TABLE bpmn_platform.work_task_texts AS SELECT group_id, ${order.join(", ")}, process_instance_id, search_text FROM ${tasks} WHERE holder IS NULL`,
] as const;

export type Person = Readonly<{ id: string; groups: readonly string[] }>;
/** The last row of a page, after which the next one begins. */
export type Cursor = Readonly<Record<typeof order[number], unknown>>;
export type PageRow = PostgresqlRow & Cursor;

/** The groups of which a person may see the free tasks, as the product decides it: the tasks without a group are those of the operators. */
export const groupsOf = ({ groups }: Person): readonly Buffer[] => [...groups, ...(groups.includes(operations) ? [""] : [])].map((group) => Buffer.from(group));

/** What a person holds: whom the model names needs no group for it. */
const ownSql = "holder = $2 AND (group_id = ANY ($3::bytea[]) OR named_person = $2)";
/** What was done with an instance since its reading, which hardly any has: only then the value is made. */
const laterActionsSql = `CASE WHEN EXISTS (SELECT 1 FROM bpmn_platform.work_audit_outbox AS owed WHERE owed.hosting_process_instance_id = page.process_instance_id AND owed.reading_owed AND owed.action_outcome IN ('committed', 'indeterminate'))
          OR EXISTS (SELECT 1 FROM bpmn_platform.operate_incident_action_audit_outbox AS owed WHERE owed.hosting_process_instance_id = page.process_instance_id AND owed.reading_owed AND owed.action_outcome IN ('committed', 'indeterminate', 'outcomeUnknown'))
          THEN ${laterActionsValueSql("reading")} END AS later_actions`;

/** One page of `size` rows and one more, which says whether another page follows. The first page has the person's own tasks before all others, and a count up to `countTo`. */
export function pageQuery(person: Person, size: number, after: Cursor | null, countTo: number): PostgresqlQuery {
  const groups = groupsOf(person);
  const values: unknown[] = [size + 1, Buffer.from(person.id), groups, countTo, ...(after === null ? [] : order.map((column) => after[column]))];
  const isAfter = after === null ? "" : `AND (${order.join(", ")}) > (${order.map((_, index) => `$${String(index + 5)}`).join(", ")})`;
  const keys = `process_instance_id, ${order.join(", ")}`;
  // One arm for each group, each in the order of the index, so that they are merged and no arm is read further than the page needs.
  const arms = groups.map((_, index) => `(SELECT ${keys} FROM ${tasks} WHERE holder IS NULL AND group_id = $${String(values.length + index + 1)} ${isAfter} ORDER BY ${order.join(", ")} LIMIT $1)`);
  // Somebody without a group has no arm, and a statement without one is none.
  const merged = arms.length === 0 ? `SELECT ${keys} FROM ${tasks} WHERE false` : arms.join(" UNION ALL ");
  return {
    text: `
      WITH free AS MATERIALIZED (SELECT * FROM (${merged}) AS merged ORDER BY ${order.join(", ")} LIMIT $1),
      own AS MATERIALIZED (SELECT ${keys} FROM ${tasks} WHERE $2::bytea IS NOT NULL AND ${after === null ? ownSql : `false AND ${ownSql}`} ORDER BY ${order.join(", ")} LIMIT $1),
      page AS MATERIALIZED (SELECT 0 AS section, own.* FROM own UNION ALL SELECT 1, free.* FROM free ORDER BY section, ${order.join(", ")} LIMIT $1),
      counted AS MATERIALIZED (SELECT count(*) AS free_tasks FROM (SELECT 1 FROM ${tasks} WHERE holder IS NULL AND group_id = ANY ($3::bytea[]) LIMIT $4) AS counted_rows)
      SELECT page.section, page.rank, page.stands_back, page.place, (SELECT free_tasks FROM counted) AS free_tasks, process.*, reading.read_at_epoch_ms, fresh.fresh_at_epoch_ms,
        ${laterActionsSql},
        task.task_process_instance_id, task.element_id, task.activation, task.task_json, task.structured_task_json, task.worklist_priority, claim.claim_generation, claim.actor_id
      FROM page
      ${joinByKeySql("bpmn_platform.work_processes", "process", "process.process_instance_id = page.process_instance_id")}
      ${joinByKeySql("bpmn_platform.instance_readings", "reading", "reading.process_instance_id = page.process_instance_id")}
      ${joinByKeySql("bpmn_platform.fresh_readings", "fresh", "fresh.process_instance_id = page.process_instance_id")}
      ${joinByKeySql(tasks, "task", "task.process_instance_id = page.process_instance_id AND task.task_process_instance_id = page.task_process_instance_id AND task.element_id = page.element_id AND task.activation = page.activation")}
      ${joinByKeySql("bpmn_platform.work_claims", "claim", "claim.hosting_process_instance_id = page.process_instance_id AND claim.task_process_instance_id = page.task_process_instance_id AND claim.element_id = page.element_id AND claim.activation = page.activation")}
      ORDER BY page.section, ${order.map((column) => `page.${column}`).join(", ")}
    `,
    values: [...values, ...groups],
  };
}

/**
 * The same page in the second form: from each group at most one page, sorted together, and of the tasks their stored public texts. The groups are
 * one value, so the statement is the same for somebody without a group and for somebody in very many.
 */
export function storedPageQuery(person: Person, size: number, after: Cursor | null, countTo: number): PostgresqlQuery {
  const isAfter = after === null ? "" : `AND (${order.join(", ")}) > (${order.map((_, index) => `$${String(index + 5)}`).join(", ")})`;
  const keys = `process_instance_id, ${order.join(", ")}`;
  return {
    text: `
      WITH free AS MATERIALIZED (
        SELECT of_group.* FROM unnest($3::bytea[]) AS mine(id)
        CROSS JOIN LATERAL (SELECT ${keys} FROM ${tasks} WHERE holder IS NULL AND group_id = mine.id ${isAfter} ORDER BY ${order.join(", ")} LIMIT $1) AS of_group
        ORDER BY ${order.join(", ")} LIMIT $1
      ),
      own AS MATERIALIZED (SELECT ${keys} FROM ${tasks} WHERE $2::bytea IS NOT NULL AND ${after === null ? ownSql : `false AND ${ownSql}`} ORDER BY ${order.join(", ")} LIMIT $1),
      page AS MATERIALIZED (SELECT 0 AS section, own.* FROM own UNION ALL SELECT 1, free.* FROM free ORDER BY section, ${order.join(", ")} LIMIT $1),
      counted AS MATERIALIZED (SELECT count(*) AS free_tasks FROM (SELECT 1 FROM ${tasks} WHERE holder IS NULL AND group_id = ANY ($3::bytea[]) LIMIT $4) AS counted_rows)
      SELECT page.section, page.rank, page.stands_back, page.place, (SELECT free_tasks FROM counted) AS free_tasks, ${laterActionsSql},
        page.task_process_instance_id, page.element_id, page.activation, task.group_id, task.named_person, task.shown_json, task.shown_form, task.shown_hash, claim.claim_generation, claim.actor_id
      FROM page
      ${joinByKeySql("bpmn_platform.instance_readings", "reading", "reading.process_instance_id = page.process_instance_id")}
      ${joinByKeySql(tasks, "task", "task.process_instance_id = page.process_instance_id AND task.task_process_instance_id = page.task_process_instance_id AND task.element_id = page.element_id AND task.activation = page.activation")}
      ${joinByKeySql("bpmn_platform.work_claims", "claim", "claim.hosting_process_instance_id = page.process_instance_id AND claim.task_process_instance_id = page.task_process_instance_id AND claim.element_id = page.element_id AND claim.activation = page.activation")}
      ORDER BY page.section, ${order.map((column) => `page.${column}`).join(", ")}
    `,
    values: [size + 1, Buffer.from(person.id), groupsOf(person), countTo, ...(after === null ? [] : order.map((column) => after[column]))],
  };
}

/** Where a page whose last row is `row` goes on. After the person's own tasks the free ones begin at their first. */
export const cursorOf = (row: PageRow): Cursor | null => Number(row.section) === 0 ? null : Object.fromEntries(order.map((column) => [column, row[column]])) as Cursor;

/** The free tasks of `groups` of which every word of `words` is a part, from the text beside the task or from a narrow table. */
export const searchQuery = (groups: readonly Buffer[], words: readonly string[], size: number, isNarrow: boolean): PostgresqlQuery => ({
  text: `SELECT process_instance_id, ${order.join(", ")} FROM ${isNarrow ? "bpmn_platform.work_task_texts" : `${tasks}`}
    WHERE ${isNarrow ? "" : "holder IS NULL AND "}group_id = ANY ($1::bytea[]) AND search_text LIKE ALL ($2::text[]) ORDER BY ${order.join(", ")} LIMIT $3`,
  values: [groups, words.map((word) => `%${word.replaceAll(/[\\%_]/gu, "\\$&")}%`), size],
});
export const claimedQuery = (size: number): PostgresqlQuery => ({
  text: `SELECT holder, process_instance_id, ${order.join(", ")} FROM ${tasks} WHERE holder IS NOT NULL ORDER BY holder, ${order.join(", ")} LIMIT $1`, values: [size],
});

type Decoded = ReturnType<typeof decodeSnapshotTask>;
const authorization = new TaskAuthorizationPolicy(operations);

/**
 * What a server makes of the rows: each is decoded as today, decided by the product's own rule and written as the answer. `kept` holds what was
 * decoded by the very texts that it was decoded from, so that it can be used again without ever being old.
 */
export function answer(person: Person, rows: readonly PageRow[], size: number, kept: Map<string, Decoded> | null): Readonly<{ json: string; hidden: number }> {
  const actors = new FakeActorResolver(person as ConstructorParameters<typeof FakeActorResolver>[0]);
  let hidden = 0;
  const shown: PublicWorkTask[] = [];
  for (const row of rows.slice(0, size)) {
    const key = kept === null ? "" : `${String(row.public_instance_json)}\n${String(row.task_json)}\n${String(row.structured_task_json)}`;
    let item = kept?.get(key);
    if (item === undefined) {
      item = decodeSnapshotTask(row as PostgresqlRow as Parameters<typeof decodeSnapshotTask>[0], decodePostgresqlRegistration(row));
      if (kept !== null) {
        if (kept.size >= 20_000) kept.clear();
        kept.set(key, item);
      }
    }
    const claim = row.claim_generation === null ? { claimGeneration: 0, claim: null }
      : { claimGeneration: Number(row.claim_generation), claim: row.actor_id === null ? null : { actorId: Buffer.from(row.actor_id as Uint8Array).toString(), generation: Number(row.claim_generation) } };
    const visible = projectVisibleSystemWorkTask({ ...item, storedClaim: claim }, actors, authorization);
    if (visible === null) hidden += 1;
    else shown.push(visible.publicTask);
  }
  return { json: JSON.stringify(decodeWorkTaskSnapshot({ tasks: shown })), hidden };
}

/** What became of the rows: `hidden` the person may not see, and the texts of the others that could not be used, which the product would then make from the task itself. */
export type Joined = Readonly<{ json: string; hidden: number; ofOtherForm: number; damaged: number }>;

const textOf = (bytes: unknown): string => Buffer.from(bytes as Uint8Array).toString();

/** What a server makes of the rows in the second form: it checks each stored text, decides by the columns that the checksum covers, adds the claim and joins the texts. */
export function joinStored(person: Person, rows: readonly PageRow[], size: number): Joined {
  const actor = new FakeActorResolver(person as ConstructorParameters<typeof FakeActorResolver>[0]).resolveActor();
  let [hidden, ofOtherForm, damaged] = [0, 0, 0];
  const shown: string[] = [];
  for (const row of rows.slice(0, size)) {
    const [group, namedPerson, text] = [textOf(row.group_id), row.named_person === null ? undefined : textOf(row.named_person), String(row.shown_json)];
    if (Number(row.shown_form) !== shownForm) { ofOtherForm += 1; continue; }
    const wanted = hash("sha256", [textOf(row.task_process_instance_id), textOf(row.element_id), String(row.activation), group, namedPerson ?? "", text].join("\n"), "buffer");
    if (!wanted.equals(row.shown_hash as Uint8Array)) { damaged += 1; continue; }
    const stored = row.claim_generation === null ? { claimGeneration: 0, claim: null }
      : { claimGeneration: Number(row.claim_generation), claim: row.actor_id === null ? null : { actorId: textOf(row.actor_id), generation: Number(row.claim_generation) } };
    const { claimGeneration, claim } = claimInForce(stored, namedPerson);
    const facts = { candidateGroupId: group === "" ? null : group, claimActorId: claim?.actorId ?? null, namedPersonId: namedPerson };
    const decision = authorization.decideTask(actor, facts);
    if (!isTaskVisible(decision)) { hidden += 1; continue; }
    const isLost = claim?.actorId === actor.id && !isTaskClaimable(authorization.decideTask(actor, { ...facts, claimActorId: null }));
    shown.push(`${text.slice(0, -1)},"claimGeneration":${String(claimGeneration)},"claim":${JSON.stringify(claim)},"claimableByCurrentActor":${String(isTaskClaimable(decision))}${isLost ? ',"lostByRelease":true' : ""}}`);
  }
  return { json: `{"tasks":[${shown.join(",")}]}`, hidden, ofOtherForm, damaged };
}

export async function readStoredPage(runtime: Pick<PostgresqlRuntime, "query">, person: Person, size: number, after: Cursor | null, countTo = 1_001): Promise<readonly PageRow[]> {
  return (await runtime.query<PageRow>(storedPageQuery(person, size, after, countTo))).rows;
}

export async function readPage(runtime: PostgresqlRuntime, person: Person, size: number, after: Cursor | null, countTo = 1_001): Promise<readonly PageRow[]> {
  return (await runtime.query<PageRow>(pageQuery(person, size, after, countTo))).rows;
}
