/**
 * The proof that no printed repair changes a sound record: small sound stores of which every record, and every pair of records, is damaged
 * in its name, its number or both, or gone altogether. The tables have the columns that the query reads and refuse nothing, so also
 * what a real one would refuse is tried.
 */
import assert from "node:assert/strict";

type Table = "definition_versions" | "definition_processes" | "definition_engine_registrations" | "definition_timer_starts" | "definition_schedules";
type Key = Readonly<{ name: string; version: number }>;
type Row = Key & Readonly<{ id: number; table: Table; content: Readonly<Record<string, string>> }>;
type Damage = Readonly<{ row: Row; kind: "name" | "number" | "both" | "gone"; to: Key | null }>;

export type SweptStore = Readonly<{
  /** Runs one statement in the words of PostgreSQL and returns its rows, or for a statement that has none how many it changed. */
  run(statement: string): Promise<Readonly<{ rows: readonly Readonly<Record<string, unknown>>[]; changed: number }>>;
  /** The delivered query. */
  query: string;
  /** The words for a stored name with these bytes. */
  name(hex: string): string;
}>;

const contentColumns: Readonly<Record<Table, readonly string[]>> = {
  definition_versions: ["start_capabilities_json", "source_sha256"], definition_processes: ["declared_json"], definition_engine_registrations: [],
  definition_timer_starts: ["start_event_id"], definition_schedules: ["source_sha256"],
};
const hex = (name: string): string => Buffer.from(name, "latin1").toString("hex");

type Stored = Readonly<{ name: string; version: number; declares?: readonly string[]; waits?: true; isOld?: true; timer?: "kept" | "replaced"; planned?: number }>;

/** Names that are one byte apart, a file with two processes, numbers with a gap, and processes with one version and with two. */
const soundStore: readonly Stored[] = [
  { name: "Score", version: 1, planned: 1 }, { name: "Check", version: 1, planned: 2 }, { name: "Check", version: 2, waits: true },
  { name: "Flow_1", version: 1, declares: ["Flow_1", "Flow_3"] }, { name: "Flow_2", version: 1, waits: true },
  { name: "Hour", version: 1, timer: "kept" }, { name: "Night", version: 1, timer: "kept" }, { name: "Night", version: 2, timer: "kept" },
  { name: "Gap", version: 1 }, { name: "Gap", version: 6, waits: true, planned: 1 },
];
/** The same kinds, with versions from before the platform kept what a file declares: in use, and with a timer that was replaced. */
const oldStore: readonly Stored[] = [
  { name: "Score", version: 1 }, { name: "Scorf", version: 1, isOld: true }, { name: "Check", version: 1, isOld: true }, { name: "Check", version: 2, waits: true },
  { name: "Night", version: 1, isOld: true, timer: "replaced" }, { name: "Night", version: 2, timer: "kept" }, { name: "Week", version: 1, isOld: true, timer: "replaced" },
  { name: "Weed", version: 1, timer: "kept" },
];
/** One of those that waits has no other record than its timer, so it looks like a damaged one, and nobody notices when it is gone. */
const waitingOldStore: readonly Stored[] = [
  { name: "Score", version: 1 }, { name: "Scorf", version: 1, isOld: true, waits: true }, { name: "Check", version: 1 }, { name: "Night", version: 1, isOld: true, timer: "replaced" },
  { name: "Night", version: 2, isOld: true, waits: true, timer: "kept" }, { name: "Week", version: 2, timer: "kept" },
];

export const sweptStores = [soundStore, oldStore, waitingOldStore] as const;
/** Of the single damages of each store in the sweep those that a repair mends, by table and kind. A smaller number takes a repair away from an operator. */
export const mendedAlone: readonly Readonly<Record<string, string>>[] = [
  { "definition_versions name": "9 of 20", "definition_processes name": "18 of 20", "definition_timer_starts name": "6 of 6", "definition_schedules name": "8 of 8", "definition_schedules number": "9 of 12" },
  { "definition_versions name": "4 of 16", "definition_processes name": "8 of 8", "definition_timer_starts name": "3 of 4" },
  {},
];

function rowsOf(stored: readonly Stored[]): readonly Row[] {
  const rows: Omit<Row, "id">[] = stored.flatMap(({ name, version, declares = [name], waits, isOld, timer, planned = 0 }) => {
    const file = `file of ${name} ${String(version)}`;
    const own = (table: Table, content: Row["content"] = {}) => ({ table, name, version, content });
    return [
      own("definition_versions", { start_capabilities_json: `{"timerStarts":[${timer ? '{"startEventId":"S"}' : ""}]}`, source_sha256: file }),
      ...isOld ? [] : [own("definition_processes", { declared_json: JSON.stringify(declares) })],
      ...waits ? [] : [own("definition_engine_registrations")],
      ...timer === "kept" ? [own("definition_timer_starts", { start_event_id: "S" })] : [],
      ...Array.from({ length: planned }, () => own("definition_schedules", { source_sha256: file })),
    ];
  });
  return rows.map((row, id) => ({ ...row, id }));
}

/** What damages make of `row`: a byte of no name, another letter at the end, a number below all, two that another version can have, both at once, or nothing. */
function damagesOf(row: Row): readonly Damage[] {
  const { name, version } = row;
  const [noName, otherName] = [`\u00ff${name.slice(1)}`, name.slice(0, -1) + String.fromCharCode(name.charCodeAt(name.length - 1) ^ 1)];
  const below = version - 0x80;
  return [
    { row, kind: "name", to: { name: noName, version } }, { row, kind: "name", to: { name: otherName, version } },
    ...[below, version ^ 1, version ^ 2].map((number): Damage => ({ row, kind: "number", to: { name, version: number } })),
    { row, kind: "both", to: { name: noName, version: below } }, { row, kind: "gone", to: null },
  ];
}

const label = ({ row: { table, name, version }, to }: Damage): string => `${table} ${name}/${String(version)} to ${to === null ? "nothing" : `${to.name}/${String(to.version)}`}`;

/**
 * Damages each record of `stored` alone and, with `everyPair`, each two, and runs what the query prints until it prints nothing. A record that
 * a repair changed must be what it was, and every other one as it stood. Returns how many of the single damages were mended, by table and kind, where any was.
 */
export async function sweepDamagedRecords(store: SweptStore, stored: readonly Stored[], everyPair: (index: number) => boolean): Promise<Readonly<Record<string, string>>> {
  const rows = rowsOf(stored);
  const tables = Object.keys(contentColumns) as Table[];
  for (const table of tables) await store.run(`DELETE FROM bpmn_platform.${table}`);
  for (const { table, id, name, version, content } of rows) {
    const values = contentColumns[table].map((column) => `, '${content[column]!}'`).reduce((all, one) => all + one, "");
    await store.run(`INSERT INTO bpmn_platform.${table} VALUES (${String(id)}, ${store.name(hex(name))}, ${String(version)}${values})`);
  }
  const everyKey = tables.map((table) => `SELECT id, encode(process_id, 'hex') AS stored, version FROM bpmn_platform.${table}`).reduce((all, one) => `${all} UNION ALL ${one}`);
  const look = async (): Promise<ReadonlyMap<number, string>> =>
    new Map((await store.run(everyKey)).rows.map(({ id, stored: name, version }) => [Number(id), `${String(name)}/${String(version)}`]));
  const keyOf = ({ name, version }: Key): string => `${hex(name)}/${String(version)}`;
  const sound = new Map(rows.map((row) => [row.id, keyOf(row)]));
  assert.deepEqual(await look(), sound);

  const isMended = async (damages: readonly Damage[]): Promise<boolean> => {
    const what = damages.map(label).reduce((all, one) => `${all}, ${one}`);
    await store.run("SAVEPOINT whole");
    const expected = new Map<number, string>(sound);
    for (const { row, to } of damages) {
      await store.run(to === null ? `DELETE FROM bpmn_platform.${row.table} WHERE id = ${String(row.id)}`
        : `UPDATE bpmn_platform.${row.table} SET process_id = ${store.name(hex(to.name))}, version = ${String(to.version)} WHERE id = ${String(row.id)}`);
      if (to === null) expected.delete(row.id); else expected.set(row.id, keyOf(to));
    }
    let repairs = 0;
    for (;; repairs += 1) {
      const found = (await store.run(store.query)).rows.filter(({ repair }) => repair !== null);
      if (found.length === 0) break;
      assert.ok(found.length === 1 && repairs < damages.length, `${what}: one repair in a look`);
      const { changed } = await store.run(String(found[0]!.repair));
      assert.equal(`UPDATE ${String(changed)}`, found[0]!.answer, what);
    }
    const after = repairs === 0 ? expected : await look();
    assert.deepEqual([...after.keys()].toSorted(), [...expected.keys()].toSorted(), what);
    for (const [id, key] of after) assert.ok(key === expected.get(id) || key === sound.get(id), `${what}: record ${String(id)} became ${key}`);
    await store.run("ROLLBACK TO SAVEPOINT whole");
    await store.run("RELEASE SAVEPOINT whole");
    return repairs > 0;
  };

  const singles = rows.flatMap(damagesOf);
  const mended = new Map<string, [number, number]>();
  for (const damage of singles) {
    const count = mended.get(`${damage.row.table} ${damage.kind}`) ?? [0, 0];
    mended.set(`${damage.row.table} ${damage.kind}`, [count[0] + Number(await isMended([damage])), count[1] + 1]);
  }
  assert.equal((await store.run(store.query)).rows.filter(({ repair }) => repair !== null).length, 0, "nothing is offered for what is sound");
  let index = 0;
  for (const [at, one] of singles.entries()) for (const other of singles.slice(at + 1)) {
    if (one.row !== other.row && everyPair(index++)) await isMended([one, other]);
  }
  return Object.fromEntries([...mended].filter(([, [some]]) => some > 0).map(([what, [some, all]]) => [what, `${String(some)} of ${String(all)}`]));
}

/** The tables of a swept store, in the words of PostgreSQL. */
export const sweptTables: readonly string[] = (Object.entries(contentColumns)).map(([table, columns]) =>
  `CREATE TABLE bpmn_platform.${table} (id integer, process_id bytea, version bigint${columns.map((column) => `, ${column} text`).reduce((all, one) => all + one, "")})`);
