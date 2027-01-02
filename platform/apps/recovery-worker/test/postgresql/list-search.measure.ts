/**
 * What a search in the lists of open tasks costs at 450,000 open, over the rows and over an index that holds the text (`.github/list-search.md` has the question, the parts and the bars).
 * usage: node list-search.measure.ts try|row|index <open> <seconds that the whole may take>. A result begins with READING, a verdict with BAR.
 */
import assert from "node:assert/strict";
import { fork } from "node:child_process";
import type { ChildProcess } from "node:child_process";
import { hash } from "node:crypto";
import { cpus } from "node:os";
import { setTimeout as pause } from "node:timers/promises";
import { fileURLToPath } from "node:url";

import { findTextMatcher, missingWords, storedFindWords } from "@bpmn-lean/platform-contracts";
import type { FoundTexts } from "@bpmn-lean/platform-contracts";
import { createPostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import type { PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { openTaskRows } from "@bpmn-lean/platform-work";

import { migratedDatabase } from "../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";
import { explain } from "../support/statement-plans.ts";
import type { PlanNode } from "../support/statement-plans.ts";
import { groupOf, readingOver } from "./list-pages.engine.ts";
import { inContainers, ProcessorUse, waitedOf } from "./list-pages.processors.ts";
import type { Use } from "./list-pages.processors.ts";
import type { WorkerMessage, WorkerReport, WorkerTask } from "./list-pages.worker.ts";
import { holdersSql, lacksKeysIndex, searchClaimed, searchInbox, tasks, textColumn, TextForm, textIndexes } from "./list-search.statements.ts";

const [kind, openText, secondsText] = process.argv.slice(2);
const open = Number(openText);
assert.ok(["try", "row", "index"].includes(kind!) && open >= 6_000 && open % 1_000 === 0);
const isTry = kind === "try";
const endsAt = Date.now() + Number(secondsText) * 1_000;
/** So many instances are read again and again beside the searches. Their tasks stand before all others of their priority. */
const moving = isTry ? 900 : 6_000;
const [readingsASecond, recoveryWorkers, lookEveryMs] = [80, 3, 5_000];
const [shownRows, countTo] = [101, 1_001];

const label = `${kind!} ${String(open)} open`;
const tell = (text: string) => { console.log(`READING ${label}: ${text}`); };
const bar = (name: string, holds: boolean, figures: string) => { console.log(`BAR ${label}${isTry ? " (too small to decide, shows that the trial works)" : ""}: ${name}: ${holds ? "HOLDS" : "FALLS"}: ${figures}`); };
const inMs = (times: readonly number[], share: number): number => times.toSorted((a, b) => a - b)[Math.min(times.length - 1, Math.floor(times.length * share))] ?? 0;
const shown = (times: readonly number[]): string => times.length === 0 ? "none"
  : `half under ${inMs(times, 0.5).toFixed(1)} ms, 95 % under ${inMs(times, 0.95).toFixed(1)} ms, 99 % under ${inMs(times, 0.99).toFixed(1)} ms, longest ${inMs(times, 1).toFixed(1)} ms (${String(times.length)})`;
/** Whether 99 of 100 are within `mostMs`. Of fewer than 100 all have to be. */
const isWithin = (times: readonly number[], mostMs: number): boolean => times.length > 0 && inMs(times, 0.99) <= mostMs;
const sum = (numbers: readonly number[]): number => numbers.reduce((all, one) => all + one, 0);

/** From here on a time of this computer may be that of waiting for a processor. */
const fullFrom = 0.7;
const busyOf = ({ share, steal }: Use): number => share + steal;
/** What a bar for times says of the computer. A fallen one stays fallen, but on a full computer it says nothing of the statement alone. */
const onComputer = (use: Use, holds: boolean): string => `; the processors were used to ${(100 * busyOf(use)).toFixed(0)} %${holds || busyOf(use) <= fullFrom ? "" : `. ON A FULL COMPUTER: this is the time of ${String(use.processors)} processors that had more to do, and not of the statement alone`}`;

const children = new Set<ChildProcess>();
/** What each child is for, by its number. */
const purposesOfChildren = new Map<number, string>([[process.pid, "the trial itself"]]);
const cutOff: string[] = [];
/** What makes a part say nothing. Any of it keeps the small trial from letting the large ones begin. */
const unexpected: string[] = [];
/** One part under its own limit of time. What it has told stands, and the next one goes on. */
async function part(name: string, limitMs: number, run: () => Promise<void>): Promise<boolean> {
  const limit = Math.min(limitMs, endsAt - Date.now() - 15_000);
  if (limit < 15_000) {
    cutOff.push(name);
    tell(`PART NOT MEASURED, ${name}: no time is left for it`);
    return false;
  }
  const began = Date.now();
  let timer: ReturnType<typeof setTimeout> | undefined;
  try {
    await Promise.race([run(), new Promise<never>((_, reject) => { timer = setTimeout(() => { reject(new Error(`cut off after ${(limit / 1_000).toFixed(0)} s`)); }, limit); })]);
    return true;
  } catch (error) {
    cutOff.push(name);
    tell(`PART NOT MEASURED, ${name}: ${String(error instanceof Error ? error.stack : error).slice(0, 900)}`);
    for (const child of children) child.kill("SIGKILL");
    return false;
  } finally {
    clearTimeout(timer);
    tell(`${name} took ${((Date.now() - began) / 1_000).toFixed(0)} s`);
  }
}

const target = migratedDatabase(process.env.BPMN_TEST_POSTGRES_URL!, "search");
const connect = (name: string, maxConnections: number, longestMs: number): PostgresqlRuntime => createPostgresqlRuntime({
  connectionString: target.connectionString, applicationName: name, maxConnections, connectionTimeoutMs: longestMs, idleTimeoutMs: 60_000, queryTimeoutMs: longestMs, statementTimeoutMs: longestMs,
  lockTimeoutMs: Math.min(longestMs, 5_000), idleInTransactionSessionTimeoutMs: 1_800_000,
});
const patient = connect("search-patient", 4, 900_000);
/** What the people ask through, with as many connections as a server of the product has. A search of more than 30 seconds is an error here, and one of more than 5 in the product. */
const asking = connect("search-people", 16, 30_000);
const product = connect("search-product", 16, 5_000);
const count = async (text: string): Promise<number> => Number((await patient.query({ text })).rows[0]?.count);

// ---- Who uses the processors

type Watch = Readonly<{ stop: (name: string, searches: () => readonly number[]) => Promise<Use> }>;
/** What PostgreSQL's processes for the searching people had and waited for until now, by their numbers on this computer. */
async function ofSearches(): Promise<ReadonlyMap<number, Readonly<{ ranMs: number; waitedMs: number }>>> {
  const { rows } = await patient.query({ text: "SELECT pid FROM pg_stat_activity WHERE application_name = 'search-people'" });
  const here = inContainers("postgres");
  return new Map(rows.flatMap(({ pid }) => {
    const number = here.get(Number(pid));
    const waited = number === undefined ? null : waitedOf(number);
    return waited === null ? [] : [[number!, waited] as const];
  }));
}
/** From now on until it is stopped. Many searches run at once, so what they waited for a processor is told of all of them together. */
async function watch(): Promise<Watch> {
  const before = await ofSearches();
  const use = new ProcessorUse(() => purposesOfChildren, async () => {
    const { rows } = await patient.query({ text: "SELECT pid, COALESCE(NULLIF(application_name, ''), backend_type) AS name FROM pg_stat_activity" });
    return new Map(rows.map(({ pid, name }) => [Number(pid), String(name).replace(/-\d+$/u, "")]));
  });
  return {
    stop: async (name, searches) => {
      const after = await ofSearches();
      const told = await use.stop();
      const busyOnes = told.programs.filter(([, used]) => used >= 0.005);
      tell(`${name}: of ${String(told.processors)} processors ${(100 * told.share).toFixed(0)} % were used, which is ${(told.share * told.processors).toFixed(2)}, and ${(100 * told.steal).toFixed(1)} % were taken from the computer; in parts of one processor: ${busyOnes.map(([program, used]) => `${program} ${used.toFixed(2)}`).toString()}`);
      const more = [...after].map(([pid, { ranMs, waitedMs }]) => ({ ranMs: ranMs - (before.get(pid)?.ranMs ?? 0), waitedMs: waitedMs - (before.get(pid)?.waitedMs ?? 0) }));
      tell(after.size === 0 ? `${name}: NOT KNOWN how long the searches waited for a processor`
        : `${name}: of the ${(sum(searches()) / 1_000).toFixed(1)} s that all searches took PostgreSQL had a processor for ${(sum(more.map(({ ranMs }) => ranMs)) / 1_000).toFixed(1)} s and waited for one for ${(sum(more.map(({ waitedMs }) => waitedMs)) / 1_000).toFixed(1)} s`);
      return told;
    },
  };
}

// ---- The tasks

/** Numbers by chance that are the same in every run. */
function chance(seed: number): () => number {
  let state = seed >>> 0;
  return () => {
    state = (state + 0x6D2B79F5) >>> 0;
    let mixed = Math.imul(state ^ (state >>> 15), state | 1);
    mixed ^= mixed + Math.imul(mixed ^ (mixed >>> 7), mixed | 61);
    return ((mixed ^ (mixed >>> 14)) >>> 0) / 4_294_967_296;
  };
}

/** The process, the name and the step of the task, the beginning of the business keys, and of how many of 450 tasks it is. */
const processes = [
  ["InvoicePayment", "Approve invoice payment", "ApproveInvoicePayment", "PAY", 100], ["OrderToCash", "Check delivery address", "CheckDeliveryAddress", "ORD", 60],
  ["CustomerOnboarding", "Verify identity documents", "VerifyIdentityDocuments", "CUS", 45], ["ClaimHandling", "Assess damage report", "AssessDamageReport", "CLM", 45],
  ["PurchaseRequest", "Approve purchase request", "ApprovePurchaseRequest", "PUR", 40], ["LoanApplication", "Review credit history", "ReviewCreditHistory", "LOA", 40],
  ["TravelExpenses", "Approve travel expenses", "ApproveTravelExpenses", "TRV", 30], ["ContractRenewal", "Sign renewed contract", "SignRenewedContract", "CON", 25],
  ["Refunds", "Prüfung der Rückzahlung", "PruefungRueckzahlung", "REF", 25], ["SupplierOnboarding", "Request tax certificate", "RequestTaxCertificate", "SUP", 20],
  ["EmployeeExit", "Collect company property", "CollectCompanyProperty", "EXT", 10], ["DataDeletion", "Confirm deletion of customer data", "ConfirmDeletion", "DEL", 10],
] as const;
const processOf = (number: number): typeof processes[number] => {
  let left = number;
  return processes.find(([, , , , many]) => (left -= many) < 0)!;
};
const digestOf = (text: string): string => hash("sha256", text, "hex");
const definitionOf = (processId: string) => ({
  processId, version: 3, source: { kind: "bpmnSource", id: `${processId}.bpmn`, sha256: digestOf(processId), byteLength: 18_432, declaredEncoding: "UTF-8", decodedAs: "UTF-8" },
  semanticProfile: "cib-seven-2.2.0", startCapabilities: { messageStarts: [], timerStarts: [] }, sourceOverlay: null,
});
const fields = ["amount", "customerName", "deliveryDate", "reason", "costCenter", "isUrgent", "reference", "comment"];
const formOf = (processId: string, elementId: string, worklistPriority: number) => ({
  catalogIdentity: { processId, version: 3, sourceSha256: digestOf(processId), semanticProfile: "cib-seven-2.2.0" },
  taskDefinition: {
    elementId, description: "Compare the entries with the documents that came with them, and say why where you refuse.", worklistPriority,
    form: {
      schemaVersion: 1, resolutionVariable: "decision",
      fields: fields.map((key) => ({ kind: "text", key, label: `The ${key} as the customer gave it`, helpText: "Look at the document if you are not sure.", requiredForActions: ["approve"], visibleForActions: ["approve", "refuse"], maxLength: 200 })),
      actions: [{ id: "approve", label: "Approve", value: "approved" }, { id: "refuse", label: "Refuse", value: "refused" }],
    },
  },
});

/** What is known of a stored task without the database: the texts that a search looks at, whether keys of it are missing there, and what people may look for. */
type Made = Readonly<{ id: string; elementId: string; group: string; isFree: boolean; holder: string | null; texts: FoundTexts; lacksKeys: boolean; key: string; name: string }>;
const ordinaryGroups = Array.from({ length: 21 }, (_, index) => `group-${String(index)}`);
const holders = 500;

function make(number: number): Readonly<{ made: Made; row: PostgresqlRow }> {
  const random = chance(number + 1);
  const below = (most: number): number => Math.floor(random() * most);
  const [processId, shortName, step, beginning] = processOf(below(450));
  // Names as models have them that say more than the verb, so that a text has about 300 bytes.
  const [plainName, elementId] = [`${shortName} of the regional office before the end of the month`, `${step}_BeforeTheEndOfTheMonth`];
  const share = below(30);
  // Ten tasks for a small group, whoever is in it, and a third of all for the largest one.
  const group = number % (open / 10) === 5 ? "group-rare" : ordinaryGroups[share < 10 ? 0 : share - 9]!;
  const isCalled = below(5) === 0;
  const isLong = number % 1_000 === 7;
  const lacksKeys = number % (open / 5) === 21;
  const hosting = `bpmn-platform-message-start-instance-sha256:${digestOf(`host ${String(number)}`)}`;
  const own = isCalled ? `bpmn-platform-called-instance-sha256:${digestOf(`own ${String(number)}`)}` : hosting;
  const ordinal = String(number).padStart(7, "0");
  const key = `${beginning}-2026-${ordinal}`;
  // Made of digests, so that PostgreSQL cannot make it shorter.
  const name = isLong ? `${plainName} ${Array.from({ length: 32 }, (_, index) => digestOf(`${ordinal} ${String(index)}`)).toString()}` : plainName;
  const [host, called] = [isCalled ? { processId: "CaseFile", businessKey: `CASE-${ordinal}` } : { processId, businessKey: key }, { processId, businessKey: key }];
  const keys = lacksKeys ? { shown: undefined, texts: [], isWhole: false }
    : { shown: { thisProcess: called, ...(isCalled ? { originalProcess: host } : {}) }, texts: isCalled ? [host.processId, host.businessKey, called.processId, called.businessKey] : [called.processId, called.businessKey], isWhole: true };
  const namedPerson = number % 50 === 11 ? `person-${String(below(holders))}` : undefined;
  const claimedBy = number % 10 === 3 ? `person-${String(below(holders))}` : undefined;
  const task = {
    id: { processInstanceId: own, elementId, activation: 1 }, name, state: "active", metadata: { assignment: { candidates: [{ kind: "group", id: group }] } },
    ...(namedPerson === undefined ? {} : { namedPerson }), ...(isCalled ? { calledProcess: { processId, version: 3, sourceSha256: digestOf(processId) } } : {}),
  };
  const [row] = openTaskRows([{
    registration: { instance: { processInstanceId: hosting, definition: definitionOf(isCalled ? "CaseFile" : processId) }, locator: "private", observation: "active" }, task,
    structuredTask: below(2) === 0 ? formOf(processId, elementId, [50, 50, 50, 70, 90][below(5)]!) : null, keys,
    claim: claimedBy === undefined ? undefined : { claim_generation: "1", actor_id: Buffer.from(claimedBy) },
  }] as unknown as Parameters<typeof openTaskRows>[0], 100_000 + number);
  const holder = claimedBy ?? namedPerson ?? null;
  return {
    made: { id: own, elementId, group, isFree: holder === null, holder, texts: [name, elementId, isCalled ? "CaseFile" : processId, processId, hosting, own, group, ...keys.texts], lacksKeys, key, name: plainName },
    row: { process_instance_id: Buffer.from(hosting), ...row! },
  };
}

/** Of each group some free tasks that people look for. */
const samples = new Map<string, Made[]>();
const allMade = new Map<string, Made>();
const counted = new Map<string, number>();
let freeOfOneProcess = 0;

async function fill(): Promise<void> {
  await target.createMigrated();
  // A statement gets one processor, as an installation with many people has none to spare for a second one. Every later connection begins with that.
  await patient.query({ text: `ALTER DATABASE "${new URL(target.connectionString).pathname.slice(1)}" SET max_parallel_workers_per_gather = 0` });
  assert.equal((await product.query({ text: "SHOW max_parallel_workers_per_gather" })).rows[0]!.max_parallel_workers_per_gather, "0");
  const portion = 1_000;
  const portions = Array.from({ length: open / portion }, (_, index) => index * portion);
  const note = (name: string) => { counted.set(name, (counted.get(name) ?? 0) + 1); };
  const types = new Map((await patient.query({
    text: "SELECT column_name::text AS name, data_type::text AS type FROM information_schema.columns WHERE table_schema = 'bpmn_platform' AND table_name = 'work_open_tasks' AND is_generated = 'NEVER'",
  })).rows.map(({ name, type }) => [String(name), String(type)]));
  for (let first = portions.shift(); first !== undefined; first = portions.shift()) {
    const all = Array.from({ length: portion }, (_, index) => make(first! + index));
    for (const { made } of all) {
      note(made.isFree ? `free ${made.group}` : "held");
      if (made.isFree && made.texts.includes("InvoicePayment")) freeOfOneProcess += 1;
      if (isTry) allMade.set(made.id, made);
      if (made.isFree && !made.lacksKeys && samples.get(made.group)?.length !== 400 && hash("sha256", made.id, "buffer")[0]! < (isTry ? 256 : 20)) samples.set(made.group, [...samples.get(made.group) ?? [], made]);
    }
    const columns = Object.keys(all[0]!.row);
    await patient.transaction(async (session) => {
      // Of these instances only the tasks are stored, which is all that a search reads.
      await session.query({ text: "SET LOCAL session_replication_role = replica" });
      await session.query({
        text: `INSERT INTO ${tasks} (${columns.toString()}) SELECT * FROM unnest(${columns.map((column, index) => `$${String(index + 1)}::${types.get(column)!}[]`).toString()})`,
        values: columns.map((column) => all.map(({ row }) => row[column])),
      });
    });
  }
  await patient.query({ text: lacksKeysIndex });
  const { lists, readOnce } = movingReading();
  const ids = [...movingIds];
  for (let first = 0; first < ids.length; first += 100) await lists.start(...ids.slice(first, first + 100));
  await Promise.all(Array.from({ length: 8 }, async () => { for (let id = ids.pop(); id !== undefined; id = ids.pop()) await readOnce(id); }));
  assert.deepEqual(lists.reported, []);
  await patient.query({ text: `VACUUM (ANALYZE) ${tasks}` });
  for (const id of movingIds) note(`free ${groupOf(id)}`);
  const { rows: stored } = await patient.query({ text: `SELECT CASE WHEN holder IS NULL THEN 'free ' || convert_from(group_id, 'UTF8') ELSE 'held' END AS name, count(*) AS count FROM ${tasks} GROUP BY 1` });
  assert.deepEqual(Object.fromEntries(stored.map(({ name, count: many }) => [String(name), Number(many)]).toSorted()), Object.fromEntries([...counted].toSorted()), "THE FILL IS WRONG, nothing was measured");
  // The statement under test itself finds all tasks of the small group and all of one process.
  const found = async (groups: readonly string[], find: string, most: number) => Number((await asking.query(searchInbox(TextForm.Row, searcher({ id: "nobody", groups }), storedFindWords(find), 1, most))).rows[0]!.tasks_found);
  assert.equal(await found(["group-rare"], "sha256", countTo), counted.get("free group-rare"), "THE FILL IS WRONG, nothing was measured: tasks of the small group");
  assert.equal(await found([...ordinaryGroups, "group-rare"], "InvoicePayment", 10_000_000), freeOfOneProcess, "THE FILL IS WRONG, nothing was measured: tasks of one process");
  const { rows: [sizes] } = await patient.query({
    text: `SELECT round(avg(octet_length(search_text))) AS text_bytes, count(*) FILTER (WHERE octet_length(search_text) >= 2000) AS long_texts, pg_size_pretty(pg_relation_size('${tasks}')) AS rows,
      pg_size_pretty(pg_table_size('${tasks}') - pg_relation_size('${tasks}')) AS beside_the_rows, pg_size_pretty(pg_relation_size('bpmn_platform.work_open_tasks_free_idx')) AS free, current_setting('shared_buffers') AS shared_buffers FROM ${tasks}`,
  });
  tell(`filled and counted by the program under test: ${String(open + moving)} tasks, ${String(counted.get("held"))} of them held, ${String(counted.get("free group-0"))} free ones in the largest group and ${String(freeOfOneProcess)} free ones of one process; ${JSON.stringify(sizes)}`);
}

// ---- The readings beside the searches

/** Named as the trial of the pages names them, so that each belongs to a group. */
const movingIds = Array.from({ length: moving }, (_, index) => `t${String(index % 30).padStart(2, "0")}-${String(Math.floor(index / 30))}`);
const steps = new Map<string, number>();
const movingReading = () => readingOver(product, (id) => [{ activation: steps.get(id) ?? 1, group: groupOf(id) }]);

type Load = Readonly<{ stop: () => Promise<void> }>;
/** The recovery Workers of the product store 80 readings a second, each of which replaces a task. */
async function startLoad(name: string): Promise<Load> {
  let [stored, isOver] = [0, false];
  const failures: string[] = [];
  const workers = await Promise.all(Array.from({ length: recoveryWorkers }, async (_, index) => {
    const worker = fork(fileURLToPath(new URL("list-pages.worker.ts", import.meta.url)), [JSON.stringify({ connectionString: target.connectionString, readsOnlyNamed: true, number: index + 1 } satisfies WorkerTask)]);
    children.add(worker);
    if (worker.pid !== undefined) purposesOfChildren.set(worker.pid, `recovery Worker ${String(index + 1)} with its engine stand-in`);
    const gone = new Promise<void>((resolve) => { worker.once("exit", () => { children.delete(worker); isOver = true; resolve(); }); });
    await new Promise<void>((resolve, reject) => {
      worker.on("message", (report: WorkerReport) => {
        stored += report.stored;
        failures.push(...report.failures);
        if (report.isReady === true) resolve();
      });
      void gone.then(() => { reject(new Error("a recovery Worker ended before it began")); });
    });
    return { worker, gone };
  }));
  const began = Date.now();
  const working = (async () => {
    for (let [tick, sent] = [1, 0]; !isOver; tick += 1) {
      const due = Math.floor((Date.now() - began) / 1_000 * readingsASecond);
      const places = Array.from({ length: due - sent }, (_, index) => (sent + index) * 7 % moving);
      // Each instance always by the same Worker, as only that one knows its step.
      for (const [index, { worker }] of workers.entries()) if (worker.connected) worker.send({ named: places.filter((place) => place % recoveryWorkers === index).map((place) => movingIds[place]!) } satisfies WorkerMessage);
      sent = due;
      await pause(Math.max(1, began + tick * 250 - Date.now()));
    }
  })();
  return {
    stop: async () => {
      const seconds = (Date.now() - began) / 1_000;
      isOver = true;
      await working;
      for (const { worker } of workers) if (worker.connected) worker.send({ stop: true } satisfies WorkerMessage);
      const timer = setTimeout(() => { for (const { worker } of workers) worker.kill("SIGKILL"); unexpected.push(`${name}: a recovery Worker did not stop by itself`); }, 20_000);
      await Promise.all(workers.map(async ({ gone }) => { await gone; }));
      clearTimeout(timer);
      tell(`${name}: ${(stored / seconds).toFixed(1)} readings a second were stored beside it`);
      if (stored < 0.9 * readingsASecond * seconds) unexpected.push(`${name}: THE WORK WAS NOT THERE, ${String(stored)} readings in ${seconds.toFixed(0)} s`);
      if (failures.length > stored / 100) unexpected.push(`${name}: ${String(failures.length)} failures of the recovery Workers, the first: ${failures[0]!}`);
    },
  };
}

// ---- The people and what they search for

type Person = Readonly<{ id: string; groups: readonly string[] }>;
/** Four of them are in 20 groups, eight in the largest and two others, and eight in three others. */
const people: readonly Person[] = Array.from({ length: 20 }, (_, index) => ({
  id: `person-${String(index)}`,
  groups: index < 4 ? ordinaryGroups.filter((_, group) => group !== index + 1) : index < 12 ? ["group-0", ordinaryGroups[index]!, ordinaryGroups[index + 5]!] : [1, 4, 8].map((more) => ordinaryGroups[index - 12 + more]!),
}));
const searcher = ({ id, groups }: Person) => ({ holder: Buffer.from(id), groups: groups.map((group) => Buffer.from(group)) });

const kinds = ["a whole key", "the last four digits of a key", "a whole instance ID", "a word that nobody has", "two words", "a word of many tasks", "the word of one process"] as const;
type Kind = typeof kinds[number];
/** How many of 20 people search for what. */
const mix: readonly Kind[] = [kinds[0], kinds[1], kinds[2], kinds[0], kinds[3], kinds[4], kinds[0], kinds[5], kinds[1], kinds[0], kinds[6], kinds[2], kinds[0], kinds[3], kinds[4], kinds[0], kinds[1], kinds[5], kinds[0], kinds[6]];
type Search = Readonly<{ kind: Kind; person: Person; find: string }>;
function searchOf(kind: Kind, person: Person, number: number): Search {
  const own = person.groups.flatMap((group) => samples.get(group) ?? []);
  const task = own[number * 37 % own.length]!;
  const find: Readonly<Record<Kind, string>> = {
    "a whole key": task.key, "the last four digits of a key": task.key.slice(-4), "a whole instance ID": task.id, "a word that nobody has": `ORD-2025-${String(number).padStart(7, "0")}`,
    "two words": `${task.name.split(" ")[0]!} ${task.key.slice(-4)}`, "a word of many tasks": ["approve", "Review", "check"][number % 3]!, "the word of one process": "InvoicePayment",
  };
  return { kind, person, find: find[kind] };
}
const mayFind = (kind: Kind, found: number): boolean => kind === "a word that nobody has" ? found === 0 : kind === "a whole key" || kind === "a whole instance ID" ? found === 1
  : kind === "the last four digits of a key" || kind === "two words" ? found >= 1 : found > (isTry ? 20 : 1_000);

type Asked = Readonly<{ kind: string; at: number; ms: number; found: number }>;
async function search(form: TextForm, { kind, person, find }: Search): Promise<Asked> {
  const began = performance.now();
  const { rows } = await asking.query(searchInbox(form, searcher(person), storedFindWords(find), shownRows, countTo));
  const ms = performance.now() - began;
  const found = Number(rows[0]!.tasks_found);
  const isShown = rows.length === Math.max(1, Math.min(found, shownRows));
  if (!mayFind(kind, found) || !isShown) unexpected.push(`${form}: ${kind}, ${JSON.stringify(find)} for ${person.id} found ${String(found)} and brought ${String(rows.length)} rows`);
  return { kind, at: Date.now(), ms, found };
}
const tellKinds = (name: string, all: readonly Asked[]): void => {
  for (const [kind, some = []] of Object.entries(Object.groupBy(all, (one) => one.kind))) tell(`${name}, ${kind}: ${shown(some.map(({ ms }) => ms))}, found ${shownFound(some.map(({ found }) => found))}`);
};
const shownFound = (found: readonly number[]): string => `${String(Math.min(...found))} to ${String(Math.max(...found))}`;

// ---- The parts

const planText = (node: PlanNode): string => `${node["Node Type"]}${node["Index Name"] === undefined ? "" : ` ${node["Index Name"]}`} ${String(node["Actual Rows"] * node["Actual Loops"])}${node.Plans === undefined ? "" : ` [${node.Plans.map(planText).join("; ")}]`}`;

async function quiet(form: TextForm, each: number): Promise<void> {
  const all: Asked[] = [];
  const watching = await watch();
  for (const [who, person] of [["three groups, the largest among them", people[4]!], ["20 groups", people[0]!]] as const) {
    const first = await search(form, searchOf("a whole key", person, 1));
    tell(`${form}, quiet, ${who}: the very first search ${first.ms.toFixed(1)} ms`);
    const own: Asked[] = [];
    for (let number = 0; number < each; number += 1) for (const kind of kinds) own.push(await search(form, searchOf(kind, person, number + 2)));
    tellKinds(`${form}, quiet, ${who}`, own);
    all.push(...own);
    const query = searchInbox(form, searcher(person), storedFindWords(searchOf("a whole key", person, 3).find), shownRows, countTo);
    const explained = await explain(asking, "ANALYZE, BUFFERS", query, "SELECT 1");
    tell(`${form}, quiet, ${who}: planned in ${explained["Planning Time"].toFixed(1)} ms and done in ${explained["Execution Time"].toFixed(1)}: ${planText(explained.Plan)}`);
  }
  const use = await watching.stop(`${form}, quiet`, () => all.map(({ ms }) => ms));
  const falling = Object.entries(Object.groupBy(all, ({ kind }) => kind)).filter(([, some = []]) => !isWithin(some.map(({ ms }) => ms), 300)).map(([kind]) => kind);
  bar(`l1, ${form}, quiet: each kind of search within 300 ms`, falling.length === 0, `${shown(all.map(({ ms }) => ms))}${falling.length === 0 ? "" : `; not within: ${falling.toString()}`}${onComputer(use, falling.length === 0)}`);
}

/** What decides how often an open page with a search may ask again. */
const mayBeEvery5Seconds: boolean[] = [];

/** 20 people have left a page with a search open, which asks again every 5 seconds, each at another moment. */
async function work(form: TextForm, seconds: number, holdsSnapshot: boolean): Promise<void> {
  const name = `${form}, ${holdsSnapshot ? "backup" : "work"}`;
  const load = await startLoad(name);
  let isOver = false;
  const holding = holdsSnapshot ? patient.transaction(async (session) => {
    await session.query({ text: "SET TRANSACTION ISOLATION LEVEL REPEATABLE READ" });
    await session.query({ text: "SELECT count(*) FROM bpmn_platform.instance_look" });
    while (!isOver) await pause(500);
  }) : Promise.resolve();
  holding.catch(() => undefined);
  const [watching, began] = [await watch(), Date.now()];
  const until = began + seconds * 1_000;
  const all: Asked[] = [];
  await Promise.all(people.map(async (person, index) => {
    const own = searchOf(mix[index]!, person, 11);
    for (let at = began + index * lookEveryMs / people.length; at < until; at = Math.max(at + lookEveryMs, Date.now())) {
      await pause(Math.max(0, at - Date.now()));
      all.push(await search(form, own));
    }
  }));
  const tookMs = Date.now() - began;
  const use = await watching.stop(name, () => all.map(({ ms }) => ms));
  isOver = true;
  await holding;
  await load.stop();
  tellKinds(name, all);
  if (all.length < 0.9 * seconds * 1_000 / lookEveryMs * people.length) tell(`${name}: only ${String(all.length)} searches, as the next one of a page waits for the one before it`);
  const judged = holdsSnapshot ? all.filter(({ at }) => at >= until - seconds * 250) : all;
  const holds = isWithin(judged.map(({ ms }) => ms), 300);
  bar(`${holdsSnapshot ? "l3" : "l2"}, ${name}${holdsSnapshot ? ", in the last quarter" : ""}: a search within 300 ms`, holds, `${shown(judged.map(({ ms }) => ms))}${onComputer(use, holds)}`);
  const share = sum(judged.map(({ ms }) => ms)) / (holdsSnapshot ? seconds * 250 : tookMs);
  tell(`${name}: ${(all.length / tookMs * 1_000).toFixed(1)} searches a second were under way for ${(100 * share).toFixed(0)} % of the time`);
  mayBeEvery5Seconds.push(holds, share <= 0.5);
}

/** All 20 press the key at the same moment, again and again. */
async function together(form: TextForm, rounds: number): Promise<void> {
  const load = await startLoad(`${form}, together`);
  const all: Asked[] = [];
  const watching = await watch();
  for (let round = 0; round < rounds; round += 1) {
    const at = Date.now();
    all.push(...await Promise.all(people.map(async (person, index) => await search(form, searchOf(mix[(index + round) % mix.length]!, person, 20 + round)))));
    await pause(Math.max(0, at + lookEveryMs - Date.now()));
  }
  const use = await watching.stop(`${form}, together`, () => all.map(({ ms }) => ms));
  await load.stop();
  tellKinds(`${form}, together`, all);
  const holds = isWithin(all.map(({ ms }) => ms), 1_000);
  bar(`l6, ${form}, together: each of 20 searches at the same moment within 1 s`, holds, `${shown(all.map(({ ms }) => ms))}${onComputer(use, holds)}`);
  mayBeEvery5Seconds.push(holds);
}

/** The whole names of the holders, compared in the server as it compares all texts, and then the statement. */
async function searchHeld(find: string): Promise<Readonly<{ rows: readonly PostgresqlRow[]; found: number }>> {
  const words = storedFindWords(find);
  const { rows: names } = await asking.query({ text: holdersSql });
  const { rows } = await asking.query(searchClaimed(words, words.map((word) => names.filter(({ holder }) => missingWords([word], [Buffer.from(holder as Uint8Array).toString()]).length === 0).map(({ holder_key: key }) => key)), shownRows, countTo));
  return { rows, found: Number(rows[0]!.tasks_found) };
}

async function claimed(form: TextForm, each: number): Promise<void> {
  const load = await startLoad(`${form}, claimed`);
  const all: Asked[] = [];
  const finds = { "the holder": (number: number) => `person-${String(number)}`, "a word that nobody has": (number: number) => `ORD-2025-${String(number)}`, "a word of many tasks": () => "approve", "a word and the holder": (number: number) => `approve person-${String(number)}` };
  const [watching, beganAt] = [await watch(), Date.now()];
  // So few searches end before the Workers come to their pace, so they go on for a while.
  for (let number = 0; number < each || Date.now() < beganAt + 15_000; number += 1) for (const [kind, findOf] of Object.entries(finds)) {
    const began = performance.now();
    const { found } = await searchHeld(findOf(number % each));
    all.push({ kind, at: Date.now(), ms: performance.now() - began, found });
    if (!isTry && (kind === "a word that nobody has" ? found !== 0 : found === 0)) unexpected.push(`${form}, claimed: ${findOf(number)} found ${String(found)}`);
  }
  const use = await watching.stop(`${form}, claimed`, () => all.map(({ ms }) => ms));
  await load.stop();
  tellKinds(`${form}, claimed`, all);
  const falling = Object.entries(Object.groupBy(all, ({ kind }) => kind)).filter(([, some = []]) => !isWithin(some.map(({ ms }) => ms), 300)).map(([kind]) => kind);
  bar(`l4, ${form}, claimed: each kind within 300 ms, the names of the holders among it`, falling.length === 0, `${shown(all.map(({ ms }) => ms))}${falling.length === 0 ? "" : `; not within: ${falling.toString()}`}${onComputer(use, falling.length === 0)}`);
}

/** The mean time of a reading of the product that replaces a task, from its question to the end of its transaction. */
async function readingTime(rounds: number): Promise<number> {
  const { lists, readOnce } = movingReading();
  const times: number[] = [];
  // The Workers of the parts before have read on since, and an engine never has fewer steps than somebody read.
  const { rows: heads } = await patient.query({ text: "SELECT convert_from(process_instance_id, 'UTF8') AS id, head_revision AS head FROM bpmn_platform.operate_execution_publications" });
  for (const { id, head } of heads) steps.set(String(id), Number(head));
  for (let round = 0; round <= rounds; round += 1) {
    for (const id of movingIds.slice(0, 300)) {
      steps.set(id, (steps.get(id) ?? 1) + 1);
      lists.engine.stepsMade(id, steps.get(id)!);
      const began = performance.now();
      await readOnce(id);
      // The first round warms up.
      if (round > 0) times.push(performance.now() - began);
    }
  }
  for (const failure of lists.reported) unexpected.push(`writing: ${String(failure)}`);
  tell(`writing: a reading that replaces a task ${shown(times)}, ${(sum(times) / times.length).toFixed(2)} ms on average`);
  return sum(times) / times.length;
}

/** What the statements find beside what the product's own search finds over the same texts: the tasks, their order, their number, and whether keys are missing. */
async function same(form: TextForm): Promise<void> {
  const text = (value: unknown): string => Buffer.from(value as Uint8Array).toString();
  const { rows } = await patient.query({ text: `SELECT group_id, holder, is_named, rank, stands_back, place, task_process_instance_id, element_id, activation, search_text, lacks_keys FROM ${tasks}` });
  const all = rows.map((row) => {
    const id = text(row.task_process_instance_id);
    return { id, elementId: text(row.element_id), activation: Number(row.activation), group: text(row.group_id), holder: row.holder === null ? null : text(row.holder), isNamed: row.is_named === true, lacksKeys: row.lacks_keys === true,
      rank: Number(row.rank), standsBack: Number(row.stands_back), place: Number(row.place), texts: allMade.get(id)?.texts ?? String(row.search_text).split("\n") };
  });
  type Stored = typeof all[number];
  const byText = (left: string, right: string): number => Buffer.compare(Buffer.from(left), Buffer.from(right));
  const inOrder = (left: Stored, right: Stored): number => left.rank - right.rank || left.standsBack - right.standsBack || left.place - right.place || byText(left.id, right.id) || byText(left.elementId, right.elementId) || left.activation - right.activation;
  const nameOf = (id: string, elementId: string, activation: number): string => JSON.stringify([id, elementId, activation]);
  const sample = [...samples.values()].flatMap((some) => some.slice(0, 2));
  const long = [...allMade.values()].filter(({ isFree, texts }) => isFree && String(texts[0]).length > 2_000);
  const finds = [
    ...sample.slice(0, 12).flatMap(({ key, id, name }) => [key, key.slice(-4), key.toLowerCase(), id, `${key.slice(-3)} ${name.slice(0, 4).toUpperCase()}`]), ...long.slice(0, 3).flatMap(({ key, texts }) => [key, String(texts[0]).slice(-50)]),
    "approve", "APPROVE payment", "a", "%", "_", "\\", "'", "sha256:0", "prüfung", "PRÜFUNG", "pru\u0308fung", "ß", "group-1", "group-rare", "InvoicePayment", "casefile", "CASE-000", "person-3", "person-3 approve", "review", "nobody-has-this", "\u0000", "a e i o u",
  ];
  const compare = (name: string, expected: readonly Stored[], lacks: boolean, got: readonly PostgresqlRow[]): void => {
    const own = got.filter(({ place }) => place !== null).map((row) => nameOf(text(row.task_process_instance_id), text(row.element_id), Number(row.activation)));
    assert.deepEqual([own, Number(got[0]!.tasks_found), got[0]!.lacks_keys], [expected.slice(0, shownRows).map(({ id, elementId, activation }) => nameOf(id, elementId, activation)), Math.min(expected.length, countTo), lacks], `${form}, ${name}`);
  };
  let [searches, withMatches] = [0, 0];
  for (const find of finds) {
    const matches = findTextMatcher(find);
    for (const person of [people[0]!, people[1]!, people[4]!, people[5]!, people[12]!, { id: "person-3", groups: ["group-rare"] }, { id: "person-7", groups: [] }]) {
      const visible = all.filter(({ group, holder, isNamed }) => holder === null ? person.groups.includes(group) : holder === person.id && (isNamed || person.groups.includes(group)));
      const expected = visible.filter(({ texts }) => matches(texts)).toSorted((left, right) => Number(left.holder === null) - Number(right.holder === null) || inOrder(left, right));
      const { rows: got } = await asking.query(searchInbox(form, searcher(person), storedFindWords(find), shownRows, countTo));
      compare(`${JSON.stringify(find)} for ${person.id}`, expected, visible.some(({ lacksKeys, texts }) => lacksKeys && !matches(texts)), got);
      [searches, withMatches] = [searches + 1, withMatches + Number(expected.length > 0)];
    }
    const held = all.filter(({ holder }) => holder !== null);
    const isFound = ({ texts, holder }: Stored): boolean => matches([...texts, holder]);
    compare(`${JSON.stringify(find)} among the claimed tasks`, held.filter(isFound).toSorted((left, right) => byText(left.holder!, right.holder!) || inOrder(left, right)), held.some((one) => one.lacksKeys && !isFound(one)), (await searchHeld(find)).rows);
    searches += 1;
  }
  assert.ok(withMatches > searches / 4, "most of the searches found nothing");
  tell(`${form}: ${String(searches)} searches, ${String(withMatches)} of the inbox with matches, found the same tasks in the same order and number as the product's search over the same texts`);
}

// ---- The course of the trial

async function measure(form: TextForm): Promise<void> {
  const minute = 60_000;
  if (isTry) await part(`${form}, same`, 4 * minute, async () => { await same(form); });
  await part(`${form}, quiet`, 10 * minute, async () => { await quiet(form, isTry ? 5 : 50); });
  await part(`${form}, work`, 5 * minute, async () => { await work(form, isTry ? 20 : 180, false); });
  await part(`${form}, together`, 3 * minute, async () => { await together(form, isTry ? 3 : 12); });
  await part(`${form}, backup`, 11 * minute, async () => { await work(form, isTry ? 20 : 480, true); });
  await part(`${form}, claimed`, 4 * minute, async () => { await claimed(form, isTry ? 5 : 50); });
  const isAll = mayBeEvery5Seconds.length === 5 && mayBeEvery5Seconds.every((one) => one);
  bar(`r5, ${form}: cheap enough to ask again every 5 seconds`, isAll, `l2, l3 and l6 and at most half of a processor in both: ${mayBeEvery5Seconds.toString()}`);
  mayBeEvery5Seconds.length = 0;
}

try {
  tell(`${String(cpus().length)} processors, ${cpus()[0]?.model ?? "unknown"}`);
  if (await part("the fill", 15 * 60_000, fill)) {
    if (kind !== "index") await measure(TextForm.Row);
    if (kind !== "row") {
      let before = 0;
      const isReady = await part("writing and the index", 12 * 60_000, async () => {
        const rounds = isTry ? 1 : 4;
        before = await readingTime(rounds);
        await patient.query({ text: textColumn });
        for (const index of textIndexes) await patient.query({ text: index });
        await patient.query({ text: `VACUUM (ANALYZE) ${tasks}` });
        const after = await readingTime(rounds);
        const { rows: [sizes] } = await patient.query({ text: "SELECT pg_size_pretty(pg_relation_size('bpmn_platform.work_open_tasks_text_idx')) AS text_index, pg_size_pretty(pg_relation_size('bpmn_platform.work_open_tasks_long_text_idx')) AS long_texts" });
        tell(`the index has ${JSON.stringify(sizes)}`);
        bar("l5, index, writing: a reading takes at most 1.25 times as long as without the index", after <= 1.25 * before, `${before.toFixed(2)} ms without it and ${after.toFixed(2)} with it, ${(after / before).toFixed(2)} times`);
        await patient.query({ text: `VACUUM (ANALYZE) ${tasks}` });
      });
      if (isReady) await measure(TextForm.Index);
    }
  }
  for (const one of unexpected.slice(0, 40)) tell(`UNEXPECTED: ${one}`);
  tell(`measured to its end; cut off or failed: ${cutOff.length === 0 ? "nothing" : cutOff.toString()}; unexpected: ${String(unexpected.length)}`);
  if (cutOff.length > 0 || unexpected.length > 0) process.exitCode = 1;
} finally {
  for (const child of children) child.kill("SIGKILL");
  await Promise.allSettled([patient.close(), asking.close(), product.close()]);
  await target.drop();
}
// A connection that a part left open would keep the process.
process.exit();
