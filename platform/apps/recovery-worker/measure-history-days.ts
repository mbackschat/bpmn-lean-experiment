/** Only on a measuring branch: how late the other recovery families come while a Worker reads the files of many old versions. Called with the number of versions. */
import { monitorEventLoopDelay } from "node:perf_hooks";
import { setTimeout as pause } from "node:timers/promises";

import { DefinitionsRecoveryFamily, MissingHistoryDays, PostgresqlDefinitionsRecoveryCandidateSource } from "@bpmn-lean/platform-definitions";
import { createPostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { migratedDatabase } from "../../foundation/postgresql-runtime/test/support/migrated-database.ts";
import { workItem } from "../../foundation/audit/test/support/audit-repository-contract.ts";
import { decisionPlatform, profile } from "../../modules/definitions/test/support/decision-file-platform.ts";

const { createRecoveryWorker } = await import(new URL("./dist/composition.js", import.meta.url).href) as typeof import("./src/composition.ts");
const { readRecoveryWorkerConfig } = await import(new URL("./dist/config.js", import.meta.url).href) as typeof import("./src/config.ts");

const versions = Number(process.argv[2]);
const quietMs = Number(process.argv[3]);
const mostMs = Number(process.argv[4]);
const ofOneProcess = 50;
const tell = (text: string): void => { console.log(`READING ${String(versions)} versions: ${text}`); };
let missed = 0;
const bar = (name: string, isMet: boolean, text: string): void => { if (!isMet) missed += 1; tell(`${isMet ? "met" : "MISSED"} ${name}: ${text}`); };
const at = (sorted: readonly number[], share: number): number => sorted[Math.min(sorted.length - 1, Math.floor(sorted.length * share))] ?? Number.NaN;
const spread = (values: readonly number[]): string => {
  const sorted = values.toSorted((one, other) => one - other);
  return `${String(sorted.length)} values, half below ${at(sorted, 0.5).toFixed(0)} ms, 99 % below ${at(sorted, 0.99).toFixed(0)} ms, longest ${(sorted.at(-1) ?? Number.NaN).toFixed(0)} ms`;
};

/** A process of 30 user tasks in a row with its diagram, as a modeler writes one. Each version has a file of its own, as its number stands in it. */
const steps = Array.from({ length: 30 }, (_, index) => index + 1);
const xml = `<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:bpmndi="http://www.omg.org/spec/BPMN/20100524/DI" xmlns:dc="http://www.omg.org/spec/DD/20100524/DC" xmlns:di="http://www.omg.org/spec/DD/20100524/DI" xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="D" targetNamespace="urn:t">
<bpmn:process id="@P@" name="Version @N@" isExecutable="true" camunda:historyTimeToLive="P180D"><bpmn:startEvent id="S"/><bpmn:sequenceFlow id="F0" sourceRef="S" targetRef="T1"/>
${steps.map((step) => `<bpmn:userTask id="T${String(step)}" name="Step ${String(step)} of the work" camunda:candidateGroups="clerks"/>
<bpmn:sequenceFlow id="F${String(step)}" sourceRef="T${String(step)}" targetRef="${step === steps.length ? "E" : `T${String(step + 1)}`}"/>`).join("\n")}
<bpmn:endEvent id="E"/></bpmn:process>
<bpmndi:BPMNDiagram id="DI"><bpmndi:BPMNPlane id="DP" bpmnElement="@P@">
${steps.map((step) => `<bpmndi:BPMNShape id="DT${String(step)}" bpmnElement="T${String(step)}"><dc:Bounds x="${String(step * 150)}" y="100" width="100" height="80"/></bpmndi:BPMNShape>
<bpmndi:BPMNEdge id="DF${String(step)}" bpmnElement="F${String(step)}"><di:waypoint x="${String(step * 150 + 100)}" y="140"/><di:waypoint x="${String(step * 150 + 150)}" y="140"/></bpmndi:BPMNEdge>`).join("\n")}
</bpmndi:BPMNPlane></bpmndi:BPMNDiagram></bpmn:definitions>`;

const store = migratedDatabase(process.env["BPMN_TEST_POSTGRES_URL"]!, "history-days-beside");
await store.create();
await store.migrate();
/** Not the Worker's, whose time limits it keeps: it fills and looks. */
const own = createPostgresqlRuntime({
  connectionString: store.connectionString, applicationName: "measure", maxConnections: 4, connectionTimeoutMs: 5_000, idleTimeoutMs: 30_000, queryTimeoutMs: 600_000,
  statementTimeoutMs: 600_000, lockTimeoutMs: 60_000, idleInTransactionSessionTimeoutMs: 60_000,
});
const count = async (text: string): Promise<number> => Number((await own.query({ text })).rows[0]!["n"]);
const unread = async (): Promise<number> => await count("SELECT count(*)::int AS n FROM bpmn_platform.definition_history_days WHERE kind = 'notRead'");

const filledFrom = performance.now();
await own.query({ text: "INSERT INTO bpmn_platform.definition_version_heads (process_id, next_version) SELECT convert_to('P' || p, 'UTF8'), $2 FROM generate_series(1, $1::int) AS p",
  values: [Math.ceil(versions / ofOneProcess), ofOneProcess + 1] });
for (let from = 1; from <= versions; from += 1_000) {
  await own.query({
    text: `
      WITH file AS (
        SELECT convert_to('P' || ((n - 1) / $4 + 1), 'UTF8') AS process_id, (n - 1) % $4 + 1 AS version, convert_to(replace(replace($3, '@P@', 'P' || ((n - 1) / $4 + 1)), '@N@', n::text), 'UTF8') AS bytes
        FROM generate_series($1::int, $2::int) AS n
      ), kept AS (
        INSERT INTO bpmn_platform.exact_artifacts (sha256, byte_length, bytes) SELECT encode(sha256(bytes), 'hex'), octet_length(bytes), bytes FROM file
      ), stored AS (
        INSERT INTO bpmn_platform.definition_versions (process_id, version, source_kind, source_id, source_sha256, source_byte_length, source_declared_encoding, source_decoded_as, semantic_profile, start_capabilities_json)
        SELECT process_id, version, 'bpmnSource', convert_to('s', 'UTF8'), encode(sha256(bytes), 'hex'), octet_length(bytes), convert_to('UTF-8', 'UTF8'), 'UTF-8', convert_to($5, 'UTF8'), '{"messageStarts":[],"timerStarts":[]}' FROM file
      ), answered AS (
        INSERT INTO bpmn_platform.definition_engine_registrations (process_id, version, state) SELECT process_id, version, 'registered' FROM file
      )
      INSERT INTO bpmn_platform.definition_processes (process_id, version, declared_json, called_json, saved_order)
      SELECT process_id, version, '["' || convert_from(process_id, 'UTF8') || '"]', '[]', nextval('bpmn_platform.definition_saved_order') FROM file
    `,
    values: [from, Math.min(versions, from + 999), xml, ofOneProcess, profile.id],
  });
}
await own.query({ text: "VACUUM (ANALYZE) bpmn_platform.definition_versions" });
const filled = await count("SELECT count(*)::int AS n FROM bpmn_platform.definition_versions JOIN bpmn_platform.exact_artifacts ON sha256 = source_sha256");
bar("filled", filled === versions, `${String(filled)} versions with a file of ${String(Buffer.byteLength(xml))} bytes each, in ${((performance.now() - filledFrom) / 1_000).toFixed(0)} s`);

/** As a Worker asks it, with the Worker's time limit. */
const timed = async (work: () => Promise<unknown>): Promise<number> => { const from = performance.now(); await work(); return performance.now() - from; };
const rowsFailed: unknown[] = [];
const add = async (): Promise<number> => await timed(async () => { await new MissingHistoryDays({ runtime: store.runtime, now: () => 0, reportFailure: (error) => rowsFailed.push(error) }).addWhenDue(); });
const addedIn = await add();
const added = await unread();
const nothingIn = await add();
bar("rows added", rowsFailed.length === 0 && added === versions && addedIn <= 4_000, `${String(added)} missing rows in ${addedIn.toFixed(0)} ms, a limit of 5,000 ms ends it; ${String(rowsFailed.length)} failures`);
bar("look without a missing row", nothingIn <= 1_000, `${nothingIn.toFixed(0)} ms`);
await own.query({ text: "VACUUM (ANALYZE) bpmn_platform.definition_history_days" });
const candidates = new PostgresqlDefinitionsRecoveryCandidateSource(store.runtime);
const listed = [];
for (let round = 0; round < 20; round += 1) listed.push(await timed(async () => { await candidates.listCandidateKeys(DefinitionsRecoveryFamily.HistoryDays, 1_000); }));
bar("question of each round", at(listed.toSorted((one, other) => one - other), 0.5) <= 250, spread(listed));
await own.query({ text: "UPDATE bpmn_platform.definition_history_days SET read_again_at_epoch_ms = 9000000000000" });

const { engine } = decisionPlatform();
let asked = 0;
const gateway = { readDefinitionNotices: async (...of: Parameters<typeof engine.readDefinitionNotices>) => { asked += 1; return await engine.readDefinitionNotices(...of); } };
const silent: unknown = new Proxy(async () => { throw new Error("the engine is silent"); }, { get: (_, name) => name === "then" ? undefined : silent });
const answering = (of: object): unknown => new Proxy(of, { get: (target, name) => Reflect.get(target, name) ?? silent });
type Phase = Readonly<{ gaps: Map<string, number[]>; lates: number[]; failures: Map<string, number> }>;
const phaseOf = (): Phase => ({ gaps: new Map(), lates: [], failures: new Map() });
let phase = phaseOf();
const last = new Map<string, number>();
const worker = await createRecoveryWorker(readRecoveryWorkerConfig({
  PLATFORM_POSTGRESQL_RUNTIME_URL: store.connectionString, PLATFORM_RECOVERY_WORKER_ID: "history-days", PLATFORM_PROJECTION_REFRESH_AFTER_MS: "5000",
  PLATFORM_ENGINE_DEPLOYMENT_JSON: JSON.stringify({ profiles: {}, servedRequirements: { timers: true, messages: true, effects: true, userTasks: true, calls: true } }),
}), {
  createEngineRuntime: () => answering({ gateway: answering(gateway), close: async () => undefined }) as never, checkReadiness: async () => undefined,
  reportFailure: (family) => { phase.failures.set(family, (phase.failures.get(family) ?? 0) + 1); },
  report: ({ family }) => {
    const now = performance.now();
    const before = last.get(family);
    last.set(family, now);
    if (before === undefined) return;
    const gaps = phase.gaps.get(family);
    if (gaps === undefined) phase.gaps.set(family, [now - before]);
    else gaps.push(now - before);
  },
});
let ended: unknown = null;
worker.run().catch((error: unknown) => { ended = error; });

/** What a person does every half second: an entry of the action history, which the Worker copies into the second record. */
let [ordinal, isOver] = [0, false];
const waiting = new Map<number, number>();
const acting = (async () => {
  while (!isOver) {
    ordinal += 1;
    const { event } = workItem(ordinal);
    await own.transaction(async (session) => {
      await session.query({
        text: "INSERT INTO bpmn_platform.work_audit_outbox (ordinal, event_id, action_id, action_outcome, event_json, delivered, hosting_process_instance_id) VALUES ($1, $2, $3, $4, $5, false, $6)",
        values: [ordinal, Buffer.from(event.eventId), Buffer.from(event.action.actionId), event.action.outcome, JSON.stringify(event), Buffer.from(event.hostingProcessInstanceId)],
      });
      await session.query({ text: "UPDATE bpmn_platform.work_audit_source_head SET head = $1 WHERE singleton = true", values: [ordinal] });
    });
    waiting.set(ordinal, performance.now());
    await pause(500);
  }
})();
const looking = (async () => {
  while (!isOver) {
    const copied = await count("SELECT count(*)::int AS n FROM bpmn_platform.audit_work_events");
    const now = performance.now();
    for (const [number, since] of waiting) if (number <= copied) { phase.lates.push(now - since); waiting.delete(number); }
    await pause(25);
  }
})();
const loop = monitorEventLoopDelay({ resolution: 10 });
loop.enable();
const during = async (name: string, until: () => Promise<boolean>): Promise<Phase> => {
  phase = phaseOf();
  loop.reset();
  while (!await until()) { if (ended !== null) throw ended; await pause(1_000); }
  const done = phase;
  const now = performance.now();
  // What is still open counts too, or a family that stopped for good and an action that is never copied would look punctual.
  for (const [family, since] of last) done.gaps.set(family, [...done.gaps.get(family) ?? [], now - since]);
  for (const since of waiting.values()) if (now - since > 2_000) done.lates.push(now - since);
  const ownMs = (loop.max / 1e6).toFixed(0);
  tell(`${name}: an action stands in the second record after ${spread(done.lates)}; the thread was held for ${ownMs} ms at the longest; ${String(waiting.size)} actions still wait`);
  for (const [family, gaps] of [...done.gaps].toSorted(([one], [other]) => one < other ? -1 : 1)) tell(`${name}: from round to round of ${family} ${spread(gaps)}`);
  tell(`${name}: failures ${JSON.stringify(Object.fromEntries(done.failures))}`);
  return done;
};
const after = (ms: number) => { const from = performance.now(); return async () => performance.now() - from >= ms; };
try {
  const quiet = await during("before", after(quietMs));
  await own.query({ text: "UPDATE bpmn_platform.definition_history_days SET read_again_at_epoch_ms = 0 WHERE kind = 'notRead'" });
  const from = performance.now();
  const isLate = after(mostMs);
  let left = versions;
  let toldAt = from;
  const reading = await during("while reading", async () => {
    left = await unread();
    if (performance.now() - toldAt > 60_000) { toldAt = performance.now(); tell(`${String(left)} left after ${((toldAt - from) / 1_000).toFixed(0)} s`); }
    return left === 0 || await isLate();
  });
  const seconds = (performance.now() - from) / 1_000;
  const askedThen = asked;
  await during("afterwards", after(quietMs));
  const longest = (values: readonly number[]): number => values.reduce((most, value) => Math.max(most, value), 0);
  bar("all read", left === 0, `${String(versions - left)} files in ${seconds.toFixed(0)} s, ${((versions - left) / seconds).toFixed(1)} a second; bar: all within ${(mostMs / 1_000).toFixed(0)} s`);
  bar("each read once", askedThen === versions && asked === versions, `${String(askedThen)} questions to the engine, ${String(asked)} after the quiet minute`);
  bar("no failure of the family", !reading.failures.has("definitions.history-days"), String(reading.failures.get("definitions.history-days") ?? 0));
  bar("actions", reading.lates.length > 0 && at(reading.lates.toSorted((one, other) => one - other), 0.99) <= 2_000 && longest(reading.lates) <= 5_000, spread(reading.lates));
  const late = [...reading.gaps].filter(([family, gaps]) => family !== "definitions.history-days" && longest(gaps) > longest(quiet.gaps.get(family) ?? []) + 5_000).map(([family]) => family);
  bar("other families", reading.gaps.size === quiet.gaps.size && late.length === 0, late.length === 0 ? `${String(reading.gaps.size)} families, none comes more than 5 s later than before` : late.toString());
  const { rows: kinds } = await own.query({ text: "SELECT kind, days, count(*)::int AS n FROM bpmn_platform.definition_history_days GROUP BY kind, days ORDER BY kind" });
  bar("what was read", JSON.stringify(kinds) === JSON.stringify([{ kind: "days", days: 180, n: versions }]), JSON.stringify(kinds));
} finally {
  isOver = true;
  await Promise.allSettled([acting, looking]);
  await worker.close();
  await own.close();
  await store.drop();
}
tell(missed === 0 ? "all bars met" : `${String(missed)} bars MISSED`);
process.exitCode = missed === 0 ? 0 : 1;
