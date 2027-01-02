/** What makes an instance due to be read, judged by a statement that walks all open instances and knows no index, for SQLite and for the real database. */
import assert from "node:assert/strict";

import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { platformSchemaEpoch } from "@bpmn-lean/platform-postgresql-runtime";
import { dueReadingsSql } from "@bpmn-lean/platform-recovery-runtime";

import { processPublication } from "../../../../modules/operate/test/support/process-instance-repository-contract.ts";
import { completeReview, openLists, operateOn, readingFamily, retryOf } from "./open-lists.ts";
import type { EngineState, OpenLists, Outcome } from "./open-lists.ts";

/** Since when Temporal shows an older state than it did. */
type PutBack = (sinceEpochMs: number) => Promise<void>;
type Exercise = (runtime: PostgresqlRuntime, putBack: PutBack) => Promise<void>;

const second = 1_000;

/**
 * The open instances that are to be read at `now`, as the rules say it of one instance after the other: each open instance is looked at, with its
 * reading, its registrations and every action on it. This is the judge, so nothing of `dueReadingsSql` may be used here.
 */
function judgedSql(now: string): string {
  const open = "observation IN ('active', 'indeterminate')";
  const withoutPart = (registrations: string, parts: string) => `EXISTS (
    SELECT 1 FROM bpmn_platform.${registrations} AS process WHERE process.process_instance_id = open.process_instance_id AND process.${open}
      AND NOT EXISTS (SELECT 1 FROM bpmn_platform.${parts} AS part WHERE part.process_instance_id = open.process_instance_id)
  )`;
  const changedSince = (source: string, head: string) => `EXISTS (
    SELECT 1 FROM bpmn_platform.possible_instance_changes AS later
    WHERE later.source = '${source}' AND later.hosting_process_instance_id = open.process_instance_id AND later.ordinal > reading.${head}
  )`;
  return `
    SELECT open.process_instance_id AS candidate_key
    FROM (
      SELECT process_instance_id FROM bpmn_platform.operate_process_instances WHERE ${open}
      UNION SELECT process_instance_id FROM bpmn_platform.work_processes WHERE ${open}
    ) AS open
    LEFT JOIN bpmn_platform.instance_readings AS reading ON reading.process_instance_id = open.process_instance_id
    WHERE reading.read_at_epoch_ms IS NULL
      OR (reading.incomplete_readings > 0 AND (
        reading.complete_again_at_epoch_ms IS NULL OR reading.complete_again_at_epoch_ms <= ${now} OR reading.complete_again_at_epoch_ms > ${now} + 300000
      ))
      OR ((reading.listed_mark = reading.read_mark) IS NOT TRUE AND (
        reading.listed_mark IS DISTINCT FROM reading.answered_mark OR reading.read_again_at_epoch_ms <= ${now} OR reading.read_again_at_epoch_ms > ${now} + 300000
      ))
      OR ${withoutPart("operate_process_instances", "operate_instance_readings")}
      OR ${withoutPart("work_processes", "work_instance_readings")}
      OR reading.look_again_at_epoch_ms <= ${now}
      OR reading.schema_epoch <> ${String(platformSchemaEpoch)}
      OR reading.read_at_epoch_ms > ${now} + 1000
      OR reading.read_at_epoch_ms < (SELECT older_since_epoch_ms FROM bpmn_platform.operate_engine_population WHERE older_since_epoch_ms <= ${now} + 1000)
      OR reading.read_at_epoch_ms < (SELECT put_back_at_epoch_ms FROM bpmn_platform.instance_look WHERE put_back_at_epoch_ms <= ${now} + 1000)
      OR ${changedSince("work", "work_action_head")}
      OR ${changedSince("operate", "operate_action_head")}
  `;
}

const namesOf = async (runtime: PostgresqlRuntime, text: string): Promise<readonly string[]> =>
  (await runtime.query({ text })).rows.map(({ candidate_key: key }) => Buffer.from(key as Uint8Array).toString()).toSorted();

/** Which instances are due now and after each of the pauses. The judge has to say the same each time. */
async function judgedDue(runtime: PostgresqlRuntime, told: () => string = () => ""): Promise<readonly string[]> {
  const { rows: [clock] } = await runtime.query({ text: "SELECT floor(extract(epoch FROM statement_timestamp()) * 1000)::bigint AS now_epoch_ms" });
  const nowEpochMs = Number(clock?.now_epoch_ms);
  let dueNow: readonly string[] | undefined;
  for (const later of [0, 2 * second, 10 * second, 70 * second, 700 * second]) {
    const now = `${String(nowEpochMs + later)}::bigint`;
    const due = await namesOf(runtime, `${dueReadingsSql("news", now)} UNION ${dueReadingsSql("again", now)}`);
    assert.deepEqual(due, await namesOf(runtime, judgedSql(now)), `${told()}, ${String(later / second)} s later`);
    dueNow ??= due;
  }
  return dueNow!;
}

/** Two instances that were read, and nothing is due of either. */
async function atRest(runtime: PostgresqlRuntime): Promise<OpenLists> {
  const p = openLists(runtime);
  await p.start("a", "b");
  await p.turn();
  await p.look();
  await p.turn();
  assert.deepEqual(await judgedDue(runtime), []);
  return p;
}

const retry = async (runtime: PostgresqlRuntime, id: string, generation: number, outcome: Outcome): Promise<void> => {
  const action = retryOf(id);
  const incidentId = { ...action.incident.id, generation };
  await operateOn(runtime, { ...action, actionId: `retry-${id}-${String(generation)}`, incident: { ...action.incident, id: incidentId }, interaction: { kind: "retryIncident", incidentId } }, outcome);
};

/** Audit events of other instances, which make the number of the newest event grow by `count`. */
async function laterEvents(runtime: PostgresqlRuntime, count: number): Promise<void> {
  const head = "(SELECT head FROM bpmn_platform.work_audit_source_head)";
  const text = (prefix: string) => `convert_to('${prefix}-' || CAST(${head} + number AS text), 'UTF8')`;
  await runtime.query({
    text: `
      WITH RECURSIVE numbers (number) AS (SELECT 1 UNION ALL SELECT number + 1 FROM numbers WHERE number < ${String(count)})
      INSERT INTO bpmn_platform.work_audit_outbox (ordinal, event_id, action_id, action_outcome, event_json, delivered, hosting_process_instance_id)
      SELECT ${head} + number, ${text("event")}, ${text("action")}, 'committed', '{}', true, ${text("other")} FROM numbers
    `,
  });
  await runtime.query({ text: `UPDATE bpmn_platform.work_audit_source_head SET head = head + ${String(count)}` });
}

/** Each reason of the table "Readings of the open instances" for which an instance is read anew, and what brings "a" and nobody else into it. */
const reasons: Readonly<Record<string, (p: OpenLists, runtime: PostgresqlRuntime, putBack: PutBack) => Promise<void>>> = {
  "the list shows another mark than was read": async (p) => {
    p.engine.step("a");
    await p.look();
  },
  "a whole look at the list does not find it": async (p) => {
    p.engine.states.set("a", "closed");
    await p.look();
  },
  "the engine committed an action for it": async (_, runtime) => { await completeReview(runtime, "a", "committed"); },
  "nobody knows whether the engine took an action on it": async (_, runtime) => { await retry(runtime, "a", 1, "indeterminate"); },
  "nobody knows whether the engine took an action on it, 9,000 events ago": async (_, runtime) => {
    await completeReview(runtime, "a", "indeterminate");
    await laterEvents(runtime, 9_000);
  },
  "an Activity of it was under way 20 seconds ago": async (p) => {
    p.engine.activities = true;
    p.engine.step("a");
    await p.look();
    await p.turn();
    await p.pass(21 * second);
  },
  "its engine named a time": async (p) => {
    p.engine.lookAgainInMs = 1;
    p.engine.step("a");
    await p.look();
    await p.turn();
    await p.pass(61 * second);
  },
  "a part of its answer could not be used a second ago": async (p) => {
    p.engine.states.set("a", "unreadable");
    p.engine.step("a");
    await p.look();
    await p.turn();
    await p.pass(1_001);
  },
  "the list has not caught up with its reading for 5 seconds": async (p, runtime) => {
    p.engine.isBehind = true;
    p.engine.step("a");
    await completeReview(runtime, "a", "committed");
    await p.turn();
    assert.deepEqual(await judgedDue(runtime), []);
    await p.pass(5_001);
  },
  "another release read it": async (_, runtime) => {
    await runtime.query({ text: "UPDATE bpmn_platform.instance_readings SET schema_epoch = schema_epoch - 1 WHERE process_instance_id = $1", values: [Buffer.from("a")] });
  },
  "a newer release read it": async (_, runtime) => {
    await runtime.query({ text: "UPDATE bpmn_platform.instance_readings SET schema_epoch = schema_epoch + 1 WHERE process_instance_id = $1", values: [Buffer.from("a")] });
  },
  "Temporal was restored from a backup after it was read": async (p, runtime, putBack) => {
    await putBack(Date.now() - 60 * second);
    await runtime.query({ text: "UPDATE bpmn_platform.instance_readings SET read_at_epoch_ms = read_at_epoch_ms - 120000 WHERE process_instance_id = $1", values: [Buffer.from("a")] });
    assert.deepEqual(await judgedDue(runtime), ["a"]);
    await p.pass(20 * second);
    await p.look();
    await runtime.query({ text: "DELETE FROM bpmn_platform.operate_engine_population" });
  },
  "the clock of the database was put back after it was read": async (_, runtime) => {
    await runtime.query({ text: "UPDATE bpmn_platform.instance_readings SET read_at_epoch_ms = read_at_epoch_ms + 3600000 WHERE process_instance_id = $1", values: [Buffer.from("a")] });
  },
  "an attempt at it ended with its Worker": async (p) => { await p.prepare(Buffer.from("a"), 10_000, true); },
};

export const dueReadingsContract: Readonly<Record<string, Exercise>> = {
  ...Object.fromEntries(Object.entries(reasons).map(([name, bring]): [string, Exercise] => [`an instance is due alone: ${name}`, async (runtime, putBack) => {
    await bring(await atRest(runtime), runtime, putBack);
    assert.deepEqual(await judgedDue(runtime), ["a"]);
  }])),

  "an instance is due until an answer about it was stored, and nothing but an answer ends that": async (runtime) => {
    const p = openLists(runtime);
    await p.start("silent");
    for (let attempts = 0; attempts < 3; attempts += 1) {
      assert.deepEqual(await judgedDue(runtime), ["silent"], String(attempts));
      await p.turn();
    }
    p.engine.states.set("silent", "running");
    await p.turn();
    await p.look();
    assert.deepEqual(await judgedDue(runtime), []);
  },

  "an instance with an attempt is in no list of what is due, and is told as one without an answer once its pause or the lease of its Worker is over": async (runtime) => {
    const p = openLists(runtime);
    const open = ["overdue", "left", "waiting", "underWay", "untried", "failed", "waitingBefore", "leftBefore", "untriedBefore"];
    await p.start(...open, "again", "waitingAgain", "ended");
    await p.turn();
    await p.look();
    p.engine.states.set("ended", "closed");
    await p.store(await p.prepare(Buffer.from("ended")));
    for (const id of open) await retry(runtime, id, 1, "committed");
    await runtime.query({ text: "UPDATE bpmn_platform.instance_readings SET schema_epoch = schema_epoch - 1 WHERE process_instance_id IN (convert_to('again', 'UTF8'), convert_to('waitingAgain', 'UTF8'))" });
    // The last time was written before the clock of the database was put back by an hour.
    const [over, ahead, before] = ["statement_timestamp()", "statement_timestamp() + interval '60000 milliseconds'", "statement_timestamp() + interval '3600000 milliseconds'"];
    const lease = async (id: string, state: "ready" | "leased" | "failed", until: string, attempts: number): Promise<void> => {
      const held = { ready: `NULL, NULL, ${until}, NULL, NULL, NULL`, leased: `'00000000-0000-4000-8000-000000000001', convert_to('w', 'UTF8'), NULL, ${until}, NULL, NULL`, failed: "NULL, NULL, NULL, NULL, 'code', 'evidence'" }[state];
      await runtime.query({
        text: `INSERT INTO bpmn_platform.recovery_leases (family, item_key, state, attempt_count, lease_token, worker_id, next_attempt_at, lease_expires_at, failure_code, failure_evidence)
          VALUES ('${readingFamily}', convert_to('${id}', 'UTF8'), '${state}', ${String(attempts)}, ${held})`,
      });
    };
    await lease("overdue", "ready", over, 3);
    await lease("left", "leased", over, 1);
    await lease("waiting", "ready", ahead, 1);
    await lease("waitingAgain", "ready", ahead, 1);
    await lease("underWay", "leased", ahead, 1);
    await lease("untried", "ready", over, 0);
    await lease("failed", "failed", over, 1);
    await lease("ended", "ready", over, 1);
    await lease("waitingBefore", "ready", before, 1);
    await lease("leftBefore", "leased", before, 1);
    await lease("untriedBefore", "ready", before, 0);
    const idsOf = (keys: readonly Uint8Array[]) => keys.map((key) => Buffer.from(key).toString()).toSorted();
    assert.deepEqual(
      [idsOf(await p.reading.listDue("news")), idsOf(await p.reading.listDue("again")), idsOf(await p.reading.listUnsettled())],
      [["untried", "untriedBefore"], ["again"], ["left", "leftBefore", "overdue", "waitingBefore"]],
    );
    assert.deepEqual(idsOf((await p.reading.listUnsettled()).slice(0, 2)), ["leftBefore", "waitingBefore"], "what waited before the clock was put back has waited longest");
  },

  "after an action that changed nothing in the instance it is not due": async (runtime) => {
    await atRest(runtime);
    await retry(runtime, "a", 1, "rejected");
    await completeReview(runtime, "b", "rejected");
    assert.deepEqual(await judgedDue(runtime), []);
  },

  "one reading settles all the actions that it knew, and none that came while the engine was asked": async (runtime) => {
    const p = await atRest(runtime);
    await retry(runtime, "a", 1, "indeterminate");
    await retry(runtime, "b", 1, "indeterminate");
    const reading = await p.prepare(Buffer.from("a"));
    await retry(runtime, "a", 2, "indeterminate");
    await p.store(reading);
    assert.deepEqual(await judgedDue(runtime), ["a", "b"]);
    await p.turn();
    assert.deepEqual(await judgedDue(runtime), []);
  },

  ...Object.fromEntries((["operate", "work"] as const).map((first): [string, Exercise] => [
    `a registration that comes while the first one of its instance is read has it read again, whoever writes last: ${first} first`,
    async (runtime) => {
      const p = openLists(runtime);
      const register = {
        operate: async () => { await p.operate.recordConfirmed(processPublication("a")); },
        work: async () => { await p.work.recordConfirmedProcessInstance(processPublication("a")); },
      };
      await register[first]();
      const reading = await p.prepare(Buffer.from("a"));
      await register[first === "operate" ? "work" : "operate"]();
      await p.store(reading);
      await p.look();
      assert.deepEqual(await judgedDue(runtime), ["a"]);
      await p.turn();
      assert.deepEqual(await judgedDue(runtime), []);
    },
  ])),

  "an ended instance is due no more, and the look that deletes its reading ends what was owed for it": async (runtime) => {
    const p = await atRest(runtime);
    p.engine.states.set("a", "closed");
    const reading = await p.prepare(Buffer.from("a"));
    await completeReview(runtime, "a", "indeterminate");
    await p.store(reading);
    assert.deepEqual(await judgedDue(runtime), []);
    const owed = async () => (await runtime.query({ text: "SELECT ordinal FROM bpmn_platform.work_audit_outbox WHERE reading_owed AND action_outcome = 'indeterminate'" })).rows.length;
    assert.equal(await owed(), 1);
    await p.pass(60 * second);
    await p.look();
    assert.equal(await owed(), 0);
    assert.deepEqual((await runtime.query({ text: "SELECT process_instance_id FROM bpmn_platform.instance_readings" })).rows.length, 1);
  },
};

/** The same numbers after the same seed, from 0 to below 1. */
function numbersFrom(seed: number): () => number {
  let state = seed;
  return () => {
    state = (state + 0x6d2b79f5) | 0;
    let mixed = Math.imul(state ^ (state >>> 15), 1 | state);
    mixed = (mixed + Math.imul(mixed ^ (mixed >>> 7), 61 | mixed)) ^ mixed;
    return ((mixed ^ (mixed >>> 14)) >>> 0) / 2 ** 32;
  };
}

/**
 * Does `steps` things in an order that follows from `seed`, each with the functions of the platform: instances start, with one registration or both,
 * they are read by attempts that overlap with everything else, they move, end, fall silent and are acted on, and time passes or is put back. After each
 * one the judge has to agree, and over all of them each kind has to have found an instance due and one not.
 */
export async function walkWithTheJudge(runtime: PostgresqlRuntime, putBack: PutBack, seed: number, steps: number): Promise<void> {
  const p = openLists(runtime);
  const random = numbersFrom(seed);
  const pick = <Value>(values: readonly Value[]): Value => values[Math.floor(random() * values.length)]!;
  const halves = new Map<string, () => Promise<void>>();
  const registered: string[] = [];
  const known = { operate: new Set<string>(), work: new Set<string>() };
  const completed = new Set<string>();
  /** The readings that the engine has answered and nobody has stored yet. Their instances are leased, so nobody else reads them. */
  const underWay = new Map<string, () => Promise<void>>();
  const done: string[] = [];
  const found = { due: 0, atRest: 0 };
  let number = 0;
  const register = async (module: "operate" | "work", id: string): Promise<void> => {
    if (module === "operate") await p.operate.recordConfirmed(processPublication(id));
    else await p.work.recordConfirmedProcessInstance(processPublication(id));
    known[module].add(id);
  };
  const one = (): string => pick(registered);
  const things: readonly (readonly [weight: number, name: string, act: () => Promise<unknown>])[] = [
    [3, "starts", async () => {
      const id = `i-${String(number += 1)}`;
      const [first, other] = pick([["operate", "work"], ["work", "operate"]] as const);
      registered.push(id);
      await register(first, id);
      if (random() < 0.5) await register(other, id);
      else halves.set(id, async () => { await register(other, id); });
      return id;
    }],
    [3, "second registration", async () => {
      const [id, complete] = [...halves][0] ?? [];
      if (id === undefined) return "nobody";
      halves.delete(id);
      await complete!();
      return id;
    }],
    [5, "moves", async () => { const id = one(); p.engine.step(id); return id; }],
    [3, "becomes", async () => {
      const [id, state] = [one(), pick<EngineState>(["running", "running", "silent", "unreadable", "unreadableTasks", "crowded", "reviewed", "closed", "unknown"])];
      if (p.engine.state(id) !== "closed") p.engine.states.set(id, state);
      return [id, state];
    }],
    [5, "look", async () => { await p.pass(20 * second); return await p.look(); }],
    [1, "the list stands or goes on", async () => p.engine.isBehind = !p.engine.isBehind],
    [1, "Activities", async () => p.engine.activities = !p.engine.activities],
    [6, "reads some", async () => {
      const due = (await p.due()).filter((key) => !underWay.has(Buffer.from(key).toString()) && random() < 0.6);
      for (const key of due) await p.store(await p.prepare(key));
      return due.length;
    }],
    [4, "begins to read", async () => {
      const id = one();
      if (underWay.has(id)) return "nobody";
      const outcome = await p.prepare(Buffer.from(id), 10_000, random() < 0.2, 1 + Math.floor(random() * 3));
      underWay.set(id, async () => { await p.store(outcome); });
      return id;
    }],
    [4, "ends to read", async () => {
      if (underWay.size === 0) return "nobody";
      const [id, store] = pick([...underWay]);
      underWay.delete(id);
      await store();
      return id;
    }],
    [4, "acts on an incident", async () => {
      const [id, outcome] = [one(), pick<Outcome>(["committed", "indeterminate", "rejected"])];
      if (!known.operate.has(id)) return "nobody";
      await retry(runtime, id, number += 1, outcome);
      return [id, outcome];
    }],
    [2, "completes a task", async () => {
      const [id, outcome] = [one(), pick<Outcome>(["committed", "indeterminate", "rejected"])];
      if (!known.work.has(id) || completed.has(id)) return "nobody";
      completed.add(id);
      await completeReview(runtime, id, outcome);
      return [id, outcome];
    }],
    [1, "time passes", async () => { const ms = pick([1_500, 6_000, 61_000, 400_000]); await p.pass(ms); return ms; }],
    [0.5, "the clock is put back", async () => { await p.pass(-3_600 * second); }],
    [0.5, "Temporal is put back", async () => { await putBack(Date.now() - 1); }],
    [0.5, "another release", async () => { await runtime.query({ text: "UPDATE bpmn_platform.instance_readings SET schema_epoch = schema_epoch - 1 WHERE process_instance_id = $1", values: [Buffer.from(one())] }); }],
  ];
  const all = things.reduce((sum, [weight]) => sum + weight, 0);
  await things[0]![2]();
  for (let step = 0; step < steps; step += 1) {
    let at = random() * all;
    const [, name, act] = things.find(([weight]) => (at -= weight) < 0)!;
    done.push(`${name} ${JSON.stringify(await act()) ?? ""}`);
    const due = await judgedDue(runtime, () => `seed ${String(seed)}, step ${String(step)}: ${done.slice(-12).toString()}`);
    found.due += due.length;
    found.atRest += registered.length - due.length;
  }
  assert.ok(found.due > steps && found.atRest > steps, `the walk shows little: ${JSON.stringify(found)}`);
}
