/** What is stored beside an open task for the lists: who may see it, where it stands, and the text that is shown without decoding the task. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { candidateGroupOf, decodeWorkTaskSnapshot, storedFindWords } from "@bpmn-lean/platform-contracts";
import type { PublicWorkTask } from "@bpmn-lean/platform-contracts";
import { isTaskVisible, TaskAuthorizationPolicy } from "@bpmn-lean/platform-identity-policy";
import { openTaskRows, readShownTask, shownTaskForm, standsBackAfter, UnusableText } from "@bpmn-lean/platform-work";
import type { OpenTaskRow, SystemWorkTask } from "@bpmn-lean/platform-work";

const { claimShownTo, projectVisibleSystemWorkTask } =
  await import(new URL("../dist/work-task-projection.js", import.meta.url).href) as typeof import("../src/work-task-projection.ts");

const noKeys = { shown: undefined, texts: [], isWhole: true } as const;
const registration = {
  instance: {
    processInstanceId: "order-1",
    definition: {
      processId: "Order", version: 1, source: { kind: "bpmnSource", id: "order.bpmn", sha256: "a".repeat(64), byteLength: 1, declaredEncoding: null, decodedAs: "UTF-8" },
      semanticProfile: "profile", startCapabilities: { messageStarts: [], timerStarts: [] }, sourceOverlay: null,
    },
  },
  locator: "private", observation: "active",
} as SystemWorkTask["registration"];

type Made = Readonly<{ own?: string; elementId?: string; activation?: number; name?: string | null; group?: string | null; namedPerson?: string; priority?: number; claim?: readonly [number, string | null] }>;
function made({ own = "order-1", elementId = "Step", activation = 1, name = null, group = "reviewers", namedPerson, priority, claim }: Made) {
  return {
    registration, keys: noKeys,
    task: {
      id: { processInstanceId: own, elementId, activation }, name, state: "active",
      ...(group === null ? {} : { metadata: { assignment: { candidates: [{ kind: "group", id: group }] } } }), ...(namedPerson === undefined ? {} : { namedPerson }),
    } as SystemWorkTask["task"],
    structuredTask: priority === undefined ? null : { catalogIdentity: {}, taskDefinition: { elementId, worklistPriority: priority } } as unknown as SystemWorkTask["structuredTask"],
    claim: claim === undefined ? undefined : { claim_generation: String(claim[0]), actor_id: claim[1] === null ? null : Buffer.from(claim[1]) },
  };
}
const storedRow = (task: ReturnType<typeof made>, place = 7): OpenTaskRow & Readonly<{ process_instance_id: Uint8Array }> =>
  ({ process_instance_id: Buffer.from("order-1"), ...openTaskRows([task], place)[0]! });
const textOf = (bytes: unknown) => bytes === null ? null : Buffer.from(bytes as Uint8Array).toString();

test("whoever holds a task by the rule of the claims stands beside it, a person whom the model names also without a claim", () => {
  const holderOf = (task: Made) => textOf(storedRow(made(task)).holder);
  assert.deepEqual([holderOf({}), holderOf({ claim: [0, null] }), holderOf({ claim: [1, "ada"] }), holderOf({ claim: [2, null] })], [null, null, "ada", null]);
  assert.deepEqual(
    [holderOf({ namedPerson: "anna" }), holderOf({ namedPerson: "anna", claim: [0, null] }), holderOf({ namedPerson: "anna", claim: [2, null] }), holderOf({ namedPerson: "anna", claim: [3, "ben"] })],
    ["anna", "anna", null, "ben"],
  );
  const damaged = { ...made({}), claim: { claim_generation: "1", actor_id: Buffer.from([0xff]) } };
  assert.deepEqual(storedRow(damaged).holder, Buffer.from([0xff]), "a claim that cannot be read keeps the task from everybody, and its page tells of it");
});

test("of many tasks of one instance and group the first twenty stand at its place, the urgent ones among them, and each group counts for itself", () => {
  const many = Array.from({ length: 437 }, (_, index) => made({ elementId: `Step_${String(index).padStart(3, "0")}`, ...(index >= 430 ? { priority: 90 } : {}) }));
  const others = Array.from({ length: standsBackAfter }, (_, index) => made({ elementId: `Other_${String(index)}`, group: null }));
  const rows = openTaskRows([...many, ...others], 7);
  const atPlace = rows.filter(({ stands_back: back }) => back === false);
  assert.equal(atPlace.length, 2 * standsBackAfter);
  assert.deepEqual(atPlace.map(({ element_id: id }) => textOf(id)).filter((id) => id!.startsWith("Step")), [
    ...Array.from({ length: standsBackAfter - 7 }, (_, index) => `Step_${String(index).padStart(3, "0")}`), ...Array.from({ length: 7 }, (_, index) => `Step_${String(430 + index)}`),
  ]);
  assert.deepEqual([rows[436]!.rank, rows[0]!.rank, rows[0]!.place, textOf(rows[0]!.group_id), textOf(rows[437]!.group_id)], [10, 50, 7, "reviewers", ""]);
});

test("the stored text tells every person the same as the decoded task, whoever holds it, and is refused to the same people", () => {
  const policy = new TaskAuthorizationPolicy("operators");
  let shown = 0;
  for (const group of ["reviewers", null]) for (const namedPerson of [undefined, "anna"]) for (const priority of [undefined, 90]) {
    for (const claim of [undefined, [1, "ada"], [1, "anna"], [2, null]] as const) {
      const task = made({ group, name: "Prüfung\u0000 \"2\"", ...(namedPerson === undefined ? {} : { namedPerson }), ...(priority === undefined ? {} : { priority }), ...(claim === undefined ? {} : { claim }) });
      const storedClaim = claim === undefined ? { claimGeneration: 0, claim: null } : { claimGeneration: claim[0], claim: claim[1] === null ? null : { actorId: claim[1], generation: claim[0] } };
      const read = readShownTask(storedRow(task));
      if (typeof read === "string") return assert.fail(read);
      for (const actor of [{ id: "ada", groups: ["reviewers"] }, { id: "ada", groups: [] }, { id: "anna", groups: [] }, { id: "olga", groups: ["operators"] }]) {
        const decoded = projectVisibleSystemWorkTask({ ...task, storedClaim }, { resolveActor: () => actor }, policy)?.publicTask ?? null;
        const joined: PublicWorkTask = { ...read.shown, ...claimShownTo(actor, policy, read, storedClaim) };
        const isSeen = isTaskVisible(policy.decideTask(actor, { ...read, claimActorId: joined.claim?.actorId ?? null }));
        assert.equal(isSeen, decoded !== null, JSON.stringify([group, namedPerson, claim, actor]));
        if (decoded === null) continue;
        assert.deepEqual(joined, decoded);
        assert.deepEqual(decodeWorkTaskSnapshot({ tasks: [JSON.parse(JSON.stringify(joined))] }).tasks, [decoded], "and it keeps the contract");
        shown += 1;
      }
    }
  }
  assert.ok(shown > 20);
});

test("a text of another form is not used, and one that was changed, or whose group or person was, is told as damaged", () => {
  const row = storedRow(made({ namedPerson: "anna" }));
  assert.equal(typeof readShownTask(row), "object");
  assert.equal(typeof readShownTask({ ...row, activation: "1" }), "object", "PostgreSQL gives the number as a text");
  assert.equal(readShownTask({ ...row, shown_form: shownTaskForm + 1 }), UnusableText.OtherForm);
  for (const damage of [
    { shown_json: String(row.shown_json).replace("Order", "other") }, { shown_json: null }, { shown_hash: Buffer.alloc(32) }, { shown_hash: null }, { group_id: Buffer.from("clerks") }, { group_id: Buffer.alloc(0) },
    { named_person: Buffer.from("ben") }, { named_person: null }, { element_id: Buffer.from("Other") }, { activation: "2" }, { process_instance_id: Buffer.from("order-2") }, { task_process_instance_id: null },
  ]) assert.equal(readShownTask({ ...row, ...damage }), UnusableText.Damaged, JSON.stringify(damage));
});

test("the form of the text has the number 1, and another text for the same task needs the next one", () => {
  const keys = { shown: { thisProcess: { processId: "Order", businessKey: "4711" } }, texts: ["Order", "4711"], isWhole: true } as const;
  const { shown_json: text, shown_form: form } = storedRow({ ...made({ name: "Review", namedPerson: "anna", priority: 90 }), keys } as unknown as ReturnType<typeof made>);
  assert.deepEqual([form, text], [1, '{"task":{"id":{"processInstanceId":"order-1","elementId":"Step","activation":1},"name":"Review","state":"active",' +
    '"metadata":{"assignment":{"candidates":[{"kind":"group","id":"reviewers"}]}}},' +
    `"hostingInstance":${JSON.stringify(registration.instance)},"catalogPresentation":{"worklistPriority":90},"businessKeys":{"thisProcess":{"processId":"Order","businessKey":"4711"}}}`]);
});

test("a search looks at the names, the identities, the group and every key, and PostgreSQL can store all of them", () => {
  const keys = { shown: undefined, texts: ["Credit", "KEY\u0000-Ä"], isWhole: false };
  const row = storedRow({ ...made({ own: "credit-2", name: "Prüfung\nder Order" }), keys } as unknown as ReturnType<typeof made>);
  assert.deepEqual([row.search_text, row.lacks_keys], ["prüfung\nder order\nstep\norder\norder-1\ncredit-2\nreviewers\ncredit\nkey\uFFFD-ä", true]);
  for (const word of storedFindWords("KEY\u0000 prüfung credit-2")) assert.ok(String(row.search_text).includes(word), word);
  assert.equal(candidateGroupOf(made({}).task), "reviewers");
});
