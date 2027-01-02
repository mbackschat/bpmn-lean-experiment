/**
 * Who writes rows that are removed with their instance, and what keeps a server that hung until they were removed from writing them anew. Nothing would
 * ever remove such a row, as the registration is gone. A statement that is new or moved fails here until somebody says what stops it.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { clearedTables } from "../dist/deletion-clearing.js";
import { migrations, shippedSources, writersIn } from "./support/statement-writers.ts";

const stops = {
  note: "It asks the note of the instance in its transaction, or in its statement.",
  isNote: "It writes the row that is the note, and leaves one that is there as it is.",
  foreignKey: "A foreign key wants the registration of the instance, or a row that wants it.",
  registration: "It locks the registration first, and goes no further without one or with one that is deleted.",
  lease: "It runs only under the lease for the reading of the instance, which goes with the registration.",
  action: "It follows a stored action that is not decided, in the transaction that locks it or that asked the note. Such an action keeps its instance from being cleared.",
  copied: "An entry is copied once, in the order of their numbers and while the first record has it, and only copied ones are cleared.",
  passes: "It writes no name of a person, and the row goes by itself: with the next check, search or round, or after a day without an item.",
  answer: "Nothing. Nobody may send a Message twice, so the row of one stays that was answered after the data was cleared.",
} as const;
type Stop = keyof typeof stops;

/** The writers of rows that were not there, by table. */
const inserts: Readonly<Record<string, readonly (readonly [place: string, stop: Stop])[]>> = {
  action_history_damage: [["foundation/audit/postgresql-history-check.ts store", "passes"]],
  audit_incident_events: [["foundation/audit/postgresql-incident-audit-repository.ts applyAuditRecord", "copied"]],
  audit_work_events: [["foundation/audit/postgresql-audit-repository.ts applyAuditRecord", "copied"]],
  confirmed_process_instances: [
    ["modules/definitions/postgresql-confirmed-process-instance-recovery-storage.ts confirmProcessInstanceForRecovery", "isNote"],
    ["modules/definitions/postgresql-confirmed-process-instance-repository.ts #insert", "isNote"],
  ],
  definition_starts_by_hand: [["modules/definitions/postgresql-definition-timer-start-repository.ts recordStartByHand", "note"]],
  instance_readings: [
    ["foundation/recovery-runtime/postgresql-instance-readings.ts recordReading", "registration"],
    ["foundation/recovery-runtime/postgresql-instance-readings.ts recordUnanswered", "lease"],
    ["foundation/recovery-runtime/postgresql-instance-readings.ts storeUnsettled", "registration"],
  ],
  message_start_publications: [["modules/definitions/postgresql-message-start-publication-repository.ts insertRecord", "note"]],
  operate_business_keys: [["modules/operate/business-keys.ts storePostgresqlBusinessKeys", "foreignKey"]],
  operate_execution_history_gaps: [["modules/operate/execution-publication-storage.ts writeAppliedExecutionPublication", "foreignKey"]],
  operate_execution_publication_batches: [["modules/operate/execution-publication-storage.ts insertExecutionPublicationBatches", "foreignKey"]],
  operate_execution_publication_records: [["modules/operate/execution-publication-storage.ts insertExecutionPublicationBatches", "foreignKey"]],
  operate_execution_publications: [
    ["modules/operate/execution-publication-storage.ts writeExecutionPublicationHeader", "foreignKey"],
    ["modules/operate/postgresql-instance-release-repository.ts #releaseInstance", "foreignKey"],
  ],
  operate_flow_node_occurrence_batches: [["modules/operate/postgresql-flow-node-occurrence-recovery-storage.ts insertBatches", "foreignKey"]],
  operate_flow_node_occurrence_publications: [
    ["modules/operate/postgresql-flow-node-occurrence-recovery-storage.ts loseFlowNodeOccurrences", "foreignKey"],
    ["modules/operate/postgresql-flow-node-occurrence-recovery-storage.ts writePostgresqlOccurrenceHeader", "foreignKey"],
  ],
  operate_flow_node_occurrences: [["modules/operate/postgresql-flow-node-occurrence-recovery-storage.ts insertOccurrences", "foreignKey"]],
  operate_history_deletion_held_back: [["modules/operate/postgresql-deletion-decision.ts holdBack", "foreignKey"]],
  operate_history_faults: [["modules/operate/postgresql-instance-history.ts noteFault", "registration"]],
  operate_incident_action_audit_outbox: [["modules/operate/postgresql-incident-action-repository.ts recordOutbox", "foreignKey"]],
  operate_incident_actions: [["modules/operate/postgresql-incident-action-repository.ts reserve", "foreignKey"]],
  operate_instance_readings: [["modules/operate/postgresql-open-incidents.ts storeIncidents", "registration"]],
  operate_open_incidents: [["modules/operate/postgresql-open-incidents.ts storeIncidents", "registration"]],
  operate_process_instances: [["modules/operate/postgresql-process-instance-repository.ts #recordConfirmed", "note"]],
  operate_reading_wishes: [["modules/operate/postgresql-reading-wishes.ts #write", "passes"]],
  operate_released_instance_watch: [["modules/operate/postgresql-instance-release-repository.ts release", "foreignKey"]],
  operate_released_instances: [["modules/operate/postgresql-instance-release-repository.ts release", "foreignKey"]],
  operate_sent_commands: [["modules/operate/postgresql-sent-command-repository.ts take", "answer"]],
  // Its statements are given their table, as SQLite has the same ones.
  operate_step_contributions: [],
  operate_taken_up_instances: [["modules/operate/postgresql-process-instance-repository.ts takeUp", "foreignKey"]],
  operate_unrecorded_instances: [["modules/operate/postgresql-instance-search-repository.ts write", "passes"]],
  recovery_leases: [["foundation/recovery-runtime/postgresql-recovery-lease-store.ts enqueueCandidates", "passes"]],
  work_actions: [["modules/work/postgresql-work-storage.ts insertAction", "note"]],
  work_audit_outbox: [["modules/work/postgresql-work-storage.ts writeOutbox", "action"]],
  work_claims: [["modules/work/postgresql-work-storage.ts lockClaim", "note"]],
  work_completions: [["modules/work/postgresql-work-repository.ts reserveCompletion", "note"]],
  work_instance_readings: [["modules/work/postgresql-open-tasks.ts storeOpenTasks", "registration"]],
  work_open_tasks: [["modules/work/postgresql-open-tasks.ts storeOpenTasks", "registration"]],
  work_processes: [["modules/work/postgresql-work-repository.ts #recordConfirmedProcessInstance", "note"]],
};

/** The statements that are given their table, each with what it writes. */
const given: Readonly<Record<string, string>> = {
  "foundation/recovery-runtime/later-actions.ts dropOwedReadingsOfEnded": "an UPDATE of actions",
  "foundation/recovery-runtime/later-actions.ts settleOwedReading": "an UPDATE of actions",
  "modules/definitions/database-schema-epoch.ts rebuildTable": "SQLite",
  "modules/operate/sqlite-operate-schema.ts widen": "SQLite",
  "modules/operate/step-contribution.ts populationAddition": "the sums of a version, which stay",
  "modules/operate/step-contribution.ts replaceStepContribution": "operate_step_contributions, stopped by its foreign key",
  "modules/operate/step-contribution.ts stepAddition": "the sums of a version, which stay",
};

const unchanged = "It leaves what the row says of the deletion as it is.";
/** The statements that change what a registration or a start says of the state of its instance, and why none takes back that it is deleted. Any other UPDATE finds no row after the clearing. */
const changesOfState: Readonly<Record<string, string>> = {
  "modules/definitions/postgresql-confirmed-process-instance-recovery-storage.ts applyConfirmedRecoveryState": "It wants the row as it was read, and is asked for none that is deleted.",
  "modules/definitions/postgresql-confirmed-process-instance-repository.ts compareAndSetState": "From deleted no other state is allowed.",
  "modules/definitions/postgresql-confirmed-process-instance-repository.ts takeOver": "It refuses a row that is deleted.",
  "modules/definitions/postgresql-deletion-note.ts noteDeletions": "It is the decision.",
  "modules/definitions/postgresql-deletion-note.ts withdrawNotes": "It brings instances back of which nothing went.",
  "modules/operate/execution-publication-storage.ts closeFinishedRegistration": unchanged,
  "modules/operate/postgresql-deletion-clearing.ts bringOperateBack": "It brings instances back of which nothing went.",
  "modules/operate/postgresql-deletion-decision.ts markOperateDeleted": "It is the decision.",
  "modules/operate/postgresql-instance-release-repository.ts #releaseInstance": "Only instances are released that were read under their locks as not deleted.",
  "modules/operate/postgresql-open-incidents.ts storeIncidents": "The registration was locked as one that is not deleted.",
  "modules/operate/postgresql-process-instance-repository.ts recordObservation": unchanged,
  "modules/operate/postgresql-process-instance-repository.ts takeUp": unchanged,
  "modules/work/postgresql-deletion-decision.ts bringWorkBack": "It brings instances back of which nothing went.",
  "modules/work/postgresql-deletion-decision.ts markWorkDeleted": "It is the decision.",
  "modules/work/postgresql-open-tasks.ts storeOpenTasks": "The registration was locked as one that is not deleted.",
  "modules/work/postgresql-work-repository.ts recordCompletionOutcome": unchanged,
  "modules/work/postgresql-work-repository.ts recordObservation": unchanged,
};

const writers = writersIn(shippedSources());
const ofAnInstance = [...new Set([...clearedTables, "confirmed_process_instances"])].toSorted();
const placesOf = (found: typeof writers): readonly string[] => [...new Set(found.map(({ place }) => place))].toSorted();

test("whoever writes a row that is removed with its instance has something that stops it once the instance was cleared", () => {
  const found = Object.fromEntries(ofAnInstance.map((table) => [table, placesOf(writers.filter((writer) => writer.kind === "INSERT" && writer.table === table))]));
  assert.deepEqual(found, Object.fromEntries(Object.entries(inserts).map(([table, places]) => [table, places.map(([place]) => place).toSorted()])), "say in this list what stops it");
  // The name of a place tells one statement only.
  const twice = writers.filter((writer) => writer.kind === "INSERT" && ofAnInstance.includes(writer.table)).map(({ place, table }) => `${table} ${place}`);
  assert.deepEqual(twice.filter((each, index) => twice.indexOf(each) !== index), [], "give the second one a function of its own");
  assert.deepEqual(placesOf(writers.filter(({ table }) => table.startsWith("$"))), Object.keys(given).toSorted(), "say what table it is given");
});

test("no statement takes back that an instance is deleted", () => {
  const registrations = { confirmed_process_instances: /\bstate = /u, operate_process_instances: /\bobservation = /u, work_processes: /\bobservation = /u };
  const found = writers.filter(({ kind, table, text }) => kind === "UPDATE" && Object.entries(registrations).some(([name, state]) => name === table && state.test(text.split(/\bWHERE\b/u)[0]!)));
  assert.deepEqual(placesOf(found), Object.keys(changesOfState).toSorted());
});

test("where a foreign key stops a writer, the migrations have one that leads to the registration", () => {
  const sql = migrations();
  const parentOf = (table: string): string | undefined => {
    const created = new RegExp(String.raw`CREATE TABLE bpmn_platform\.${table} \(([^]*?)\n\);`, "u").exec(sql)?.[1] ?? "";
    const later = [...sql.matchAll(new RegExp(String.raw`ALTER TABLE bpmn_platform\.${table}\b([^;]*);`, "gu"))].map(([, text = ""]) => text);
    return [created, ...later].flatMap((text) => [...text.matchAll(/REFERENCES bpmn_platform\.(\w+)/gu)]).map(([, parent]) => parent).find((parent) => parent !== undefined && clearedTables.includes(parent));
  };
  const leadsToRegistration = (table: string | undefined): boolean => table !== undefined && (table === "operate_process_instances" || leadsToRegistration(parentOf(table)));
  const named = [...Object.entries(inserts).filter(([, places]) => places.some(([, stop]) => stop === "foreignKey")).map(([table]) => table), "operate_step_contributions"];
  assert.deepEqual(named.filter((table) => !leadsToRegistration(table)), []);
  assert.ok(!leadsToRegistration("work_claims"), "the tables of the tasks have none");
});

test("a writer is found however its statement names the table", () => {
  const source = (text: string) => [{ path: "modules/probe/probe.ts", text }];
  const found = (text: string) => writersIn(source(text)).map(({ place, kind, table }) => [place.split(" ")[1], kind, table]);
  assert.deepEqual(found('const claims = "bpmn_platform.work_claims";\nexport async function one() {\n  return `INSERT INTO ${claims} (id)`;\n}'), [["one", "INSERT", "work_claims"]]);
  assert.deepEqual(found("class A {\n  async #two(): Promise<void> {\n    if (x) y(`\n      insert into\n        bpmn_platform.work_claims`);\n  }\n}"), [["#two", "INSERT", "work_claims"]]);
  assert.deepEqual(found("function three(table: string) {\n  return `UPDATE ${table} SET x = 1`;\n}"), [["three", "UPDATE", "${table}"]]);
  assert.deepEqual(found("function four() {\n  return `SELECT 1 FROM x FOR UPDATE`; `ON CONFLICT (x) DO UPDATE SET y = 1`; `FOR NO KEY UPDATE`;\n}"), []);
});
