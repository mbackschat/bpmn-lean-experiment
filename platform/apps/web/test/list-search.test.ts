import assert from "node:assert/strict";
import { test } from "node:test";

import type { PublicIncidentSnapshot, WorkTaskSnapshot } from "@bpmn-lean/platform-contracts";

import { parseAddressSearch, stringifyAddressSearch, validateDefinitionSearch, validateOperationsSearch, validateWorkSearch } from "../src/navigation/route-search.ts";
import { taskSearchResult } from "../src/list-search.ts";
import { claimedSearchResult, incidentSearchResult } from "../src/operations-search.ts";

const nothing: WorkTaskSnapshot = { tasks: [] };
const unread = { causes: [{ cause: "unanswered", processInstances: 1, sinceEpochMs: 1 }] } as const;
const aged = { processInstances: 1, ofProcessInstances: 2, oldestEpochMs: 1, nothingReadSinceEpochMs: null };

test("an answer without a match is final only where everything was read, and never says that a task does not exist", () => {
  const whole = taskSearchResult("4711", nothing);
  assert.equal(whole.sentence, "No matches found in the open tasks that you can see.");
  assert.equal(whole.reasons[0], "Tasks that somebody else holds are not shown. Operators find them under Operations, Claimed tasks.");
  assert.equal(whole.reasons[1],
    "A Process instance without an open task is not in this list. It may have ended, or wait for something else than a person. Operators can search for it by its business key on the Process instances page.");
  for (const [snapshot, reason] of [
    [{ ...nothing, unread }, "Some Process instances could not be searched yet."],
    [{ ...nothing, unrecordedInstances: true }, "Some Process instances could not be searched yet."],
    [{ ...nothing, lostRecords: 1 }, "Some Process instances could not be searched yet."],
    [{ ...nothing, lostRecordsNotCounted: true }, "The platform still counts whether it has lost records of Process instances."],
    [{ ...nothing, aged }, "Some Process instances were read some time ago. Newer tasks may be missing."],
    [{ ...nothing, unsearchedBusinessKeys: true }, "Business keys could not be searched just now."],
  ] as const) {
    const { sentence, reasons } = taskSearchResult("4711", snapshot);
    assert.deepEqual([sentence, reasons[0]], ["No matches found so far.", reason]);
  }
  for (const { sentence, reasons } of [whole, taskSearchResult("4711", { ...nothing, unread })]) assert.doesNotMatch([sentence, ...reasons].join(" "), /exist|no such/iu);
});

test("a search among the claimed tasks counts them and says what this list does not have", () => {
  assert.equal(claimedSearchResult("ada", { tasks: [{}] as unknown as WorkTaskSnapshot["tasks"] }).sentence, "1 task matches.");
  const { sentence, reasons } = claimedSearchResult("ada", nothing);
  assert.deepEqual([sentence, reasons[0]], ["No matches found in the claimed tasks.", "A task that nobody holds is not in this list. Whoever may claim it finds it under Work."]);
  assert.doesNotMatch(reasons.join(" "), /somebody else holds are not shown/u);
  assert.deepEqual(validateOperationsSearch({ tab: "claimed-tasks", findClaimed: "ada", find: "charge" }), { tab: "claimed-tasks", findClaimed: "ada", find: "charge" });
  assert.deepEqual(validateOperationsSearch({ tab: "messages", sendTo: "order-1" }), { tab: "messages", sendTo: "order-1" });
});

test("a search among the incidents counts both kinds, and says which names and keys it could not look at", () => {
  const [incident, held, hidden] = [[{}], [{}], [{}]] as unknown as [PublicIncidentSnapshot["incidents"], NonNullable<PublicIncidentSnapshot["heldSteps"]>, NonNullable<PublicIncidentSnapshot["unsupportedIncidents"]>];
  assert.deepEqual(incidentSearchResult("a", { incidents: incident, omittedIncidents: 1, heldSteps: held }), { sentence: "Found: 2 incidents and 1 held step.", reasons: [] });
  assert.equal(incidentSearchResult("a", { incidents: [], heldSteps: held }).sentence, "Found: 1 held step.");
  assert.equal(incidentSearchResult("a", { incidents: [], unsupportedIncidents: hidden }).sentence, "Matches found only among the entries that cannot be shown.");
  assert.equal(incidentSearchResult("a", { incidents: incident, unsupportedIncidents: hidden }).sentence, "Found: 1 incident. 1 more match stands under “Open incidents that cannot be shown here”.");
  assert.equal(incidentSearchResult("a", { incidents: incident, heldSteps: held, unsupportedIncidents: [hidden[0], hidden[0]] }).sentence,
    "Found: 1 incident and 1 held step. 2 more matches stand under “Open incidents that cannot be shown here”.");
  assert.deepEqual(incidentSearchResult("4711", { incidents: [] }), {
    sentence: "No matches found in the current incidents and held steps.",
    reasons: ["Keys from called processes appear after the platform reads their steps.", "Instances started before the update have no searchable business key here."],
  });
  const [names, keys] = ["Some names of steps could not be searched just now. Try again, or use the step ID from the BPMN model.", "Business keys could not be searched just now."];
  const unsearched = { unsearchedStepNames: true, unsearchedBusinessKeys: true } as const;
  const none = incidentSearchResult("4711", { incidents: [], ...unsearched });
  assert.deepEqual([none.sentence, none.reasons.slice(0, 2)], ["No matches found so far.", [names, keys]]);
  assert.equal(incidentSearchResult("a", { incidents: incident, ...unsearched }).sentence, `Found: 1 incident. ${names} ${keys}`);
  assert.equal(incidentSearchResult("4711", { incidents: [], unread }).sentence, "No matches found so far.");
  const lost = incidentSearchResult("4711", { incidents: [], lostStepNames: true });
  assert.deepEqual([lost.sentence, lost.reasons[0]],
    ["No matches found so far.", "Some names of steps cannot be searched, because their BPMN file is missing, damaged or not known. Trying again does not help: use the step ID instead."]);
});

test("only a search of several words is told that all of them must match", () => {
  const told = (find: string) => taskSearchResult(find, nothing).reasons.includes("All words must match the same entry. Try fewer words.");
  assert.deepEqual([told(" review "), told("review 4711")], [false, true]);
});

test("matches are counted with those behind the cut, and say where the keys were not searched", () => {
  const tasks = [{}] as unknown as WorkTaskSnapshot["tasks"];
  assert.deepEqual(taskSearchResult("a", { tasks }), { sentence: "1 task matches.", reasons: [] });
  assert.equal(taskSearchResult("a", { tasks, allTasks: { counted: 250 }, nextPage: "x" }).sentence, "250 tasks match.");
  assert.equal(taskSearchResult("a", { tasks, allTasks: { counted: 1_000, isMore: true }, nextPage: "x" }).sentence, "More than 1,000 tasks match.");
  // Those of instances that have just ended are counted no more, or are all that the page had.
  assert.equal(taskSearchResult("a", { tasks: [], allTasks: { counted: 0 }, nextPage: "x" }).sentence, "No matches found on this page. The next page may have some.");
  assert.equal(taskSearchResult("a", { tasks: [], allTasks: { counted: 3 } }).sentence, "3 tasks match.");
  const unsupportedTasks = [{}, {}] as unknown as NonNullable<WorkTaskSnapshot["unsupportedTasks"]>;
  assert.equal(taskSearchResult("a", { tasks, unsupportedTasks }).sentence, "1 task matches. 2 more matches stand under “Open tasks that cannot be shown here”.");
  assert.equal(taskSearchResult("a", { tasks, unsupportedTasks, unsearchedBusinessKeys: true }).sentence,
    "1 task matches. 2 more matches stand under “Open tasks that cannot be shown here”. Business keys could not be searched just now.");
  assert.equal(taskSearchResult("a", { tasks, unsearchedBusinessKeys: true }).sentence, "1 task matches. Business keys could not be searched just now.");
});

test("the address keeps the page of a list, and one that no list can have written opens the first page", () => {
  assert.deepEqual(validateWorkSearch({ find: "4711", after: "W1_-", task: "t" }), { task: "t", find: "4711", after: "W1_-" });
  assert.deepEqual(validateOperationsSearch({ tab: "claimed-tasks", afterClaimed: "a".repeat(8_192) }), { tab: "claimed-tasks", afterClaimed: "a".repeat(8_192) });
  for (const after of ["", "a b", "a".repeat(8_193), 4711, true]) assert.deepEqual([validateWorkSearch({ after }), validateOperationsSearch({ afterClaimed: after })], [{}, {}], String(after).slice(0, 20));
});

test("the address keeps a search beside the opened task", () => {
  assert.deepEqual(validateWorkSearch({ find: "Prüfung 4711", task: "t", view: "form" }), { task: "t", view: "form", find: "Prüfung 4711" });
  assert.deepEqual(validateWorkSearch({ find: "" }), {});
  assert.deepEqual(validateOperationsSearch({ tab: "incidents", find: "Charge" }), { tab: "incidents", find: "Charge" });
});

test("a text in an address is read as it was typed, also where it looks like a number or another value", () => {
  for (const typed of ["4711", "0815", "4711.0", "1e3", "-1", "12345678901234567890", "true", "null", "[4711]", '{"a":1}', '"4711', "Prüfung 4711"]) {
    const address = `?find=${encodeURIComponent(typed)}`;
    assert.deepEqual([validateWorkSearch(parseAddressSearch(address)), validateOperationsSearch(parseAddressSearch(address))], [{ find: typed }, { find: typed }], typed);
  }
  assert.deepEqual(validateOperationsSearch(parseAddressSearch("?key=4711&process=12&version=3&incident=7")), { key: "4711", process: "12", version: 3, incident: "7" });
  assert.deepEqual(validateDefinitionSearch(parseAddressSearch("?process=12&version=3&all=true&q=2026")), { process: "12", version: 3, all: true, q: "2026" });
  // A link from before, in which the page put such a text in quotation marks, still leads to it.
  assert.deepEqual(validateWorkSearch(parseAddressSearch("?find=%224711%22")), { find: "4711" });
  for (const find of ["4711", "true", '"', '"4711"', '["Order",1]', "100 %"]) {
    assert.deepEqual(validateWorkSearch(parseAddressSearch(stringifyAddressSearch({ find }))), { find }, "what the page writes, it reads");
  }
});
