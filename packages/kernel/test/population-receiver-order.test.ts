/**
 * The order in which the receivers of one broadcast react (CIB-INT-0030): those of one root instance's State, its called
 * instances included, by their committed positions, whatever name the root has; those of separate root instances by the
 * roots' names; definition starts last. A called instance is named `call:<length>:<caller>:…`, so a root named `a` sorts
 * before its called instances as text and one named `z` after them: every test of one State runs under both names, under
 * the run order `orderInvariant` and under `declarationDepthFirst`, but the one of the Terminate End Event, whose model
 * `orderInvariant` refuses.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  activity, boundary, callWork, catchEvent, definitionRef, end, eventBased, eventSubProcess, flow, gateway, hears, loop, scope, start,
  terminateThrow, userWork,
} from "./admission-refusal-support.ts";
import { begin, model, occurrence, populator, resolutions, send, throwOf, type Json } from "./population-support.ts";

const populate = populator("population-receiver-order");
const roots = ["a", "z"] as const;
const schedules = ["orderInvariant", "declarationDepthFirst"] as const;

/**
 * `key`'s process of `elements` and the flows `edges` draws (`from>to`, apart by spaces), whose Calls enter the process
 * `L`: from `LS` through `called` to the End `leaves`.
 */
function calling(key: string, elements: Json[], edges: string, options: Json = {}, variables: string[] = [],
  called: Json[] = [catchEvent("Catch", hears("Sig"))], leaves: Json = end("LE")): Json {
  const ids = [start("LS"), ...called, leaves].map((element) => ((Object.values(element)[0] as Json).header as Json).id as string);
  const inner = ids.slice(1).map((id, index) => `${ids[index]!}>${id}`);
  const flows = [...edges.split(" "), ...inner].map((edge, index) => flow(`f${String(index)}`, ...edge.split(">") as [string, string]));
  return { ...model(key, [...elements, start("LS"), ...called, leaves], flows, options), variables, processes: [{
    definition: definitionRef("L"), children: ids, variables: [], executable: true, declarations: [], priorities: { job: null, task: null }, listeners: [],
  }] };
}
const call = (id: string, env: Json = {}): Json => activity(id, callWork({ calledElement: { literal: { value: "L" } } }), env);
const user = (id: string): Json => activity(id, userWork());
/** A process of one catch of `heard` whose End throws `thrown`. */
const relay = (key: string, heard: string, thrown: string): Json =>
  model(key, [start("S"), catchEvent("Wait", hears(heard)), end("E", throwOf(thrown))], [flow("f1", "S", "Wait"), flow("f2", "Wait", "E")]);

/** The start of the first definition's instance `instanceId` with eleven `items`, which only the Multi-Instance Call reads. */
const started = (instanceId: string): Json => ({
  kind: "instance", definitionRef: "d1", instanceId, stimulus: { kind: "start", commandId: `start-${instanceId}`, instanceId,
    variables: [{ name: "items", value: { kind: "list", value: Array.from({ length: 11 }, (_, index) => ({ kind: "integer", value: index })) } }] },
});
const complete = (instanceId: string, elementId: string): Json => ({
  kind: "instance", definitionRef: "d1", instanceId, stimulus: { kind: "command", commandId: `complete-${instanceId}-${elementId}`,
    occurrence: { processInstanceId: instanceId, elementId, activation: 1 }, action: { kind: "completeUserTask", values: [] } },
});
const occurs = (processInstanceId: string, elementId: string): Json => ({ kind: "occurrence", occurrence: occurrence(processInstanceId, elementId) });

/** The last command's entries, each `<kind> <instance> <element>`, a called instance as `<caller>/<Call>:<activation>`. */
function entriesOf(result: Json): string[] {
  const { kind, entries } = resolutions(result).at(-1) as { kind: string; entries?: readonly Json[] };
  assert.equal(kind, "fanOut", JSON.stringify(result).slice(0, 600));
  const outcomes = (result.deployments as Json[]).map((deployment) => deployment.outcome as Json);
  assert.deepEqual(outcomes.filter((outcome) => outcome.kind !== "deployed"), [], "every definition deploys");
  return entries!.map((entry) => {
    const target = entry.target as Json | undefined;
    if (target === undefined) return `${String(entry.kind)} ${String(entry.deploymentId)} ${String(entry.startEvent)}`;
    const instance = String(target.processInstanceId).replace(/^call:\d+:(.*):\d+:([^:]*):(\d+)$/u, "$1/$2:$3");
    return `${String(entry.kind)} ${instance} ${String(target.elementId)}`;
  });
}
/** What each instance waits for after the last step, by its name. */
const waits = (result: Json): Record<string, unknown[]> => Object.fromEntries((result.processStates as Json[]).map((state) =>
  [state.instanceId, (state.openWaits as Json[]).map((wait) => (wait.id as Json).elementId)]));
/** `entries` with the instance `name` called `root`, so that the runs under two names compare. */
const anonymous = (entries: readonly string[], name: string): string[] =>
  entries.map((entry) => entry.replace(new RegExp(`^(\\S+) ${name}(?=[ /])`, "u"), "$1 root"));

/**
 * Broadcast `Sig` once to an instance of `program`, `after` its User Tasks completed, under both root names and each of
 * `under`, and require one answer.
 */
function broadcastOnce(program: (options: Json) => Json, expected: Readonly<{ entries: string[]; waits: string[] }>,
  { after = [], others = [], under = schedules }: Readonly<{ after?: string[]; others?: Json[]; under?: readonly string[] }> = {}): void {
  for (const branchSchedule of under) {
    for (const name of roots) {
      const result = populate([program({ branchSchedule }), ...others],
        [started(name), ...after.map((elementId) => complete(name, elementId)), send("b1")]);
      assert.deepEqual(anonymous(entriesOf(result), name), expected.entries, `${name} under ${branchSchedule}`);
      assert.deepEqual(waits(result)[name], expected.waits, `${name} under ${branchSchedule}`);
    }
  }
}

/** The Call `C` with the Signal boundary `B`, whose called process waits for the same Signal at `Catch`. */
const guardedCall = (interrupting: boolean) => (options: Json): Json => calling("Guarded",
  [start("S"), call("C", { boundaries: [boundary("B", hears("Sig"), { interrupting })] }), user("Recover"), user("Ship"), end("E1"), end("E2")],
  "S>C C>Ship B>Recover Recover>E1 Ship>E2", options);

test("a Call's interrupting boundary, which waits before the called process does, takes the broadcast whatever the root's name", () => {
  broadcastOnce(guardedCall(true), {
    entries: ["delivered root B", "skipped root/C:1 Catch"], waits: ["Recover"],
  });
});

test("a Call's non-interrupting boundary reacts before the called process does whatever the root's name", () => {
  // Reached first, the called process would complete the Call and withdraw the boundary.
  broadcastOnce(guardedCall(false), {
    entries: ["delivered root B", "delivered root/C:1 Catch"], waits: ["Recover", "Ship"],
  });
});

/**
 * A Call's own boundary always waits before the called process, so the process that waits first here belongs to another
 * Call: `C` waits in `L` from the start, and the boundary `B` of the Call `D` opens once the User Task `U` is done, `D`
 * entering `L` too. `C` leads to `Ship`, or to `stop`.
 */
const waitingFirst = (interrupting: boolean, stop: string | null = null) => (options: Json): Json => calling("Waiting",
  [start("S"), gateway("F", "parallel"), call("C"), user("Ship"), end("E0", stop ?? "none"), user("U"),
    call("D", { boundaries: [boundary("B", hears("Sig"), { interrupting })] }), user("Recover"), end("E1"), end("E2")],
  `S>F F>C ${stop === null ? "C>Ship Ship>E0" : "C>E0"} F>U U>D D>E1 B>Recover Recover>E2`, options);

for (const interrupting of [true, false]) {
  test(`a called process that waited in an earlier commit than ${interrupting ? "an interrupting" : "a non-interrupting"} boundary reacts first whatever the root's name`, () => {
    broadcastOnce(waitingFirst(interrupting), {
      entries: ["delivered root/C:1 Catch", "delivered root B", `${interrupting ? "skipped" : "delivered"} root/D:1 Catch`], waits: ["Recover", "Ship"],
    }, { after: ["U"] });
  });
}

test("where the called process waited first and its Call leads to a Terminate End Event, no boundary reacts whatever the root's name", () => {
  // `orderInvariant` admits no Terminate End Event beside another branch.
  broadcastOnce(waitingFirst(true, terminateThrow), {
    entries: ["delivered root/C:1 Catch", "skipped root B", "skipped root/D:1 Catch"], waits: [],
  }, { after: ["U"], under: ["declarationDepthFirst"] });
});

/** Eleven instances of the Call `C` under one boundary `B`, each entering `L`. */
const manyCalls = (interrupting: boolean) => (options: Json): Json => calling("Many",
  [start("S"), call("C", {
    boundaries: [boundary("B", hears("Sig"), { interrupting })],
    multiInstance: loop({ outputDataItem: null }),
  }), user("Recover"), user("Ship"), end("E1"), end("E2")],
  "S>C C>Ship B>Recover Recover>E1 Ship>E2", options, ["items"]);

for (const interrupting of [true, false]) {
  test(`a Multi-Instance Call's ${interrupting ? "interrupting" : "non-interrupting"} body boundary reacts first, then its called instances in the order of their activations`, () => {
    // As text, activations 10 and 11 stand between 1 and 2.
    const called = Array.from({ length: 11 }, (_, index) => `${interrupting ? "skipped" : "delivered"} root/C:${String(index + 1)} Catch`);
    broadcastOnce(manyCalls(interrupting), {
      entries: ["delivered root B", ...called], waits: interrupting ? ["Recover"] : ["Recover", "Ship"],
    });
  });
}

test("an Event Sub-Process's wait reacts before the called process its level begins, and a deployment's start after both", () => {
  const handled = (options: Json): Json => calling("Handled",
    [start("S"), call("C"), user("Ship"), end("E"), scope("H", eventSubProcess(hears("Sig"), false)), start("HS", hears("Sig"), [], "H"),
      activity("Handle", userWork(), {}, "H"), end("HE", "none", "H")],
    "S>C C>Ship Ship>E HS>Handle Handle>HE", options);
  const audit = model("Audit", [start("S", hears("Sig")), user("T"), end("E")], [flow("f1", "S", "T"), flow("f2", "T", "E")]);
  broadcastOnce(handled, {
    entries: ["delivered root HS", "delivered root/C:1 Catch", "started 2 S"], waits: ["HS", "Handle", "Ship"],
  }, { others: [audit] });
});

/**
 * The order among separate root instances is still that of their names, and it can decide what a third instance does: the
 * caller and `m` each answer `Sig` with a Signal of their own, `X` and `Y`, and `target` takes whichever comes first.
 */
test("the names of two separate root instances still decide which of their Signals a third instance takes", () => {
  const caller = calling("Caller", [start("S"), call("C"), end("E")], "S>C C>E", {}, [], undefined, end("LE", throwOf("X")));
  const race = model("Race", [start("S"), gateway("G", eventBased()), catchEvent("X", hears("X")), catchEvent("Y", hears("Y")), user("WinX"),
    user("WinY"), end("E1"), end("E2")], ["S>G", "G>X", "G>Y", "X>WinX", "Y>WinY", "WinX>E1", "WinY>E2"]
    .map((edge, index) => flow(`f${String(index)}`, ...edge.split(">") as [string, string])));
  const run = (name: string): Json => populate([caller, relay("Relay", "Sig", "Y"), race], [begin("d1", name), begin("d2", "m"), begin("d3", "target"), send("b1")]);
  assert.deepEqual(entriesOf(run("a")), ["delivered a/C:1 Catch", "delivered target X", "delivered m Wait"]);
  assert.deepEqual(waits(run("a"))["target"], ["WinX"]);
  // As text the called instance `call:1:z:1:C:1` would come before `m`; its root `z` comes after.
  assert.deepEqual(entriesOf(run("z")), ["delivered m Wait", "delivered target Y", "delivered z/C:1 Catch"]);
  assert.deepEqual(waits(run("z"))["target"], ["WinY"]);
});

test("a command's order controls its own receivers, and a nested emission takes its own snapshot in the default order", () => {
  /** Waits for `Sig` at `First`, then in the Call `C`, whose boundary and whose called process wait for `Go`. */
  const later = calling("Later",
    [start("S"), catchEvent("First", hears("Sig")), call("C", { boundaries: [boundary("B", hears("Go"))] }), user("Recover"), user("Ship"), end("E1"), end("E2")],
    "S>First First>C C>Ship B>Recover Recover>E1 Ship>E2", {}, [], [catchEvent("Catch", hears("Go"))]);
  const guarded = guardedCall(true)({});
  for (const name of roots) {
    const called = `call:1:${name}:1:C:1`;
    const overridden = populate([guarded], [begin("d1", name), send("b1", { order: [occurs(called, "Catch"), occurs(name, "B")] })]);
    assert.deepEqual(anonymous(entriesOf(overridden), name), ["delivered root/C:1 Catch", "skipped root B"], "the order replaces the default");
    assert.deepEqual(waits(overridden)[name], ["Ship"]);
    const run = (order: Json[]): Json => populate([later, relay("Relay", "Sig", "Go")], [begin("d1", name), begin("d2", "m"), send("b1", { order })]);
    // `Go` leaves after `First` reacted, so it finds the two waits that opened during the broadcast, the boundary first.
    assert.deepEqual(anonymous(entriesOf(run([occurs(name, "First"), occurs("m", "Wait")])), name),
      ["delivered root First", "delivered m Wait", "delivered root B", "skipped root/C:1 Catch"]);
    assert.deepEqual(anonymous(entriesOf(run([occurs("m", "Wait"), occurs(name, "First")])), name),
      ["delivered m Wait", "delivered root First"], "nothing waits for `Go` yet when it leaves");
  }
});
