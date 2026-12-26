/**
 * Job priorities (R-43): CIB evaluates `camunda:jobPriority` as it creates a job, and `camunda:taskPriority` as it creates
 * an external task, from the element's own or a boundary's own, else from its process's (`DefaultPriorityProvider.java:106-131`);
 * a value that is no integer rolls the creating command back (`:69-89`). A cycle's next Timer copies the one it follows
 * (`TimerEntity.java:64-80`). Admission refuses every priority (`job.priority`, `work.taskPriority`), so these run the
 * decoded program unadmitted and guard the evaluation a later admission widens into; the priority is stored, never
 * published, so they read it off the state.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  activity, base, boundary, catchEvent, computed, cycle, duration, end, eventEnvelope, flow, loop, serviceWork, task, text, userWork,
  variable, withEventEnvelope, withFlows, withOptions,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";
import { decodeProgram, step, stimulusFromJson, valuesOf } from "./lean-paired.ts";
import type { Outcome, Program, State } from "@bpmn-lean/kernel";

const priorities = (job: Json | null, taskPriority: Json | null = null): Json => ({ job, task: taskPriority });

function decoded(json: Json): Program {
  const program = decodeProgram(json);
  assert.ok(program.ok, program.ok ? "" : program.refusal);
  return program.value;
}

function run(program: Program, state: State | null, stimulus: Json): Outcome {
  const input = stimulusFromJson(stimulus);
  assert.ok(input.ok, input.ok ? "" : input.refusal);
  return step(program, state, input.value[1]);
}

const start = (variables: Json[] = []): Json => ({ kind: "start", commandId: "start", instanceId: "I", variables });
const integer = (name: string, value: number): Json => ({ name, value: { kind: "integer", value } });

/** The stored priority of every open item on `element`, `null` where none is stored. */
function stored(state: State, element: string): unknown[] {
  return valuesOf(state.openItems).filter((item) => item.element === element)
    .map((item) => (item.kind as unknown as { detail: { priority?: string } }).detail.priority ?? null);
}

/** `S → T → E`, `T` marked `asyncBefore` with `own` and the process with `process`. */
const asyncTask = (own: Json | null, process: Json | null = null): Program =>
  decoded({ ...task(activity("T", "manual", { asyncBefore: true, priorities: priorities(own) }))(base()), priorities: priorities(process) });

function startedOn(program: Program, variables: Json[] = []): State {
  const started = run(program, null, start(variables));
  assert.ok(started.ok, JSON.stringify(started));
  return started.value;
}

test("an asynchronous continuation's job takes its element's priority, else its process's, as it is created", () => {
  assert.deepEqual(stored(startedOn(asyncTask(text("7"))), "T"), ["7"]);
  assert.deepEqual(stored(startedOn(asyncTask(computed(variable("p")), text("3")), [integer("p", 12)]), "T"), ["12"]);
  assert.deepEqual(stored(startedOn(asyncTask(null, computed(variable("p"))), [integer("p", 4)]), "T"), ["4"]);
  assert.deepEqual(stored(startedOn(asyncTask(null)), "T"), [null]);
});

test("a priority that is no integer rolls the creating command back, as CIB's provider throws", () => {
  const program = asyncTask(computed(variable("p")));
  const outcome = (variables: Json[]): unknown => {
    const result = run(program, null, start(variables));
    return result.ok ? "committed" : result.failure;
  };
  assert.deepEqual(outcome([{ name: "p", value: { kind: "string", value: "7" } }]), { tag: "rolledBack", code: "job-priority-type" });
  assert.deepEqual(outcome([{ name: "p", value: { kind: "null" } }]), { tag: "rolledBack", code: "job-priority-type" });
  assert.notEqual(outcome([]), "committed");
  assert.equal(outcome([integer("p", 1)]), "committed");
});

test("a Timer's job takes its event's priority, a boundary's its own, and a cycle's next Timer keeps it", () => {
  const caught = decoded(task(withEventEnvelope(catchEvent("T", duration("PT1M")), { priorities: priorities(text("5")) }))(base()));
  assert.deepEqual(stored(startedOn(caught), "T"), ["5"]);
  const host = task(activity("T", userWork(), {
    priorities: priorities(text("1")),
    boundaries: [boundary("B", cycle("R3/PT10S"), {
      interrupting: false, outgoing: ["fb"], envelope: eventEnvelope({ priorities: priorities(computed(variable("p"))) }),
    })],
  }))(base());
  const handlerEnd = end("EB");
  ((handlerEnd["event"] as Json)["payload"] as Json)["incoming"] = ["fb"];
  const repeating = decoded(withFlows({ ...host, elements: [...(host["elements"] as Json[]), handlerEnd] }, flow("fb", "B", "EB")));
  const started = startedOn(repeating, [integer("p", 9)]);
  assert.deepEqual(stored(started, "B"), ["9"]);
  const fired = run(repeating, started, {
    kind: "timerFire", commandId: "fire", logicalTimeMs: 10_000, occurrence: { processInstanceId: "I", elementId: "B", activation: 1 },
  });
  assert.ok(fired.ok, JSON.stringify(fired));
  assert.deepEqual(stored(fired.value, "B"), ["9"]);
});

test("an external task takes its task priority as it is created; any other effect has none", () => {
  const external = (over: Json): Json => {
    const service = serviceWork() as { service: { payload: Json } };
    return { service: { payload: { ...service.service.payload, declared: { family: "externalTask", text: "t", topic: text("t"), errorDefinitions: [] }, ...over } } };
  };
  const program = (work: Json): Program => decoded(task(activity("T", work, { priorities: priorities(text("2"), computed(variable("p"))) }))(base()));
  assert.deepEqual(stored(startedOn(program(external({})), [integer("p", 40)]), "T"), ["40"]);
  assert.deepEqual(stored(startedOn(program(serviceWork()), [integer("p", 40)]), "T"), [null]);
});

test("each instance's job takes the priority evaluated in its own scope occurrence, staged or stood", () => {
  const looped = (marks: Json, own: Json | null): Program => decoded(withOptions(task(activity("T", "manual", {
    multiInstance: loop({ count: { cardinality: { count: { literal: { value: { kind: "integer", value: 2 } } } } }, inputDataItem: null, outputDataItem: null, ...marks }),
    priorities: priorities(own),
  }))(base()), { multiInstanceCounters: "cibLocals" }));
  const counter = computed(variable("loopCounter"));
  assert.deepEqual(stored(startedOn(looped({ asyncBefore: true }, counter)), "T"), ["0", "1"]);
  assert.deepEqual(stored(startedOn(looped({ asyncAfter: true }, counter)), "T"), ["0", "1"]);
  assert.deepEqual(stored(startedOn(looped({ asyncBefore: true, mode: "sequential" }, counter)), "T"), ["0"]);
  assert.deepEqual(stored(startedOn(looped({ asyncBefore: true }, null)), "T"), [null, null]);
  const rolled = run(looped({ asyncBefore: true }, computed(variable("missing"))), null, start());
  assert.equal(rolled.ok, false);
});
