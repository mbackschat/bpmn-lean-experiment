/**
 * PD2 (T13): the host view's journal publishes only public fields. A transition names its cause, the element it acted
 * on, the occurrences it began and ended and the process instances it began; a begun occurrence its key, its parent's
 * key and source type; an idle cause nothing more. The kernel's scope-occurrence ordinals (`owner`, `idle.scope`) are internal identities, so a consumer that stored them
 * would bind to numbering the kernel may change. It runs through lean-paired.ts, so the Lean kernel answers it too.
 *
 * DC12's in-closure identities: an identity issued inside a closure is keyed by its issuing unit until the commit
 * compacts it, so a host view taken before the compaction would publish a pending activation, a pending position or a
 * unit key. The second half walks every published field of a run whose first closure begins five occurrences, by the
 * shape in `in-closure-shape.ts`, which `flow-witness-mutations.test.ts` checks against an identity captured mid-closure.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { runHostView } from "./lean-paired.ts";

import { activity, base, end, envelope, flow, gateway, model, serviceWork, start, userWork, wired } from "./admission-refusal-support.ts";
import { assertPublishesNoInClosureIdentity, issueKeyText, sampleFreshIssue, sampleUnitKey } from "./in-closure-shape.ts";

type Json = Record<string, any>;

/** `Start → Review` (a User Task) `→ End`: the completion ends the instance, so its journal holds an idle cause. */
function review(): Json {
  const begin = start("Start");
  (begin.start as Json).payload.outgoing = ["To_Review"];
  const finish = end("End");
  (finish.event as Json).payload.incoming = ["To_End"];
  return {
    ...base(),
    elements: [begin, activity("Review", userWork(), envelope({ incoming: ["To_Review"], outgoing: ["To_End"] })), finish],
    flows: [flow("To_Review", "Start", "Review"), flow("To_End", "Review", "End")],
  };
}

const scenario = {
  stimuli: [
    { kind: "start", commandId: "start", instanceId: "I", variables: [] },
    {
      kind: "command", commandId: "review", occurrence: { processInstanceId: "I", elementId: "Review", activation: 1 },
      action: { kind: "completeUserTask", values: [] },
    },
  ],
};

test("the journal publishes no internal scope-occurrence ordinal", () => {
  const run = runHostView(review(), scenario) as Json;
  const journal = (run.hostViews as Json[]).flatMap((view) => view.journal as Json[]);
  assert.ok(journal.some((transition) => transition.cause.kind === "idle"), "the run ends through an idle cause");
  journal.forEach((transition, index) => {
    // The start's first micro-step also journals the root instance's record (S13 (1)), whose fields are all public.
    const keys = index === 0 ? ["cause", "element", "ended", "instances", "started"] : ["cause", "element", "ended", "started"];
    assert.deepEqual(Object.keys(transition).sort(), keys, JSON.stringify(transition));
    for (const fact of transition.started as Json[]) assert.deepEqual(Object.keys(fact).sort(), ["occurrence", "parent", "sourceType"]);
    if (transition.cause.kind === "idle") assert.deepEqual(transition.cause, { kind: "idle" });
  });
});

/**
 * `Start → Fork` (Parallel) into the User Tasks `Review` and `Approve` and the Service Task `Score`, each to an End of its
 * own: the start's closure begins `Start`, `Fork`, `Review`, `Approve` and `Score` before one commit, so every one of
 * them is identified in-closure at some point of it.
 */
function fork(): Json {
  return wired(model([
    start("Start"), gateway("Fork", "parallel"), activity("Review", userWork()), activity("Approve", userWork()),
    activity("Score", serviceWork()), end("EndReview"), end("EndApprove"), end("EndScore"),
  ], [
    flow("To_Fork", "Start", "Fork"), flow("To_Review", "Fork", "Review"), flow("To_Approve", "Fork", "Approve"),
    flow("To_Score", "Fork", "Score"), flow("From_Review", "Review", "EndReview"), flow("From_Approve", "Approve", "EndApprove"),
    flow("From_Score", "Score", "EndScore"),
  ])(base()));
}

const at = (elementId: string) => ({ processInstanceId: "I", elementId, activation: 1 });

const forkScenario = {
  stimuli: [
    { kind: "start", commandId: "start", instanceId: "I", variables: [] },
    { kind: "command", commandId: "review", occurrence: at("Review"), action: { kind: "completeUserTask", values: [] } },
    { kind: "command", commandId: "approve", occurrence: at("Approve"), action: { kind: "completeUserTask", values: [] } },
    { kind: "effectResult", commandId: "score", occurrence: at("Score"), outcome: { kind: "success", outputs: [] } },
  ],
};

test("a closure that begins several occurrences publishes no in-closure identity in any host view", () => {
  const run = runHostView(fork(), forkScenario) as Json;
  const views = run.hostViews as Json[];
  assert.equal(views.length, forkScenario.stimuli.length, "every input commits");
  const begun = (views[0]?.journal as Json[]).flatMap((transition) => transition.started as Json[]).map((fact) => fact.occurrence.elementId);
  assert.deepEqual(begun, ["Start", "Fork", "Review", "Approve", "Score"], "the first closure begins its five occurrences before its commit");
  assertPublishesNoInClosureIdentity(run);
  assert.equal(views.at(-1)?.status, "completed", "the run reaches its end through the last input");
});

/** `run` with its first view's first open wait publishing `leaked` as its activation, as a host view that exposed it would. */
function leakingActivation(run: Json, leaked: unknown): Json {
  const copy = structuredClone(run);
  copy.hostViews[0].openWaits[0].id.activation = leaked;
  return copy;
}

/** `run` with its first view's journal holding a transition whose cause names `flow`. */
function leakingFlow(run: Json, flow: string): Json {
  const copy = structuredClone(run);
  copy.hostViews[0].journal[0].cause = { kind: "arrive", flow };
  return copy;
}

test("a host view that exposes an in-closure identity fails the assertion", () => {
  const run = runHostView(fork(), forkScenario) as Json;
  assert.doesNotThrow(() => assertPublishesNoInClosureIdentity(run), "the control run publishes none");
  const leaks: ReadonlyArray<readonly [string, Json, RegExp]> = [
    ["a pending activation", leakingActivation(run, sampleFreshIssue(0)), /hostViews\[0\]\.openWaits\[0\]\.id\.activation: a pending issue/u],
    ["an activation that is no number", leakingActivation(run, "pending"), /openWaits\[0\]\.id\.activation: no committed activation number/u],
    ["a unit key", leakingActivation(run, sampleUnitKey), /openWaits\[0\]\.id\.activation: a unit key, a spine node/u],
    ["the text of a key naming a pending issue", leakingFlow(run, `6:Review#${issueKeyText(sampleFreshIssue(0))}/`),
      /journal\[0\]\.cause\.flow: the text of a key naming a pending issue/u],
  ];
  for (const [what, leaked, finding] of leaks) {
    assert.throws(() => assertPublishesNoInClosureIdentity(leaked), (error: unknown) => finding.test(String((error as Error).message)), `${what} is found`);
  }
});
