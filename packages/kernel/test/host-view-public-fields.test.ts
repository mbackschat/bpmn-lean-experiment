/**
 * PD2 (T13): the host view's journal publishes only public fields. A transition names its cause, the element it acted
 * on and the occurrences it began and ended; a begun occurrence its key and source type; an idle cause nothing more. The
 * kernel's scope-occurrence ordinals (`owner`, `idle.scope`) are internal identities, so a consumer that stored them
 * would bind to numbering the kernel may change. It runs through lean-paired.ts, so the Lean kernel answers it too.
 *
 * DC12's in-closure identities: an identity issued inside a closure is keyed by its issuing unit until the commit
 * compacts it, so a host view taken before the compaction would publish a pending activation, a pending position or a
 * unit key. The second half walks every published field of a run whose first closure begins five occurrences.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { runHostView } from "./lean-paired.ts";

import { activity, base, end, envelope, flow, gateway, model, serviceWork, start, userWork, wired } from "./admission-refusal-support.ts";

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
  for (const transition of journal) {
    assert.deepEqual(Object.keys(transition).sort(), ["cause", "element", "ended", "started"], JSON.stringify(transition));
    for (const fact of transition.started as Json[]) assert.deepEqual(Object.keys(fact).sort(), ["occurrence", "sourceType"]);
    if (transition.cause.kind === "idle") assert.deepEqual(transition.cause, { kind: "idle" });
  }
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

/*
 * No predicate over an in-closure identity is exported at the package boundary: `freshIssue`, `occurrenceFresh` and
 * `scopeFresh` (`packages/kernel/src/state/key.ts`, `state/issue.ts`) are reachable only past the package entry, which
 * guard 16 forbids a kernel unit test, and a host view is JSON, which Lean's answer shares. So the shape is read off the
 * published tree, from the forms `key.ts` documents: a fresh issue (a pending activation, ordinal or order position) is
 * an object of `FreshIssue`'s fields, a unit key (the spine of a unit's ancestors) one of `UnitKey`'s with a bigint
 * fingerprint no JSON holds, and the text of a key that names a fresh issue holds `~<index>.<length>:<issuer>` with the
 * issuer's `<depth>.<16 hexadecimal digits>.<run>.` lead (`issueText`, `issuerText`).
 */
const freshIssueFields = ["depth", "high", "index", "issuer", "low", "middle", "run"];
const unitKeyFields = ["depth", "fingerprint", "jump", "parent", "root", "step"];
const pendingKeyText = /~\d+\.\d+:\d+\.[0-9a-f]{16}\.\d+\./u;

const hasFields = (value: object, fields: readonly string[]): boolean => fields.every((field) => Object.hasOwn(value, field));

/** Every in-closure identity `value` publishes, with its path, and every `activation` that is no committed number. */
function inClosureLeaks(value: unknown, where = "$"): string[] {
  if (typeof value === "bigint") return [`${where}: a bigint, the form of a unit key's fingerprint`];
  if (typeof value === "string") return pendingKeyText.test(value) ? [`${where}: the text of a key naming a pending issue`] : [];
  if (value === null || typeof value !== "object") return [];
  if (Array.isArray(value)) return value.flatMap((entry, index) => inClosureLeaks(entry, `${where}[${String(index)}]`));
  const found: string[] = [];
  if (hasFields(value, freshIssueFields)) found.push(`${where}: a pending issue (activation, ordinal or position)`);
  if (hasFields(value, unitKeyFields)) found.push(`${where}: a unit key, a spine node`);
  for (const [name, entry] of Object.entries(value)) {
    if (name === "activation" && !(Number.isInteger(entry) && (entry as number) >= 1)) found.push(`${where}.${name}: no committed activation number`);
    found.push(...inClosureLeaks(entry, `${where}.${name}`));
  }
  return found;
}

/** How many `activation` fields `value` publishes: the walk has reached what it checks. */
function activations(value: unknown): number {
  if (value === null || typeof value !== "object") return 0;
  if (Array.isArray(value)) return value.reduce<number>((sum, entry) => sum + activations(entry), 0);
  return Object.entries(value).reduce((sum, [name, entry]) => sum + (name === "activation" ? 1 : 0) + activations(entry), 0);
}

/** The assertion: the run publishes no in-closure identity, after it has reached the activations the walk checks. */
function assertPublishesNoInClosureIdentity(run: Json): void {
  assert.ok(activations(run) > 0, "the walk reaches the activations it checks");
  assert.deepEqual(inClosureLeaks(run), []);
}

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

// A fresh issue and its issuer as `key.ts` forms them (`freshIssueOf`, `issuerText`), the unit being the start input's.
const issuer = "1.00112233445566ff.0.I";
const pendingIssue = { issuer, index: 0, depth: 1, high: 0x001122, middle: 0x33445, low: 0x566ff, run: 0 };
const unitKey = { root: { tag: "input" }, step: { tag: "token", index: 0 }, parent: null, jump: null, depth: 1, fingerprint: 0x1122334455n };

test("a host view that exposes an in-closure identity fails the assertion", () => {
  const run = runHostView(fork(), forkScenario) as Json;
  assert.doesNotThrow(() => assertPublishesNoInClosureIdentity(run), "the control run publishes none");
  const leaks: ReadonlyArray<readonly [string, Json, RegExp]> = [
    ["a pending activation", leakingActivation(run, pendingIssue), /hostViews\[0\]\.openWaits\[0\]\.id\.activation: a pending issue/u],
    ["an activation that is no number", leakingActivation(run, "pending"), /openWaits\[0\]\.id\.activation: no committed activation number/u],
    ["a unit key", leakingActivation(run, unitKey), /openWaits\[0\]\.id\.activation: a unit key, a spine node/u],
    ["the text of a key naming a pending issue", leakingFlow(run, `6:Review#~0.${String(issuer.length)}:${issuer}/`),
      /journal\[0\]\.cause\.flow: the text of a key naming a pending issue/u],
  ];
  for (const [what, leaked, finding] of leaks) {
    assert.throws(() => assertPublishesNoInClosureIdentity(leaked), (error: unknown) => finding.test(String((error as Error).message)), `${what} is found`);
  }
});
