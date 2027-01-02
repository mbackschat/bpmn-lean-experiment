/**
 * The State codec's oracle (owner decision 2026-12-12): the codec is TypeScript-only, so no Lean module pairs it (guard 8's
 * named exemption), and this file stands in for the pair. Every committed state a single-instance corpus scenario
 * produces survives `decodeState(program, encodeState(state))` unchanged, in canonical form, and a wire type that stops
 * covering a State field fails the type check. A population scenario holds its instances' states inside the population run,
 * which exposes none, so its states are not reached here; the host's population tests carry them through the same codec.
 */
import assert from "node:assert/strict";
import { after, test } from "node:test";

// guard-exception(16): harness: the TypeScript State codec's round trip (guard 8's exemption); `runStep` only makes states.
import {
  FailureTag, decodeProgram, decodeState, encodeState, firingStimulusFromJson, runStep,
  type Program, type State, type WireState,
} from "@bpmn-lean/kernel";
import { firstValueDisagreement } from "@bpmn-lean/differential";
import { withScriptResults } from "@bpmn-lean/temporal-host/testing";
import type { JsonValue } from "@bpmn-lean/temporal-host/host";

import { scriptTimeoutMs } from "./pipeline-target-support.ts";
import { DiscoveredKind, discoverScenarios, scenarioKernelInput } from "./scenario-discovery.ts";

type Same<A, B> = (<T>() => T extends A ? 1 : 2) extends (<T>() => T extends B ? 1 : 2) ? true : false;
const holds = <T extends true>(): T | undefined => undefined;

/**
 * The State fields the wire omits: the closure's transient families, empty at every commit and refused by the encoder
 * when they are not, and the indexes `restoreIndexes` derives from the families that travel. A field added to State
 * lands on the wire unless it is listed here, where the list must change in the same commit as `encodeState`.
 */
type Omitted =
  | "queuedTokens" | "queuedSignals" | "outboxes" | "transitions" | "offerRounds" | "batchTokens" | "batchSignals" | "batchIntents"
  | "issuing" | "issueNext" | "issued" | "busyCount" | "idled" | "idleSeed" | "tokensIn" | "owners" | "attached" | "elements" | "reachIn"
  | "reporting" | "offerSeed" | "calledIn" | "leftInstances" | "refs" | "transients";
/** The slot families the wire omits: the closure's marks and the indexes the runs and the parked arrivals determine. */
type OmittedSlots = "parkedIndex" | "parkedBy" | "touchedBodies";
type OmittedCompensation = "holders" | "resumes" | "triggers" | "touchedRuns" | "touchedRetained" | "retainedIn";

type Wire = WireState;
type WireSlots = Wire["slots"];
type WireCompensation = WireSlots["compensation"];

/** The keys a wire type holds as a raw keyed family (`OrderedMap`), which the codec must write as its list view. */
type RawKeyed<T> = {
  [K in keyof T]: [NonNullable<T[K]>] extends [{ readonly key: unknown; readonly left: unknown; readonly right: unknown }] ? K : never
}[keyof T];

export const coverage = [
  holds<Same<keyof Wire | Omitted, keyof State>>(),
  holds<Same<keyof Wire & Omitted, never>>(),
  holds<Same<keyof WireSlots | OmittedSlots, keyof State["slots"]>>(),
  holds<Same<keyof WireCompensation | OmittedCompensation, keyof State["slots"]["compensation"]>>(),
  holds<Same<RawKeyed<Wire> | RawKeyed<WireSlots> | RawKeyed<WireCompensation>, never>>(),
];

/**
 * `value` with every keyed family's tree written as its entries in key order: a decode builds a balanced tree whose shape
 * differs from the one the inserts built, while the content is what the codec must keep.
 */
function canonical(value: unknown): unknown {
  if (Array.isArray(value)) return value.map(canonical);
  if (value === null || typeof value !== "object") return value;
  const node = value as Record<string, unknown>;
  if (["key", "value", "left", "right", "height", "size"].every((field) => field in node) && Object.keys(node).length === 6) {
    const entries: unknown[] = [];
    const walk = (at: unknown): void => {
      if (at === null) return;
      const tree = at as Record<string, unknown>;
      walk(tree["left"]);
      entries.push([canonical(tree["key"]), canonical(tree["value"])]);
      walk(tree["right"]);
    };
    walk(node);
    return { entries };
  }
  return Object.fromEntries(Object.entries(node).map(([field, entry]) => [field, canonical(entry)]));
}

const wireValue = (value: unknown): JsonValue => JSON.parse(JSON.stringify(value)) as JsonValue;

/** The states a scenario's stimuli commit, in order, as `Kernel.Run.execute` steps them: a rejected input leaves the state, any other failure ends the run. */
function committedStates(program: Program, stimuli: readonly unknown[]): State[] {
  const states: State[] = [];
  let state: State | null = null;
  for (const item of stimuli) {
    const decoded = firingStimulusFromJson(item);
    if (!decoded.ok) throw new Error(decoded.refusal);
    const [, input, firing] = decoded.value;
    const outcome = runStep(program, state, input, firing);
    if (outcome.ok) {
      state = outcome.value;
      states.push(state);
    } else if (outcome.failure.tag !== FailureTag.Rejected) break;
  }
  return states;
}

const scenarios = (await discoverScenarios()).filter((scenario) => scenario.kind === DiscoveredKind.Scenario);

let roundTripped = 0;
after(() => {
  assert.ok(roundTripped > 0, "no committed state reached the codec");
  console.log(`state-codec: ${roundTripped} committed states of ${scenarios.length} scenarios`);
});

/** A committed state with a standing occurrence, from the first scenario that commits one, with its program. */
let marking: { program: Program; state: State } | null = null;

test("the failed-end marks (State.endRaised) travel on the wire in key order, and a list out of key order is refused", async () => {
  // A mark lives only between an end listener's raise and the removal that cancels its occurrence, so no committed corpus
  // state carries one; the wire form is checked on a mark set on the wire itself.
  for (const scenario of scenarios) {
    if (marking !== null) break;
    if (scenario.kind !== DiscoveredKind.Scenario) continue;
    const input = await scenarioKernelInput(scenario.relativePath, scenario.document.bpmn, scenario.document.profile);
    if (input.kind === "refused") continue;
    const programJson = wireValue(input.program);
    const document = withScriptResults(programJson, wireValue(scenario.document), { timeoutMs: scriptTimeoutMs }) as { stimuli: unknown[] };
    const program = decodeProgram(programJson);
    assert.ok(program.ok);
    const state = committedStates(program.value, document.stimuli).find((committed) => encodeState(committed).occurrences.length > 0);
    if (state !== undefined) marking = { program: program.value, state };
  }
  assert.ok(marking !== null, "no committed state holds an occurrence");
  const { program, state } = marking;
  const wire = encodeState(state);
  const id = wire.occurrences[0]!.id;
  assert.deepEqual(encodeState(decodeState(program, { ...wire, endRaised: [id] })).endRaised, [id]);
  assert.throws(() => decodeState(program, { ...wire, endRaised: [id, id] }), /state-decode-unsorted: endRaised/);
});

for (const scenario of scenarios) {
  if (scenario.kind !== DiscoveredKind.Scenario) continue;
  test(`a committed state of ${scenario.relativePath} survives the codec`, async () => {
    const input = await scenarioKernelInput(scenario.relativePath, scenario.document.bpmn, scenario.document.profile);
    if (input.kind === "refused") return;
    const programJson = wireValue(input.program);
    const document = withScriptResults(programJson, wireValue(scenario.document), { timeoutMs: scriptTimeoutMs }) as { stimuli: unknown[] };
    const program = decodeProgram(programJson);
    assert.ok(program.ok);
    for (const state of committedStates(program.value, document.stimuli)) {
      roundTripped += 1;
      const encoded = encodeState(state);
      const carried = decodeState(program.value, encoded);
      // The wire carries neither the last input's journal nor its intents, which the host published when it committed; the
      // decode widens the offer seed to every parked arrival's scope occurrence (`restoreIndexes`), a seed no committed
      // state holds. The states are large, so they are compared at their first disagreement, never whole.
      const derived = { journal: [], intents: [], offerSeed: null };
      const first = firstValueDisagreement(canonical({ ...state, ...derived }), canonical({ ...carried, ...derived }), "state");
      assert.equal(first, null, `${scenario.relativePath} ${JSON.stringify(first, (_, value: unknown) => typeof value === "bigint" ? String(value) : value)}`);
      assert.equal(firstValueDisagreement(encoded, encodeState(carried), "wire"), null);
    }
  });
}
