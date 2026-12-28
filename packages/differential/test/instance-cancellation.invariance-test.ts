/**
 * An operator can end a running instance in every state (CIB-EXT-0077): every single-instance scenario of the corpus is
 * cancelled once after its start and after each later input that commits and leaves it running. Each cancellation
 * commits, begins nothing, ends what it ends as cancelled, and leaves the root scope alone with no occurrence and no open
 * work. So a feature whose state the cancellation does not clear, or that adds a gate to it, fails here through its own
 * scenarios. A population scenario is left out and counted: its instances hold the same kinds of state.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  decodeProgram, encodeState, firingStimulusFromJson, runStep, type JsonValue, type Program, type State,
} from "@bpmn-lean/kernel";
import { admit } from "@bpmn-lean/kernel/admission";

import { DiscoveredKind, discoverScenarios, readSourceFor } from "./scenario-discovery.ts";

/** `raw` run on `state` as the scenario runner runs it, or `null` for a stimulus the codec refuses. */
function taken(program: Program, state: State | null, raw: JsonValue) {
  const decoded = firingStimulusFromJson(raw);
  if (!decoded.ok) return null;
  const [, input, firing] = decoded.value;
  return runStep(program, state, input, firing);
}

/** Why the cancellation of the root instance `processInstanceId` in `state` is not a clean end, `null` when it is. */
function flaw(program: Program, state: State, processInstanceId: JsonValue): string | null {
  const outcome = taken(program, state, { kind: "cancelInstance", commandId: "operator", processInstanceId, externallyTerminated: true });
  if (outcome === null || !outcome.ok) return `refused: ${JSON.stringify(outcome?.failure)}`;
  const after = outcome.value;
  const { openItems, occurrences, scopes, slots } = encodeState(after);
  const left = [openItems, occurrences, slots.parked, slots.held, slots.multiInstances, slots.compensation.runs].map((list) => list.length);
  if (after.status !== "cancelled" || scopes.length !== 1 || left.some((count) => count > 0)) return `${after.status} with ${left.join(", ")} left`;
  const wrong = after.journal.some(({ started, ended }) => started.length > 0 || ended.some(([, terminal]) => terminal !== "cancelled"));
  return wrong ? "something began or ended otherwise" : null;
}

test("every state a scenario of the corpus rests in can be cancelled, which leaves nothing of it open", async (context) => {
  const counts = { scenarios: 0, cancellations: 0, populations: 0, notDeployed: 0 };
  const flaws: string[] = [];
  const startedAt = performance.now();
  for (const { kind, relativePath, document } of await discoverScenarios()) {
    if (kind === DiscoveredKind.PopulationScenario) {
      counts.populations += 1;
      continue;
    }
    const read = await readSourceFor(relativePath, document.bpmn, document.profile);
    const program = read.kind === "read" ? decodeProgram(read.program as JsonValue) : null;
    if (program === null || !program.ok || admit(program.value) !== null) {
      counts.notDeployed += 1;
      continue;
    }
    counts.scenarios += 1;
    let state: State | null = null;
    const { instanceId } = document.stimuli[0] as Readonly<{ instanceId: JsonValue }>;
    for (const [index, raw] of document.stimuli.entries()) {
      const outcome = taken(program.value, state, raw as JsonValue);
      if (outcome === null || !outcome.ok) continue;
      state = outcome.value;
      if (state.status !== "running") break;
      counts.cancellations += 1;
      const found = flaw(program.value, state, instanceId);
      if (found !== null) flaws.push(`${relativePath} after input ${String(index + 1)}: ${found}`);
    }
  }
  context.diagnostic(`${JSON.stringify(counts)} in ${String(Math.round(performance.now() - startedAt))} ms`);
  assert.deepEqual(flaws, []);
  assert.ok(counts.scenarios > counts.notDeployed && counts.cancellations > counts.scenarios, JSON.stringify(counts));
});
