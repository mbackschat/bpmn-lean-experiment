/**
 * Seeded mutations of joins, implicit merges and splits, and race ownership that the retained CIB witnesses of
 * PC-CF-03, PC-CF-04, PC-CF-07 and PC-CF-08 must notice (ENGINEERING-POLICY "Red/green semantic workflow", step 6). Each
 * test runs its witnesses through `step` twice: with the registered hooks, which must agree with the retained evidence,
 * and with one realistic wrong account, which must disagree with at least one of them. A mutant wraps one hook, so it
 * stays outside the kernel's modules.
 *
 * The rows' acceptance names the mutants: lost multiplicity and an early join (PC-CF-03); a premature Inclusive join
 * (PC-CF-04; its opposite, waiting forever, is CIB-DEV-0002's and `flow-inclusive-join-activation.test.ts`'s); an
 * accidental join, deduplication and exclusive choice at an Activity with several incoming or outgoing flows (PC-CF-07);
 * wrong branch order, wrong join population and stale region ownership across the composition matrix (PC-CF-08). The
 * matrix witnesses write no name two branches race on, so the branch-order cell is noticed by the composed splits of
 * `split-branch-order` (CIB-OP-0016), whose evidence fixes which write is left.
 *
 * One mutant is read by the state, not by the retained answer: the keyed-container form of lost multiplicity, whose
 * oracle is the register's size law per writer (`parkedGrowth` below). The last test is no mutation: it anchors the
 * kernel unit tests' shape of an in-closure identity to one captured from the kernel mid-closure.
 */
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import path from "node:path";
import { test } from "node:test";

import {
  ComparisonKind,
  DifferentialTarget,
  compareTargetResults,
  foldSynchronousEffects,
} from "@bpmn-lean/differential";
// guard-exception(16): harness: the seeded hook and state mutants test that the retained witnesses notice them; the
// registered hooks' runs are corpus scenarios the behavior oracle pairs.
import {
  FailureTag, recorded, LeaveTag, decodeProgram, elementActivity, failureCode, failureName, hooks, leaveFlows, observationJson, occurrenceList,
  itemList, orderedEntries, parkedList, programElement, step, stimulusFromJson,
} from "@bpmn-lean/kernel";
import type { Failure, Outcome, Program, State } from "@bpmn-lean/kernel";

import { inClosureLeaks, issueKeyText, issuerLeadText, sampleFreshIssue, sampleUnitKey } from "../../kernel/test/in-closure-shape.ts";
import { projectRoot } from "./pipeline-target-support.ts";
import { readSourceFor } from "./scenario-discovery.ts";
import type { CanonicalResult, ScenarioDocument } from "./scenario-discovery.ts";

type Hooks = typeof hooks;
type Json = Record<string, any>;

type Witness = Readonly<{
  label: string;
  program: Program;
  stimuli: ReadonlyArray<readonly [string, unknown]>;
  evidence: CanonicalResult;
  synchronousAfter: ReadonlySet<string>;
  effectInputs: ReadonlySet<string>;
}>;

async function witness(directory: string, name: string): Promise<Witness> {
  const base = path.join("scenarios/open-rows", directory, name);
  const scenario = JSON.parse(await readFile(path.join(projectRoot, `${base}.scenario.json`), "utf8")) as ScenarioDocument;
  const stimuli = scenario.stimuli as ReadonlyArray<Json>;
  const evidence = JSON.parse(await readFile(path.join(projectRoot, `${base}.cibseven-evidence.json`), "utf8")) as Json;
  const read = await readSourceFor(`${base}.scenario.json`, scenario.bpmn, scenario.profile);
  assert.equal(read.kind, "read", JSON.stringify(read));
  const decoded = decodeProgram((read as Extract<typeof read, { kind: "read" }>).program);
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  return {
    label: `${directory}/${name}`,
    program: decoded.value,
    stimuli: stimuli.map((stimulus) => {
      const parsed = stimulusFromJson(stimulus);
      assert.ok(parsed.ok, parsed.ok ? "" : parsed.refusal);
      return parsed.value;
    }),
    evidence: evidence["result"] as CanonicalResult,
    synchronousAfter: new Set(((evidence["producerObservations"]?.["mappingExecutions"] ?? []) as Json[])
      .map((run) => run["afterCommandId"] as string)),
    effectInputs: new Set(stimuli.filter((stimulus) => stimulus["kind"] === "effectResult")
      .map((stimulus) => stimulus["commandId"] as string)),
  };
}

/** The canonical result of `run.ts`'s scenario runner under `mutant`. */
function run(subject: Witness, mutant: Hooks): CanonicalResult {
  const trace: Json[] = [{ kind: "deployment", outcome: "committed" }];
  let state: State | null = null;
  let shown: Json[] = [];
  let outcome = "committed";
  for (const [index, [commandId, input]] of subject.stimuli.entries()) {
    const stepped = step(mutant, subject.program, state, input as Parameters<typeof step>[3]);
    let failure: Failure;
    if (stepped.ok) {
      // As the runner does, a committed state whose observation fails fails its input.
      const observed = observationJson(subject.program, stepped.value);
      if (observed.ok) {
        state = stepped.value;
        shown = [observed.value as Json];
        trace.push({ kind: "command", commandId, outcome: "committed" }, ...shown);
        continue;
      }
      failure = observed.failure;
    } else failure = stepped.failure;
    const record = recorded(failure);
    if (!record.ok) throw new Error(record.error);
    trace.push({ kind: "command", commandId, outcome: failureName(record.value), code: failureCode(record.value) }, ...shown);
    if (record.value.tag !== FailureTag.Rejected || index === subject.stimuli.length - 1) {
      outcome = failureName(record.value);
      break;
    }
  }
  return JSON.parse(JSON.stringify({ outcome: { kind: "semantic", outcome }, trace })) as CanonicalResult;
}

function agrees(subject: Witness, mutant: Hooks): boolean {
  const folded = foldSynchronousEffects(run(subject, mutant), subject.evidence, {
    synchronousAfter: subject.synchronousAfter,
    effectInputs: subject.effectInputs,
  });
  return compareTargetResults(
    { target: DifferentialTarget.RetainedCibEvidence, result: subject.evidence },
    [{ target: DifferentialTarget.KernelTs, result: folded }],
  ).kind === ComparisonKind.Agreement;
}

/** The registered kernel agrees with every witness, and `mutant` disagrees with at least one. */
async function noticed(witnesses: ReadonlyArray<readonly [string, string]>, mutant: Hooks): Promise<void> {
  const subjects = await Promise.all(witnesses.map(([directory, name]) => witness(directory, name)));
  assert.deepEqual(subjects.filter((subject) => !agrees(subject, hooks)).map((subject) => subject.label), []);
  assert.ok(subjects.some((subject) => !agrees(subject, mutant)), "no witness notices the mutant");
}

const isActivity = (program: Program, id: string): boolean => {
  const element = programElement(program, id);
  return element !== null && elementActivity(element) !== null;
};

/** A converging gateway that treats the flow an arrival came on as its only incoming flow, so every arrival fires it. */
const joinOnArrival: Hooks = {
  ...hooks,
  arriveGateway: (ctx, header, payload, occurrence, state) =>
    hooks.arriveGateway(ctx, header,
      occurrence.incoming === null ? payload : { ...payload, incoming: [occurrence.incoming] }, occurrence, state),
};

test("PC-CF-03: a Parallel join that fires before every incoming flow holds a token is noticed", async () => {
  await noticed([
    ["parallel-region-compositions", "three-way-join-reverse-order"],
    ["parallel-region-compositions", "order-fulfilment-pick-first"],
  ], joinOnArrival);
});

test("PC-CF-03: a join that loses the tokens beyond its arity is noticed", async () => {
  // A join that takes at most one arrival per incoming flow and drops every later one, so the excess token of a flow
  // that delivered twice never waits at the join. An arrival's number is its activation's: one begun in the closure is
  // pending until the commit numbers it after the counter (KD5), so it counts as the counter and the join's pending
  // arrivals standing, the witnesses running one process instance.
  const lostMultiplicity: Hooks = {
    ...hooks,
    arriveGateway: (ctx, header, payload, occurrence, state) => {
      const committed = orderedEntries(state.activations).find(([slot]) => slot.processInstance === state.instanceId &&
        slot.element === occurrence.element && slot.role === occurrence.role)?.[1] ?? 0;
      const pending = occurrenceList(state.occurrences).filter((other) => other.element === occurrence.element && typeof other.activation !== "number");
      const arrival = typeof occurrence.activation === "number" ? occurrence.activation : committed + pending.length;
      return payload.incoming.length > 1 && arrival > payload.incoming.length
        ? hooks.arriveGateway(ctx, header, { ...payload, incoming: [], outgoing: [] }, occurrence, state)
        : hooks.arriveGateway(ctx, header, payload, occurrence, state);
    },
  };
  await noticed([["parallel-region-compositions", "duplicate-arrival-join-right-first"]], lostMultiplicity);
});

/**
 * The size of the parked map after each input of `subject`'s stimuli under `hooks`, as `run` steps them but reading the
 * `State` itself: a parked arrival publishes no observation, so the canonical answer cannot show the map.
 */
function parkedSizes(subject: Witness, under: Hooks): ReadonlyMap<string, number> {
  const sizes = new Map<string, number>();
  let state: State | null = null;
  for (const [commandId, input] of subject.stimuli) {
    const stepped = step(under, subject.program, state, input as Parameters<typeof step>[3]);
    assert.ok(stepped.ok, `${subject.label} ${commandId}: ${JSON.stringify(stepped)}`);
    state = stepped.value;
    sizes.set(commandId, parkedList(state.slots.parked).length);
  }
  return sizes;
}

/** How many entries the parked map gained at `commandId`, the input before it being the one named `before`. */
function parkedGrowth(subject: Witness, under: Hooks, before: string, commandId: string): number {
  const sizes = parkedSizes(subject, under);
  return (sizes.get(commandId) ?? NaN) - (sizes.get(before) ?? NaN);
}

test("PC-CF-03: a join whose parking overwrites the arrival standing at its key breaks the parked map's size law", async () => {
  // The keyed-container form of lost multiplicity, ported as the register's seeded witness for "Collections preserve
  // multiplicity" (`docs/REWRITE-2-PROPOSAL.md:877`): the size law per writer, an insert at an issued key grows the map
  // by exactly one. The witness is `left-pair-first`, the only retained one (a scan of every retained scenario,
  // 2026-12-05) where an arrival comes on a flow that already has a parked arrival in its scope: ReviewB's arrival on
  // `Flow_LeftJoin` while ReviewA's stands. It is the separating witness of CIB-DEV-0001, whose retained CIB answer
  // disagrees with the kernel by classification, so `noticed` cannot serve (its first assertion needs the registered
  // kernel to agree), and the two canonical answers are equal anyway, since a parked arrival is no open wait. The stimuli
  // are the witness's answer-free inputs; the oracle is the `State`.
  //
  // The seam is identity reuse. `park` itself replaces the entry at a present key (`state/summarized.ts`), but its one
  // caller, `join` in `feature/flow.ts`, skips it for an occurrence already parked (`offered`), so no public hook reaches
  // that replace. Handing the join the standing arrival's identity makes it read the arrival as a reoffer and park
  // nothing, which is the overwrite's effect on the map: the entry at the key is kept and no entry is added. A reoffer of
  // a parked arrival has its key standing already and is left alone. The arrival's own occurrence record stays, as the
  // kernel opened it before the hook ran.
  const overwritten: Hooks = {
    ...hooks,
    arriveGateway: (ctx, header, payload, occurrence, state) => {
      const standing = parkedList(state.slots.parked);
      const collides = standing.find((entry) => entry.scope === occurrence.scope && entry.flow === occurrence.incoming);
      return collides === undefined || standing.some((entry) => entry.occurrence === occurrence.id)
        ? hooks.arriveGateway(ctx, header, payload, occurrence, state)
        : hooks.arriveGateway(ctx, header, payload, { ...occurrence, id: collides.occurrence }, state);
    },
  };
  const subject = await witness("parallel-region-compositions", "duplicate-arrival-join-left-pair-first");
  const law = (under: Hooks): void =>
    assert.equal(parkedGrowth(subject, under, "s02-complete-ReviewA-1", "s03-complete-ReviewB-1"), 1,
      "the duplicate arrival's insert at its own key grows the parked map by one");
  law(hooks);
  assert.throws(() => law(overwritten), /0 !== 1/u);
});

test("PC-CF-04: an Inclusive join that fires while a selected branch can still reach it is noticed", async () => {
  await noticed([
    ["inclusive-join-compositions", "parallel-fed-join-a-then-b"],
    ["inclusive-join-compositions", "structured-regions-two-selected-credit-first"],
    ["inclusive-join-compositions", "scoped-join-counted-call-and-batch-reversed"],
  ], joinOnArrival);
});

/** An entry that ends its occurrence's begin with the state `outcome` gives, as a held entry does: no behaviour runs. */
const absorbed = (outcome: Outcome): ReturnType<Hooks["enterActivity"]> =>
  outcome.ok ? { ok: true, value: [outcome.value, null] } : outcome;

const merges = [["activity-split-merge", "review-split-both-flows"], ["activity-split-merge", "embedded-split-both-flows"]] as const;

test("PC-CF-07: an Activity whose second arrival joins the first is noticed", async () => {
  // The first arrival at an Activity with several incoming flows begins nothing and waits for a second one, as a join
  // would; the mutant remembers arrivals per run.
  const waiting = new Set<string>();
  const accidentalJoin: Hooks = {
    ...hooks,
    enterActivity: (ctx, header, payload, occurrence, state) => {
      const key = `${occurrence.scope}:${header.id}`;
      if (payload.envelope.incoming.length < 2 || waiting.delete(key)) {
        return hooks.enterActivity(ctx, header, payload, occurrence, state);
      }
      waiting.add(key);
      return absorbed(hooks.outflow(ctx, occurrence, leaveFlows([]), state));
    },
  };
  await noticed(merges, accidentalJoin);
});

test("PC-CF-07: an Activity that absorbs an arrival while it is already open is noticed", async () => {
  const deduplicated: Hooks = {
    ...hooks,
    enterActivity: (ctx, header, payload, occurrence, state) =>
      itemList(state.openItems).some((item) => item.element === header.id && item.scope === occurrence.scope)
        ? absorbed(hooks.outflow(ctx, occurrence, leaveFlows([]), state))
        : hooks.enterActivity(ctx, header, payload, occurrence, state),
  };
  await noticed(merges, deduplicated);
});

test("PC-CF-07: an Activity that takes only its first holding outgoing flow is noticed", async () => {
  const exclusiveChoice: Hooks = {
    ...hooks,
    select: (ctx, occurrence, leave, state) => {
      const selected = hooks.select(ctx, occurrence, leave, state);
      if (!selected.ok || selected.value.tag !== LeaveTag.Flows || !isActivity(ctx.program, occurrence.element)) return selected;
      return { ok: true, value: leaveFlows(selected.value.selected.slice(0, 1)) };
    },
  };
  await noticed(merges, exclusiveChoice);
});

const matrix = [
  ["gateway-composition-matrix", "exclusive-in-parallel-express-pack-first"],
  ["gateway-composition-matrix", "exclusive-in-parallel-standard-print-first"],
  ["gateway-composition-matrix", "parallel-in-inclusive-gift-and-insured"],
  ["gateway-composition-matrix", "parallel-in-inclusive-gift-only"],
  ["inclusive-join-compositions", "scoped-join-counted-all-selected"],
  ["inclusive-join-compositions", "loop-reentry-both-then-a-only"],
  ["event-race-compositions", "parallel-race-message-then-payment-late-timer"],
] as const;

test("PC-CF-08: a matrix join with the wrong population is noticed", async () => {
  await noticed(matrix, joinOnArrival);
});

test("PC-CF-08: a split that runs its branches in reverse declaration order is noticed", async () => {
  const reversed: Hooks = {
    ...hooks,
    outflow: (ctx, occurrence, leave, state) =>
      hooks.outflow(ctx, occurrence, leave.tag === LeaveTag.Flows ? leaveFlows([...leave.selected].reverse()) : leave, state),
  };
  await noticed([
    ...matrix,
    ["split-branch-order", "inclusive-split-both-selected"],
    ["split-branch-order", "nested-fork-all-branches"],
  ], reversed);
});

test("PC-CF-08: a delivery to an earlier region's race that settles the current one is noticed", async () => {
  // A delivery naming an activation no longer open is redirected to the latest open activation of the same element.
  const staleOwner: Hooks = {
    ...hooks,
    delivered: (ctx, data, state) => {
      const found = hooks.delivered(ctx, data, state);
      if (found.ok) return found;
      // A delivery runs against the committed state, whose activations are all numbered.
      const activations = itemList(state.openItems).filter((item) => item.element === data.occurrence.element)
        .flatMap((item) => occurrenceList(state.occurrences).filter((occurrence) => occurrence.id === item.id.occurrence))
        .flatMap((occurrence) => typeof occurrence.activation === "number" ? [occurrence.activation] : []);
      if (activations.length === 0) return found;
      return hooks.delivered(ctx, { ...data, occurrence: { ...data.occurrence, activation: Math.max(...activations) } }, state);
    },
  };
  await noticed([
    ["event-race-compositions", "scoped-race-retry-then-delivered"],
    ["event-race-compositions", "reply-race-repeated-previous-race-identity"],
  ], staleOwner);
});

test("an in-closure identity captured mid-closure from the kernel is what the unit tests' shape predicate flags", async () => {
  // `host-view-public-fields.test.ts` asserts that no host view publishes an in-closure identity, by a predicate and
  // samples built from the forms `state/key.ts` documents, since a kernel unit test cannot reach a mid-closure state
  // (guard 16). Here the start's closure of a fork into three User Tasks is stepped under a hook that records what each
  // arrival holds, as `lostMultiplicity` reads a pending activation: the real pending issues, the real key text and the
  // real unit key. The predicate must flag every one, and each sample must have the form of the real one, so the
  // predicate and its samples cannot both drift from the kernel and keep the unit test green.
  const subject = await witness("parallel-region-compositions", "three-way-join-reverse-order");
  const captured: Json[] = [];
  const capture: Hooks = {
    ...hooks,
    enterActivity: (ctx, header, payload, occurrence, state) => {
      captured.push({ id: occurrence.id, activation: occurrence.activation, position: occurrence.position, unit: state.issuing?.unit ?? null });
      return hooks.enterActivity(ctx, header, payload, occurrence, state);
    },
  };
  const [first] = subject.stimuli;
  assert.ok(first !== undefined);
  const started = step(capture, subject.program, null, first[1] as Parameters<typeof step>[3]);
  assert.ok(started.ok, JSON.stringify(started));
  assert.equal(captured.length, 3, "the closure begins the fork's three User Tasks before its one commit");
  const form = (value: Json): string[] => Object.entries(value).map(([name, entry]) => `${name}: ${typeof entry}`).sort();
  for (const real of captured) {
    assert.notEqual(typeof real["activation"], "number", "a begun occurrence's activation is pending in its closure");
    assert.notEqual(typeof real["position"], "number", "and so is the order position its identity names");
    assert.match(inClosureLeaks({ activation: real["activation"] }).join("\n"), /\$\.activation: a pending issue/u);
    assert.match(inClosureLeaks(real["position"]).join("\n"), /a pending issue/u);
    assert.match(inClosureLeaks(real["id"]).join("\n"), /the text of a key naming a pending issue/u);
    assert.match(inClosureLeaks(real["unit"]).join("\n"), /a unit key, a spine node/u);
    assert.deepEqual(form(real["activation"]), form(sampleFreshIssue(real["activation"].index)), "a sample issue has the real fields");
    assert.ok(real["activation"].issuer.startsWith(issuerLeadText(real["activation"])), "the sample's issuer lead is the kernel's");
    assert.ok(real["id"].includes(issueKeyText(real["position"])), "the sample's key text is the kernel's");
    assert.deepEqual(form(real["unit"]), form(sampleUnitKey), "the sample unit key has the real fields");
  }
});
