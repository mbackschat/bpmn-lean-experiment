import type { ValueDisagreement } from "./structural-diff.js";
import { compareCanonicalStrings, firstValueDisagreement, isJsonRecord } from "./structural-diff.js";

/**
 * A canonical result (`contracts/schemas/canonical-result.schema.json`) as the comparator reads it: the outcome and
 * the trace's observation kinds; every other member is compared structurally.
 */
export type CanonicalResult = Readonly<{
  outcome: unknown;
  trace: ReadonlyArray<Readonly<{ kind: string }>>;
}>;

export enum DifferentialTarget {
  RetainedCibEvidence = "retainedCibEvidence",
  Kernel = "kernel",
  KernelTs = "kernelTs",
  Temporal = "temporal",
}

export enum ComparisonKind {
  Agreement = "agreement",
  Disagreement = "disagreement",
  Refused = "refused",
}

export enum DisagreementKind {
  Outcome = "outcome",
  TraceLength = "traceLength",
  ObservationKind = "observationKind",
  ObservationValue = "observationValue",
}

export type TargetScenarioResult = Readonly<{
  target: DifferentialTarget;
  result: CanonicalResult;
}>;

export type ScenarioDisagreement =
  | Readonly<
      {
        kind: DisagreementKind.Outcome;
      } & ValueDisagreement
    >
  | Readonly<{
      kind: DisagreementKind.TraceLength;
      expectedLength: number;
      actualLength: number;
    }>
  | Readonly<{
      kind: DisagreementKind.ObservationKind;
      observationIndex: number;
      expected: string;
      actual: string;
    }>
  | Readonly<
      {
        kind: DisagreementKind.ObservationValue;
      } & ValueDisagreement
    >;

type Agreement = Readonly<{
  kind: ComparisonKind.Agreement;
  targets: ReadonlyArray<DifferentialTarget>;
}>;

type Disagreement = Readonly<{
  kind: ComparisonKind.Disagreement;
  referenceTarget: DifferentialTarget;
  candidateTarget: DifferentialTarget;
  disagreement: ScenarioDisagreement;
}>;

/**
 * A result whose outcome is a harness or infrastructure failure makes no semantic claim, so it is refused before
 * anything is compared: two such results would otherwise compare as agreement.
 */
type Refused = Readonly<{
  kind: ComparisonKind.Refused;
  target: DifferentialTarget;
  outcome: unknown;
}>;

export type Comparison = Agreement | Disagreement | Refused;

/** Both targets transcribe the same kernel, so only they share the kernel's stable codes and variable scopes. */
const kernelTargets: ReadonlySet<DifferentialTarget> = new Set([DifferentialTarget.Kernel, DifferentialTarget.KernelTs]);

/**
 * What two targets both observe beyond the shared canonical result: the kernel-only fields when both are kernels; and,
 * when one is retained CIB evidence, the CIB observation boundary: no field the observation policy classifies
 * `not-claimed` (`unclaimed`), and a root List of Strings in the legacy `stringList` kind (CIB-OP-0015).
 */
type Observed = Readonly<{ kernelFields: boolean; cibEvidence: boolean }>;

type OpenWaitKey = readonly [string, string, number, string, string];

/** The schema's canonical key; an absent `role`, the element's own counter, reads as the empty string, so it sorts first. */
function openWaitKey(wait: unknown): OpenWaitKey {
  const record = isJsonRecord(wait) ? wait : {};
  const id = isJsonRecord(record["id"]) ? record["id"] : {};
  const detail = isJsonRecord(record["detail"]) ? record["detail"] : {};
  return [String(id["processInstanceId"]), String(id["elementId"]), Number(id["activation"]), String(id["role"] ?? ""), String(detail["kind"])];
}

function compareOpenWaits(left: unknown, right: unknown): number {
  const [a, b] = [openWaitKey(left), openWaitKey(right)];
  return compareCanonicalStrings(a[0], b[0]) || compareCanonicalStrings(a[1], b[1]) || a[2] - b[2] ||
    compareCanonicalStrings(a[3], b[3]) || compareCanonicalStrings(a[4], b[4]);
}

/**
 * The comparable form of one observation. Open waits are sorted by the schema's canonical key, since their order is not
 * a semantic claim. Three fields are compared only when both targets are kernels: a command's or deployment's `code`,
 * kernel-internal, a state's non-root variable `scopes`, beyond the CIB Seven projection's observation boundary, and the
 * Signal `broadcasts` an input threw to the population, which a host publishes rather than observes in the instance.
 * A target without them, retained CIB Seven evidence among them, omits them.
 */
function comparable(observation: unknown, observed: Observed): unknown {
  if (!isJsonRecord(observation)) return observation;
  const { code, scopes, broadcasts, ...rest } = (observed.cibEvidence ? unclaimed(observation) : observation) as
    Readonly<Record<string, unknown>>;
  const kept: Readonly<Record<string, unknown>> = observed.kernelFields
    ? {
      ...rest, ...(code === undefined ? {} : { code }), ...(scopes === undefined ? {} : { scopes }),
      ...(broadcasts === undefined ? {} : { broadcasts }),
    }
    : rest;
  const variables = kept["variables"];
  const rooted = observed.cibEvidence && Array.isArray(variables) ? { ...kept, variables: cibBindings(variables) } : kept;
  const waits = rooted["openWaits"];
  return Array.isArray(waits)
    ? { ...rooted, openWaits: waits.map((wait) => comparableWait(wait, observed)).sort(compareOpenWaits) }
    : rooted;
}

/** A record without the named members. */
function without(record: Readonly<Record<string, unknown>>, members: ReadonlyArray<string>): Readonly<Record<string, unknown>> {
  return Object.fromEntries(Object.entries(record).filter(([member]) => !members.includes(member)));
}

/**
 * The members of a value, by its `kind`, that no CIB observation holds: an Integer's Java class, which the runner hands
 * over but observes none of (CIB-CFG-0009), a typed null's type, which it refuses as input and observes as an untyped
 * null, a Double's or a Date's payload, whose host carrier fails its projection, and an opaque value's type, digest
 * and size, which the runner does not project (R-N6, CIB-LIM-0196).
 */
const unobservedValueMembers: ReadonlyMap<unknown, ReadonlyArray<string>> = new Map([
  ["integer", ["carrier"]], ["null", ["carrier", "type"]], ["double", ["bits"]], ["date", ["epochMs"]],
  ["opaque", ["type", "digest", "size"]],
]);

/**
 * The members of a wait detail, by its `kind`, that the runner writes only at the kernel's default: an effect's arguments,
 * which the asynchronous continuation has not mapped yet (CIB-OP-0013), and its Send descriptor; a Signal's reference,
 * as CIB addresses a Signal by name; a Message's correlation criteria and a Conditional's last value, which CIB's
 * subscription does not expose; an incident's Timer subject, which no projected wait has; and a User Task's owner,
 * delegation and own variables, which the runner does not map from `updateUserTask` (R-N4, CIB-EXT-0065).
 */
const unobservedDetailMembers: ReadonlyMap<unknown, ReadonlyArray<string>> = new Map([
  ["effect", ["arguments", "send"]], ["signal", ["signalRef"]], ["message", ["criteria", "messageName"]],
  ["conditional", ["lastValue"]], ["incident", ["timer", "cause"]], ["userTask", ["owner", "delegationState", "locals"]],
]);

/** A value tree, at every depth, without the members of each value its kind lists in `unobservedValueMembers`. */
function observedValue(json: unknown): unknown {
  if (Array.isArray(json)) return json.map(observedValue);
  if (!isJsonRecord(json)) return json;
  const kept = without(json, unobservedValueMembers.get(json["kind"]) ?? []);
  return Object.fromEntries(Object.entries(kept).map(([member, value]) => [member, observedValue(value)]));
}

/**
 * An open wait without the members no CIB observation holds: the called definition's tenant and digest. Its `role` is
 * claimed, as the runner tells a continuation job's wait from its element's (CIB-OP-0008).
 */
function observedWait(wait: unknown): unknown {
  if (!isJsonRecord(wait)) return wait;
  const definition = isJsonRecord(wait["definition"]) ? { definition: without(wait["definition"], ["tenant", "sourceSha256"]) } : {};
  const detail = wait["detail"];
  if (!isJsonRecord(detail)) return { ...wait, ...definition };
  const effect = detail["kind"] === "incident" && isJsonRecord(detail["effect"])
    ? { effect: without(detail["effect"], ["arguments", "send"]) }
    : {};
  return { ...wait, ...definition, detail: { ...without(detail, unobservedDetailMembers.get(detail["kind"]) ?? []), ...effect } };
}

/**
 * A state as retained CIB evidence can hold it: without every field the [observation policy](../../../docs/CIB-OBSERVATION-POLICY.md)
 * classifies `not-claimed`, which the runner writes only at the kernel's default or never, so the kernel's value is no
 * CIB fact; kernels and Temporal still compare each of them. The state's `failure` is one: the runner never projects a
 * `failed` status, which `status` still separates. `scopes` and `broadcasts` are kernel-only and dropped by the caller.
 */
function unclaimed(state: Readonly<Record<string, unknown>>): unknown {
  const observed = observedValue(without(state, ["failure"])) as Readonly<Record<string, unknown>>;
  const waits = observed["openWaits"];
  return Array.isArray(waits) ? { ...observed, openWaits: waits.map(observedWait) } : observed;
}

/** One observation as retained CIB Seven evidence observes it, the comparable form against such evidence. */
export function atCibBoundary(observation: unknown): unknown {
  return comparable(observation, { kernelFields: false, cibEvidence: true });
}

/**
 * Root bindings as the CIB runner projects them: Java stores the legacy `stringList` kind and a structured `list` of
 * Strings as the same ArrayList, so the runner spells every root List of Strings, the empty one included, as
 * `stringList` (CIB-OP-0015). A nested List keeps its kind.
 */
function cibBindings(bindings: ReadonlyArray<unknown>): ReadonlyArray<unknown> {
  return bindings.map((binding) => {
    if (!isJsonRecord(binding) || !isJsonRecord(binding["value"])) return binding;
    const value = binding["value"];
    const items = value["value"];
    const strings = value["kind"] === "list" && Array.isArray(items) &&
      items.every((item) => isJsonRecord(item) && item["kind"] === "string");
    return strings ? { ...binding, value: { kind: "stringList", value: items.map((item) => (item as Readonly<Record<string, unknown>>)["value"]) } } : binding;
  });
}

/**
 * A Human Task's candidate users and groups are multisets: CIB Seven lists its candidate identity links in no stable
 * order (two runs of one scenario in one engine differ), so the order is no semantic claim.
 */
function comparableWait(wait: unknown, observed: Observed): unknown {
  if (!isJsonRecord(wait) || !isJsonRecord(wait["detail"])) return wait;
  const detail = wait["detail"];
  if (detail["kind"] !== "userTask") return wait;
  const sorted = (list: unknown) => Array.isArray(list) ? [...list].map(String).sort(compareCanonicalStrings) : list;
  const inputs = detail["inputs"];
  return {
    ...wait,
    detail: {
      ...detail, candidateUsers: sorted(detail["candidateUsers"]), candidateGroups: sorted(detail["candidateGroups"]),
      ...(observed.cibEvidence && Array.isArray(inputs) ? { inputs: cibBindings(inputs) } : {}),
    },
  };
}

/**
 * The first disagreement in trace order: each step's kind, then its comparable value, then a step only one target
 * records, and the outcome last, as it summarizes the trace. Reporting the earliest step keeps the cause of a
 * divergence visible rather than the outcome or trace length it leads to.
 */
function compareScenarioResults(
  reference: CanonicalResult,
  candidate: CanonicalResult,
  observed: Observed,
): ScenarioDisagreement | null {
  for (const [index, expectedObservation] of reference.trace.slice(0, candidate.trace.length).entries()) {
    const actualObservation = candidate.trace[index]!;
    if (expectedObservation.kind !== actualObservation.kind) {
      return {
        kind: DisagreementKind.ObservationKind,
        observationIndex: index,
        expected: expectedObservation.kind,
        actual: actualObservation.kind,
      };
    }
    const observationDifference = firstValueDisagreement(
      comparable(expectedObservation, observed),
      comparable(actualObservation, observed),
      `trace[${index}]`,
    );
    if (observationDifference !== null) {
      return {
        kind: DisagreementKind.ObservationValue,
        ...observationDifference,
      };
    }
  }

  if (reference.trace.length !== candidate.trace.length) {
    return {
      kind: DisagreementKind.TraceLength,
      expectedLength: reference.trace.length,
      actualLength: candidate.trace.length,
    };
  }

  const outcomeDifference = firstValueDisagreement(
    reference.outcome,
    candidate.outcome,
    "outcome",
  );
  return outcomeDifference === null ? null : { kind: DisagreementKind.Outcome, ...outcomeDifference };
}

/**
 * Where a disagreement begins, as a path into the compared result: the differing field's path, a step's `kind`, or the
 * first step only one target records. A path names no value, so it moves only when the divergence does.
 */
export function disagreementLocation(disagreement: ScenarioDisagreement | ValueDisagreement): string {
  if (!("kind" in disagreement)) return disagreement.path;
  switch (disagreement.kind) {
    case DisagreementKind.TraceLength:
      return `trace[${Math.min(disagreement.expectedLength, disagreement.actualLength)}]`;
    case DisagreementKind.ObservationKind:
      return `trace[${disagreement.observationIndex}].kind`;
    case DisagreementKind.Outcome:
    case DisagreementKind.ObservationValue:
      return disagreement.path;
  }
}

export function compareTargetResults(
  reference: TargetScenarioResult,
  candidates: ReadonlyArray<TargetScenarioResult>,
): Comparison {
  const unclaimed = [reference, ...candidates].find(({ result }) => !isJsonRecord(result.outcome) || result.outcome["kind"] !== "semantic");
  if (unclaimed !== undefined) return { kind: ComparisonKind.Refused, target: unclaimed.target, outcome: unclaimed.result.outcome };
  const targets = [reference.target];
  for (const candidate of candidates) {
    const disagreement = compareScenarioResults(
      reference.result,
      candidate.result,
      {
        kernelFields: kernelTargets.has(reference.target) && kernelTargets.has(candidate.target),
        cibEvidence: reference.target === DifferentialTarget.RetainedCibEvidence ||
          candidate.target === DifferentialTarget.RetainedCibEvidence,
      },
    );
    if (disagreement !== null) {
      return {
        kind: ComparisonKind.Disagreement,
        referenceTarget: reference.target,
        candidateTarget: candidate.target,
        disagreement,
      };
    }
    targets.push(candidate.target);
  }
  return {
    kind: ComparisonKind.Agreement,
    targets,
  };
}

/** The inputs a CIB Seven evidence document records about delegates it ran inside another command. */
export type SynchronousEffects = Readonly<{
  /** Commands after which CIB recorded a delegate or Script Task execution (`producerObservations.mappingExecutions`). */
  synchronousAfter: ReadonlySet<string>;
  /** The scenario's effect-result inputs. */
  effectInputs: ReadonlySet<string>;
}>;

const commandIdOf = (observation: Readonly<{ kind: string }>): string | null => {
  const commandId = (observation as Readonly<Record<string, unknown>>)["commandId"];
  return observation.kind === "command" && typeof commandId === "string" ? commandId : null;
};

/** Whether `observation` is a state in which an effect wait is open. */
function awaitsEffect(observation: Readonly<{ kind: string }> | undefined): boolean {
  if (observation?.kind !== "state") return false;
  const waits = (observation as Readonly<Record<string, unknown>>)["openWaits"];
  return Array.isArray(waits) && waits.some((wait: unknown) => {
    const detail = isJsonRecord(wait) ? wait["detail"] : undefined;
    return isJsonRecord(detail) && detail["kind"] === "effect";
  });
}

/**
 * The candidate trace at the observation boundary of a synchronous CIB delegate (`CIB-OP-0002`, `CIB-OP-0003`,
 * `CIB-OP-0007`): CIB runs the delegate inside the command that reached it and exposes no state in between, while the
 * kernel opens an effect wait and takes the outcome as an input of its own. A committed effect input the reference never
 * observed, following a command after which the reference recorded a delegate run, is dropped with the open-effect state
 * before it, so the final observations of that command are compared; every other observation is kept, so any other gap
 * still fails as a trace disagreement. An input the kernel did not commit, or that no open effect awaited, is such a gap:
 * the kernel never ran what CIB ran there.
 */
export function foldSynchronousEffects(
  candidate: CanonicalResult,
  reference: CanonicalResult,
  { synchronousAfter, effectInputs }: SynchronousEffects,
): CanonicalResult {
  const observed = new Set(reference.trace.map(commandIdOf));
  const trace: Array<Readonly<{ kind: string }>> = [];
  let lastCommand: string | null = null;
  for (const observation of candidate.trace) {
    const commandId = commandIdOf(observation);
    const folds = commandId !== null && effectInputs.has(commandId) && !observed.has(commandId) &&
      lastCommand !== null && synchronousAfter.has(lastCommand) &&
      (observation as Readonly<Record<string, unknown>>)["outcome"] === "committed" && awaitsEffect(trace.at(-1));
    if (folds) {
      trace.pop();
      continue;
    }
    if (commandId !== null) lastCommand = commandId;
    trace.push(observation);
  }
  return { ...candidate, trace };
}
