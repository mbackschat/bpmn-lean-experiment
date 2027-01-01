/**
 * The headers by which an answer of shared mode tells its age. A success can be older than the permitted age: the lists, the page of an
 * instance and the step metrics then answer with the last known state, and nothing but these headers says so for all of them alike.
 */
export const ProjectionFreshnessHttpHeader = {
  ObservedAfterEpochMs: "Bpmn-Projection-Observed-After-Epoch-Ms",
  NowEpochMs: "Bpmn-Projection-Now-Epoch-Ms",
  MaxAgeMs: "Bpmn-Projection-Max-Age-Ms",
} as const;

export type ProjectionFreshness = Readonly<{
  observedAfterEpochMs: number;
  /** The time of the answer by the same clock, so that whoever keeps it can count its age on without comparing two clocks. */
  nowEpochMs: number;
  maxAgeMs: number;
}>;

export type ProjectionRead<Value> = Readonly<{
  value: Value;
  freshness: ProjectionFreshness | null;
}>;

/** Validates and formats the exact public headers for a projection-backed success. */
export function projectionFreshnessResponseHeaders(
  value: ProjectionFreshness,
): Readonly<Record<string, string>> {
  const observedAfterEpochMs = requireSafeInteger(
    value.observedAfterEpochMs,
    "projection observed-after epoch",
    0,
  );
  const nowEpochMs = requireSafeInteger(value.nowEpochMs, "projection now epoch", 0);
  const maxAgeMs = requireSafeInteger(
    value.maxAgeMs,
    "projection maximum age",
    1,
  );
  return {
    [ProjectionFreshnessHttpHeader.ObservedAfterEpochMs]: String(observedAfterEpochMs),
    [ProjectionFreshnessHttpHeader.NowEpochMs]: String(nowEpochMs),
    [ProjectionFreshnessHttpHeader.MaxAgeMs]: String(maxAgeMs),
  };
}

/** What the headers of an answer tell of its age, `null` where there are none, as in local mode. */
export function decodeProjectionFreshness(headers: Pick<Headers, "get">): ProjectionFreshness | null {
  const told = [ProjectionFreshnessHttpHeader.ObservedAfterEpochMs, ProjectionFreshnessHttpHeader.NowEpochMs, ProjectionFreshnessHttpHeader.MaxAgeMs].map((name) => headers.get(name));
  if (told.every((text) => text === null)) return null;
  const [observedAfterEpochMs, nowEpochMs, maxAgeMs] = told.map((text) => text !== null && /^[0-9]{1,16}$/u.test(text) ? Number(text) : NaN);
  return {
    observedAfterEpochMs: requireSafeInteger(observedAfterEpochMs!, "projection observed-after epoch", 0),
    nowEpochMs: requireSafeInteger(nowEpochMs!, "projection now epoch", 0),
    maxAgeMs: requireSafeInteger(maxAgeMs!, "projection maximum age", 1),
  };
}

function requireSafeInteger(
  value: number,
  label: string,
  minimum: number,
): number {
  if (!Number.isSafeInteger(value) || value < minimum) {
    throw new TypeError(`${label} must be a safe integer at least ${minimum}`);
  }
  return value;
}
