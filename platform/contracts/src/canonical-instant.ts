import { requireString } from "./decoder-primitives.js";
import { UndecodableValueError } from "./undecodable-value-error.js";

const canonicalUtc =
  /^[0-9]{4}-(?:0[1-9]|1[0-2])-(?:0[1-9]|[12][0-9]|3[01])T(?:[01][0-9]|2[0-3]):[0-5][0-9]:[0-5][0-9]\.[0-9]{3}Z$/u;

const lastPublicInstantMs = Date.parse("9999-12-31T23:59:59.999Z");

/**
 * The public form of a date that the engine names in milliseconds, `null` where it has none: the form ends with the year 9999, and
 * an engine's date can lie beyond any that JavaScript names, as one `P99999999D` from now does, which people write for never.
 */
export function publicInstant(epochMs: number): string | null {
  return epochMs <= lastPublicInstantMs ? new Date(epochMs).toISOString() : null;
}

/** Requires the exact `Date.prototype.toISOString` millisecond rendering of a real UTC instant. */
export function decodeCanonicalUtcInstant(
  value: unknown,
  label: string,
): string {
  const instant = requireString(value, label);
  if (!canonicalUtc.test(instant)) {
    throw new UndecodableValueError(`${label} must be a canonical UTC instant`);
  }
  const milliseconds = Date.parse(instant);
  if (
    !Number.isFinite(milliseconds) ||
    new Date(milliseconds).toISOString() !== instant
  ) {
    throw new UndecodableValueError(`${label} must be a canonical UTC instant`);
  }
  return instant;
}
