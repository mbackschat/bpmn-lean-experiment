import { UndecodableValueError } from "./undecodable-value-error.js";

export function requireObject(value: unknown, label: string): asserts value is object {
  if (value === null || typeof value !== "object" || Array.isArray(value)) {
    throw new UndecodableValueError(`${label} must be an object`);
  }
  const prototype = Object.getPrototypeOf(value);
  if (prototype !== Object.prototype && prototype !== null) {
    throw new UndecodableValueError(`${label} must be a plain object`);
  }
}

export function requireExactKeys(
  value: object,
  label: string,
  expectedKeys: ReadonlyArray<string>,
): void {
  const actual = Reflect.ownKeys(value);
  const expected = [...expectedKeys].sort();
  if (
    actual.length !== expected.length ||
    actual.some((key) => typeof key !== "string") ||
    actual.toSorted().some((key, index) => key !== expected[index])
  ) {
    throw new UndecodableValueError(`${label} must contain exactly its public fields`);
  }
}

/** The count of entries that a list lacks as their record is damaged; it is there exactly when there are any. */
export type UnnamedEntries = Readonly<{ unnamed?: number }>;

/** Requires exactly `expectedKeys` and, where the list lacks entries, their count `unnamed`, which it returns. */
export function requireListKeys(value: object, label: string, expectedKeys: ReadonlyArray<string>): UnnamedEntries {
  const lacksEntries = hasOwn(value, "unnamed");
  requireExactKeys(value, label, lacksEntries ? [...expectedKeys, "unnamed"] : expectedKeys);
  return lacksEntries ? { unnamed: requirePositiveSafeInteger(readOwn(value, "unnamed"), `${label}.unnamed`) } : {};
}

export function readOwn<Key extends string>(value: object, key: Key): unknown {
  if (!hasOwn(value, key)) {
    throw new UndecodableValueError(`missing required field ${key}`);
  }
  return value[key];
}

export function requireString(value: unknown, label: string): string {
  if (typeof value !== "string") {
    throw new UndecodableValueError(`${label} must be a string`);
  }
  return value;
}

export function requireNonemptyString(value: unknown, label: string): string {
  const decoded = requireString(value, label);
  if (decoded.length === 0) {
    throw new UndecodableValueError(`${label} must not be empty`);
  }
  if (!decoded.isWellFormed()) {
    throw new UndecodableValueError(`${label} must contain well-formed Unicode`);
  }
  return decoded;
}

export function requireNullableNonemptyString(
  value: unknown,
  label: string,
): string | null {
  return value === null ? null : requireNonemptyString(value, label);
}

export function requireArray(value: unknown, label: string): readonly unknown[] {
  if (!Array.isArray(value)) throw new UndecodableValueError(`${label} must be an array`);
  return value;
}

export function requirePositiveSafeInteger(value: unknown, label: string): number {
  if (typeof value !== "number" || !Number.isSafeInteger(value) || value <= 0) {
    throw new UndecodableValueError(`${label} must be a positive safe integer`);
  }
  return value;
}

export function requireNonnegativeSafeInteger(
  value: unknown,
  label: string,
): number {
  if (typeof value !== "number" || !Number.isSafeInteger(value) || value < 0) {
    throw new UndecodableValueError(`${label} must be a nonnegative safe integer`);
  }
  return value;
}

function hasOwn<Key extends string>(
  value: object,
  key: Key,
): value is object & { readonly [Property in Key]: unknown } {
  return Object.hasOwn(value, key);
}

/** The canonical order of public identities, by Unicode scalar and not by UTF-16 unit. */
export function compareStrings(left: string, right: string): number {
  const leftScalars = [...left];
  const rightScalars = [...right];
  const length = Math.min(leftScalars.length, rightScalars.length);
  for (let index = 0; index < length; index += 1) {
    const difference = Number(leftScalars[index]?.codePointAt(0)) -
      Number(rightScalars[index]?.codePointAt(0));
    if (difference !== 0) return difference;
  }
  return leftScalars.length - rightScalars.length;
}
