/** Ways in which a stored JSON text can be damaged, for the tests that a decoder tells each of them as damage. */
const others: readonly unknown[] = [null, true, -1, 0.5, "", "other", "\ud800", [], [null], {}, { other: null }];

/** `json` cut off, and every text that it becomes when one of its values, at any depth, is missing, is there twice or is another one. */
export function* damagedJson(json: string): Generator<string> {
  yield "";
  yield json.slice(0, -1);
  yield ` ${json}`;
  for (const value of damagedValues(JSON.parse(json))) yield JSON.stringify(value);
}

function* damagedValues(value: unknown): Generator<unknown> {
  yield* others;
  if (Array.isArray(value)) {
    for (const [index, member] of value.entries()) {
      yield value.toSpliced(index, 1);
      yield value.toSpliced(index, 0, member);
      for (const damaged of damagedValues(member)) yield value.with(index, damaged);
    }
  } else if (typeof value === "object" && value !== null) {
    for (const [key, member] of Object.entries(value)) {
      yield Object.fromEntries(Object.entries(value).filter(([name]) => name !== key));
      for (const damaged of damagedValues(member)) yield { ...value, [key]: damaged };
    }
  }
}
