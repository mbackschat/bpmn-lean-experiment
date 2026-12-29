import { mock } from "node:test";

/**
 * How often `run` looks at a batch, a stored row or an occurrence of a history: at each parsed or cloned one that it reads a
 * position or an activation of, and at each that it clones; a copied list of them alone costs next to nothing and is not seen. It counts what a reading does and not how long that takes, which no
 * test can judge on a shared computer.
 */
export async function readingWork(run: () => unknown): Promise<number> {
  let work = 0;
  const parse = JSON.parse;
  const clone = globalThis.structuredClone;
  const parsed = mock.method(JSON, "parse", ((text, reviver) => counted(parse(text, reviver), () => { work += 1; })) as typeof JSON.parse);
  const cloned = mock.method(globalThis, "structuredClone", ((value, options) => {
    const copy = clone(value, options);
    return counted(copy, () => { work += 1; });
  }) as typeof structuredClone);
  try {
    await run();
  } finally {
    parsed.mock.restore();
    cloned.mock.restore();
  }
  return work;
}

const positions = ["fromRevision", "afterRevision", "startRevision", "from_revision", "batch_from_revision", "start_revision", "activation"];

/** `value`, whose histories call `look` whenever the position of one of their members is read. A clone reads each. */
export function counted<Value>(value: Value, look: () => void): Value {
  if (Array.isArray(value)) {
    for (const item of value) counted(item, look);
  } else if (value !== null && typeof value === "object" && !(value instanceof Uint8Array)) {
    for (const [key, item] of Object.entries(value)) {
      if (positions.includes(key)) Object.defineProperty(value, key, { enumerable: true, configurable: true, get: () => { look(); return item as unknown; } });
      else counted(item, look);
    }
  }
  return value;
}
