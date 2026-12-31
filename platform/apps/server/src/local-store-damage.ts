import type { LocalStoreFile } from "@bpmn-lean/platform-contracts";
import { isLocalDamage } from "@bpmn-lean/platform-failure-log";

/** Runs `use`, and notes on an error by which SQLite calls a file damaged that it is `file`, since SQLite does not say which. */
export function namingFile<Answer>(file: LocalStoreFile, use: () => Answer): Answer {
  try {
    return use();
  } catch (error: unknown) {
    throw noted(file, error);
  }
}

/** The store that `open` gives, whose methods throw and reject as before, with `file` noted on such an error. */
export function localStore<Store extends object>(file: LocalStoreFile, open: () => Store): Store {
  return new Proxy(namingFile(file, open), {
    get(store, key) {
      // Bound to the store itself: a proxy has none of its private fields.
      const value: unknown = Reflect.get(store, key, store);
      if (typeof value !== "function") return value;
      return (...parameters: unknown[]): unknown => {
        const answer: unknown = namingFile(file, () => Reflect.apply(value, store, parameters));
        return answer instanceof Promise ? answer.catch((error: unknown) => { throw noted(file, error); }) : answer;
      };
    },
  });
}

/** The same error, whose class and causes callers decide by. */
function noted(file: LocalStoreFile, error: unknown): unknown {
  for (let one = error; one instanceof Error; one = one.cause) {
    if (isLocalDamage(one) && !Object.hasOwn(one, "file")) Object.assign(one, { file });
  }
  return error;
}
