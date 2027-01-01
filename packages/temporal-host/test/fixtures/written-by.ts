/**
 * What a validator or a Query handler writes, which it must not: a rebuild of a Run from its history runs neither, so whatever one left for
 * the main loop or an accepted handler to read could make the rebuild send other commands than the history tells, which fails the Run.
 *
 * Compared before and after the call is every variable of the functions around the handler that is not a module's own, as V8 keeps them for
 * closures, and what these hold: the fields of an object, the entries of a list, a Map or a Set, all that an object of a class or a
 * collection holds in turn, and likewise the variables around the functions found there (`judgedOnce`, `waitingTimers`). Node's own inspector
 * reads them in this process and pauses nothing. Of plain data only the first level is compared, since the host replaces it and never changes
 * it in place. Nor may the call make a promise: the handler's caller drops it, and a rejection that nobody handles fails the Workflow Task.
 *
 * It does not see a module's own variables, what stands in a WeakMap, private `#fields`, and a change further down in plain data.
 */
import assert from "node:assert/strict";
import { Session, type Runtime } from "node:inspector";
import { test } from "node:test";
import { types } from "node:util";
import { promiseHooks } from "node:v8";

type Call = (...args: unknown[]) => unknown;
/**
 * What was held by each object, and by the variables around each function. They are known by themselves and not by a name, since one
 * function may have made several (`judgedOnce`), and V8 lists the variables of a function in another order in each process.
 */
type Seen = Map<object, Readonly<{ place: string; names: readonly string[]; held: readonly unknown[] }>>;
/** The variables of each function around another, the innermost first, by the name of that function. */
type Around = readonly (readonly [name: string, variables: Readonly<Record<string, unknown>>])[];

const session = new Session();
session.connect();
/** Answered before it returns, as the inspector answers a session of its own thread. */
function asked<T>(method: string, params: object): T {
  let answer: T | undefined;
  session.post(method, params, (error: Error | null, result?: object) => {
    if (error !== null) throw new Error(`${method}: ${JSON.stringify(error)}`);
    answer = result as T;
  });
  if (answer === undefined) throw new Error(`${method} is not answered at once`);
  return answer;
}

/** What is handed to the inspector and back, since it knows values by names of its own alone. */
const exchange: { given: unknown; taken: readonly Around[number][1][] } = { given: null, taken: [] };
const exchangeName = "the exchange of written-by.ts";
Object.defineProperty(globalThis, Symbol.for(exchangeName), { value: exchange });
const inExchange = `globalThis[Symbol.for(${JSON.stringify(exchangeName)})]`;
const group = { objectGroup: exchangeName };

/** The value of `variable`, or that it has none yet: a handler runs at once for what was there before the code behind it did (`setHandler`). */
const unset = Symbol("not set yet");
const valueOf = (variables: Readonly<Record<string, unknown>>, variable: string): unknown => {
  try {
    return variables[variable];
  } catch {
    return unset;
  }
};

/** The functions around another, by their names, the innermost first. */
type Names = readonly string[];
/** Those around a function, by its text and the place it was found at. */
const codes = new Map<string, Names>();
/** The names by which the inspector knows the functions of the comparison under way. */
const handles = new Map<Call, string | undefined>();

/** The functions around the one with these `scopes`. None for one of a test's own: a test's port may count what it is asked, and no shipped module takes these in. */
function namesOf(scopes: string): Names {
  const all = asked<Runtime.GetPropertiesReturnType>("Runtime.getProperties", { objectId: scopes, ownProperties: true }).result.map(({ value }) => value?.description ?? "");
  const end = all.findIndex((name) => /^(?:Module|Script|Global)/u.test(name));
  const module = Object.entries(exchange.taken[end] ?? {});
  if (module.some(([name, value]) => name === "TemporalStandIn" || value === assert || value === test)) return [];
  return all.slice(0, end < 0 ? all.length : end).map((name) => /^Closure \((.*)\)$/u.exec(name)?.[1] ?? "");
}

/** The variables around `call`, which was found at `place`. */
function around(place: string, call: Call): Around {
  if (!handles.has(call)) {
    exchange.given = call;
    handles.set(call, asked<Runtime.EvaluateReturnType>("Runtime.evaluate", { expression: `${inExchange}.given`, ...group }).result.objectId);
  }
  const { internalProperties = [] } = asked<Runtime.GetPropertiesReturnType>("Runtime.getProperties", { objectId: handles.get(call), ownProperties: true });
  const scopes = internalProperties.find(({ name }) => name === "[[Scopes]]")?.value?.objectId;
  // What the language itself brings has none.
  if (scopes === undefined) return [];
  asked("Runtime.callFunctionOn", { objectId: scopes, ...group, functionDeclaration: `function () { ${inExchange}.taken = Array.from(this, ({ object }) => object); }` });
  const code = `${place}|${Function.prototype.toString.call(call)}`;
  const names = codes.get(code) ?? namesOf(scopes);
  codes.set(code, names);
  return names.map((name, index) => [name, exchange.taken[index]!]);
}

/** How to go on from a function found at a place: whether the variables around it are its own, and none that were compared there already. */
const ways = new Map<string, boolean>();
/** The functions themselves from which that way goes no further, by the functions around the handler. */
const settledFor = new Map<string, WeakSet<Call>>();
/** The place of the function that stands for all of its object that have the same functions around them. */
const firsts = new Map<string, string>();
const shared = (one: Names, other: Names): number => {
  let same = 0;
  while (same < Math.min(one.length, other.length) && one.at(-1 - same) === other.at(-1 - same)) same += 1;
  return same;
};

/** What `value` holds itself, and whether what it holds is looked into as well: an object of a class and a collection, which are changed in place. */
function contents(value: object): { readonly names: readonly string[]; readonly held: readonly unknown[]; readonly holder: boolean } {
  if (types.isProxy(value) || types.isPromise(value) || ArrayBuffer.isView(value)) return { names: [], held: [], holder: false };
  if (value instanceof Map) return { names: [], held: [...value].flat(1), holder: true };
  if (value instanceof Set) return { names: [], held: [...value], holder: true };
  if (Array.isArray(value)) return { names: [], held: [...value], holder: false };
  const prototype: unknown = Object.getPrototypeOf(value);
  return { names: Object.keys(value), held: Object.values(value), holder: prototype !== null && prototype !== Object.prototype };
}

/** All that `call` can reach of what it may write. */
function reached(call: Call): Seen {
  const seen: Seen = new Map();
  /** The variables around `by` but for the outermost `known` functions. */
  const into = (by: Call, functions: Around, known: number): void => {
    const inner = functions.slice(0, functions.length - known);
    const variables = inner.flatMap(([name, values], index) => Object.keys(values).map((variable) => [`${name}.${variable}`, valueOf(values, variable), index] as const));
    seen.set(by, { place: "", names: variables.map(([name]) => name), held: variables.map(([, value]) => value) });
    const names = functions.map(([name]) => name);
    for (const [name, value, index] of variables) at(name, value, names.slice(index));
  };
  const found = around("", call);
  const own = found.map(([name]) => name);
  const ownNames = own.join("<");
  const settled = settledFor.get(ownNames) ?? new WeakSet<Call>();
  settledFor.set(ownNames, settled);
  const follow = (place: string, call: Call, within: Names, owner: string | null): void => {
    if (settled.has(call) || seen.has(call)) return;
    const way = `${ownNames}|${within.join("<")}|${place}|${Function.prototype.toString.call(call)}`;
    if (ways.get(way) !== false) {
      const found = around(place, call);
      const names = found.map(([name]) => name);
      const known = Math.max(shared(names, within), shared(names, own));
      // The functions of one object share the variables around them, as far as those bear the same names.
      const first = `${ownNames}|${owner ?? place}|${names.join("<")}`;
      if (!firsts.has(first)) firsts.set(first, place);
      ways.set(way, known < names.length && firsts.get(first) === place);
      if (ways.get(way) === true) return into(call, found, known);
    }
    settled.add(call);
  };
  const at = (place: string, value: unknown, within: Names, owner: string | null = null): void => {
    if (typeof value === "function") return follow(place, value as Call, within, owner);
    if (typeof value !== "object" || value === null || seen.has(value)) return;
    const { names, held, holder } = contents(value);
    seen.set(value, { place, names, held });
    for (const [index, each] of held.entries()) {
      if (typeof each === "function" || holder && typeof each === "object") at(`${place}.${names[index] ?? String(index)}`, each, within, names.length === 0 ? null : place);
    }
  };
  into(call, found, 0);
  return seen;
}

/** The places that hold something else in `after`. */
function changed(before: Seen, after: Seen): readonly string[] {
  const gone: string[] = [];
  const written = [...before].flatMap(([by, { place, names, held }]) => {
    const now = after.get(by);
    if (now === undefined) {
      gone.push(place);
      return [];
    }
    if (now.held.length !== held.length) return [place];
    return held.flatMap((each, index) => Object.is(each, now.held[index]) ? [] : [[place, names[index] ?? String(index)].filter((part) => part !== "").join(".")]);
  });
  // What is gone was held by something that changed itself, or the two looks did not go the same way.
  return gone.length > 0 && written.length === 0 ? [`something that the comparison lost (${gone.join(", ")})`] : written;
}

const promised = "a promise";
/** `call` of `handler` and the places it wrote, `promised` among them if it made one. */
export function writtenBy<T>(handler: Call, call: () => T): { readonly outcome: () => T; readonly written: readonly string[] } {
  const before = reached(handler);
  let promises = 0;
  const stop = promiseHooks.onInit(() => { promises += 1; });
  let outcome: () => T;
  try {
    const value = call();
    outcome = () => value;
  } catch (error) {
    outcome = () => { throw error; };
  } finally {
    stop();
  }
  const written = [...new Set(changed(before, reached(handler))), ...promises > 0 ? [promised] : []];
  handles.clear();
  exchange.taken = [];
  asked("Runtime.releaseObjectGroup", group);
  return { outcome, written };
}

/** What a validator or a Query handler may write all the same, each with why that changes no command. `validators-write-nothing.test.ts` has each written. */
export const allowed: Readonly<Record<string, string>> = {
  "judgedOnce.kept": "It is given once, to the handler of the same Update, instant and state, and any other judges anew and comes to the same.",
  "hostIngress.early": "Begun anew for each item of the queue, of which none comes back, so it holds what the handlers added for this one, whoever asked first.",
  "a promise of the validator of registrationVerdict": "Whether there is a verdict is asked by its promise, and `RegistrationOrder.verdict` handles the rejection of one that is dropped.",
};
/** Those of `allowed` that were written in this process. */
export const allowedWritten = new Set<string>();

/** What was told of a handler already: a flood of its calls would tell it thousands of times. */
const told = new Set<string>();

/** What `call` of `handler`, by its `name`, comes to. The first that writes what it may not fails the test that runs, and each the process. */
export function writesNothing<T>(name: string, handler: Call, call: () => T): T {
  const { outcome, written } = writtenBy(handler, call);
  const places = written.map((place) => place === promised ? `${promised} of ${name}` : place);
  for (const place of places) if (place in allowed) allowedWritten.add(place);
  const refused = places.filter((place) => !(place in allowed));
  if (refused.length > 0) {
    // Beside the error, which fails nothing once the test is over.
    process.exitCode = 1;
    const fault = `${name} wrote ${refused.join(", ")}, which a rebuild of the Run would not have (written-by.ts)`;
    if (!told.has(fault)) queueMicrotask(() => { throw new Error(fault); });
    told.add(fault);
  }
  return outcome();
}
