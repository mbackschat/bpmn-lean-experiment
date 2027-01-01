/**
 * What a validator or a Query handler writes, which it must not: a rebuild of a Run from its history runs neither, so whatever one left for
 * the main loop or an accepted handler to read could make the rebuild send other commands than the history tells, which fails the Run.
 *
 * Compared before and after the call is every variable of the functions around the handler that is not a module's own, as V8 keeps them for
 * closures, and what these hold: the fields of an object, the entries of a list, a Map or a Set, all that an object of a class or a
 * collection holds in turn, and likewise the variables around the functions found there (`judgedOnce`, `waitingTimers`). Node's own inspector
 * reads them in this process and pauses nothing. Nor may the call make a promise: the handler's caller drops it, and a rejection that nobody
 * handles fails the Workflow Task.
 *
 * Of plain data, only its own fields or entries are compared, and what an object of a class, a Map or a Set among these holds (the chains
 * of `hostIngress.early`). Plain data within plain data is not looked into: to walk the whole state at each call would take too long, and the
 * host replaces a state where it changes one, so that the variable that holds it tells.
 * Nor does this see a module's own variables, any function of a module that takes in `assert` or `test`, a WeakMap, private `#fields`, what a
 * bound function is bound to, a promise that is settled, and what the SDK holds for the Run, as its random numbers and its handlers. Of several
 * functions that one object holds and that one function made, it looks at the variables around the first alone.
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
type Variables = Readonly<Record<string, unknown>>;
/** The functions around another by their names, the innermost first. */
type Names = readonly string[];

// Never closed: it keeps no process alive, and every test of a file needs it.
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
const exchange: { given: unknown; taken: readonly (readonly Variables[])[] } = { given: null, taken: [] };
const exchangeName = "the exchange of written-by.ts";
Object.defineProperty(globalThis, Symbol.for(exchangeName), { value: exchange });
const inExchange = `globalThis[Symbol.for(${JSON.stringify(exchangeName)})]`;
const group = { objectGroup: exchangeName };

/** The value of `variable`, or that it has none yet, the one error of V8 here: a handler runs at once for what was there before the code behind it did (`setHandler`). */
const unset = Symbol("not set yet");
const valueOf = (variables: Variables, variable: string): unknown => {
  try {
    return variables[variable];
  } catch {
    return unset;
  }
};

/** The names by which the inspector knows the functions of the comparison under way. */
const handles = new Map<Call, string | undefined>();
/** The variables around each function that the look under way has read, by the function they belong to, and how the inspector knows them all. */
const read = new Map<Call, { readonly scopes: string; readonly variables: readonly Variables[] } | null>();

/** Reads the variables around `calls`, with as few requests to the inspector as it allows, which take most of the time of a comparison. */
function readAround(calls: readonly Call[]): void {
  const scoped: { readonly call: Call; readonly objectId: string }[] = [];
  for (const call of calls) {
    if (!handles.has(call)) {
      exchange.given = call;
      handles.set(call, asked<Runtime.EvaluateReturnType>("Runtime.evaluate", { expression: `${inExchange}.given`, ...group }).result.objectId);
    }
    const { internalProperties = [] } = asked<Runtime.GetPropertiesReturnType>("Runtime.getProperties", { objectId: handles.get(call), ownProperties: true });
    const objectId = internalProperties.find(({ name }) => name === "[[Scopes]]")?.value?.objectId;
    // What the language itself brings has none.
    if (objectId === undefined) read.set(call, null);
    else scoped.push({ call, objectId });
  }
  if (scoped.length === 0) return;
  asked("Runtime.callFunctionOn", { objectId: scoped[0]!.objectId, arguments: scoped.map(({ objectId }) => ({ objectId })), ...group,
    functionDeclaration: `function (...all) { ${inExchange}.taken = all.map((scopes) => Array.from(scopes, ({ object }) => object)); }` });
  for (const [index, { call, objectId }] of scoped.entries()) read.set(call, { scopes: objectId, variables: exchange.taken[index]! });
}

/** What stays the same of the variables around a function: whose they are, and their names with and without those. */
interface Shape {
  readonly names: Names;
  readonly variables: readonly Names[];
  readonly places: readonly Names[];
}
const shapes = new WeakMap<Call, Shape>();
/** The functions around another, by the number of its scopes, the place it was found at and its text. */
const codes = new Map<string, Names>();

/** The functions around the one with these `scopes`. None for one of a test's own: a test's port may count what it is asked, and no shipped module takes these in. */
function namesOf(scopes: string, variables: readonly Variables[]): Names {
  const all = asked<Runtime.GetPropertiesReturnType>("Runtime.getProperties", { objectId: scopes, ownProperties: true }).result.map(({ value }) => value?.description ?? "");
  const end = all.findIndex((name) => /^(?:Module|Script|Global)/u.test(name));
  const module = Object.entries(variables[end] ?? {});
  if (module.some(([name, value]) => name === "TemporalStandIn" || value === assert || value === test)) return [];
  return all.slice(0, end < 0 ? all.length : end).map((name) => /^Closure \((.*)\)$/u.exec(name)?.[1] ?? "");
}

/** The variables around `call`, which was found at `place`. */
function around(place: string, call: Call): { readonly shape: Shape; readonly variables: readonly Variables[] } {
  if (!read.has(call)) readAround([call]);
  const { scopes, variables } = read.get(call) ?? { scopes: null, variables: [] };
  let shape = shapes.get(call);
  if (shape === undefined) {
    const code = `${String(variables.length)}|${place}|${Function.prototype.toString.call(call)}`;
    const names = codes.get(code) ?? (scopes === null ? [] : namesOf(scopes, variables));
    codes.set(code, names);
    const own = names.map((_, index) => Object.keys(variables[index]!));
    shape = { names, variables: own, places: own.map((each, index) => each.map((variable) => `${names[index]!}.${variable}`)) };
    shapes.set(call, shape);
  }
  return { shape, variables };
}

/**
 * What is known of the functions that handlers with the same functions around them come to, so that no look decides it again: when each
 * look did, the 1,026 calls in `ended-debt.test.ts` took at least 3.0 s instead of 0.7 s (1 Jan 2027).
 */
interface Known {
  /** From which a look goes no further, and into whose variables it goes. */
  readonly settled: WeakSet<Call>;
  readonly entered: WeakSet<Call>;
  /** Whether it goes on from a function by the place it was found at and its text: the variables around it are its own, and none that were compared there already. */
  readonly ways: Map<string, boolean>;
  /** The place of the function that stands for all of its object that have the same functions around them. */
  readonly firsts: Map<string, string>;
}
const knownFor = new Map<string, Known>();
/** The functions whose variables the last look from a handler read, which the next one reads together: one by one, `run-room.test.ts` took 6.0 s instead of 4.7 s (1 Jan 2027). */
const readFor = new WeakMap<Call, readonly Call[]>();
const shared = (one: Names, other: Names): number => {
  let same = 0;
  while (same < Math.min(one.length, other.length) && one.at(-1 - same) === other.at(-1 - same)) same += 1;
  return same;
};

/** Whether `value` is changed in place: a collection or an object of a class. */
const isHolder = (value: object): boolean => {
  if (Array.isArray(value) || types.isProxy(value)) return false;
  const prototype: unknown = Object.getPrototypeOf(value);
  return prototype !== null && prototype !== Object.prototype;
};
const none: readonly never[] = [];
/** What `value` holds itself. */
function contents(value: object): { readonly names: readonly string[]; readonly held: readonly unknown[] } {
  if (Array.isArray(value)) return { names: none, held: [...value as unknown[]] };
  if (types.isProxy(value) || types.isPromise(value) || ArrayBuffer.isView(value)) return { names: none, held: none };
  if (value instanceof Map) return { names: none, held: [...value].flat(1) };
  if (value instanceof Set) return { names: none, held: [...value] };
  return { names: Object.keys(value), held: Object.values(value) };
}

/** All that `handler` can reach of what it may write. */
function reached(handler: Call): Seen {
  const seen: Seen = new Map();
  read.clear();
  readAround(readFor.get(handler) ?? [handler]);
  const own = around("", handler).shape.names;
  const ownNames = own.join("<");
  const known = knownFor.get(ownNames) ?? { settled: new WeakSet(), entered: new WeakSet(), ways: new Map(), firsts: new Map() };
  knownFor.set(ownNames, known);
  const entered = [handler];

  /** Goes through the variables around `by` but for those of the outermost `compared` functions. */
  const walkScopes = (by: Call, { shape, variables }: ReturnType<typeof around>, compared: number): void => {
    const inner = shape.names.length - compared;
    const names: string[] = [];
    const held: unknown[] = [];
    seen.set(by, { place: "", names, held });
    for (let index = 0; index < inner; index += 1) {
      for (const variable of shape.variables[index]!) held.push(valueOf(variables[index]!, variable));
      names.push(...shape.places[index]!);
    }
    for (let index = 0, next = 0; index < inner; index += 1) {
      const within = shape.names.slice(index);
      for (const place of shape.places[index]!) {
        const value = held[next];
        next += 1;
        if (typeof value === "function") walkFunction(place, value as Call, within, place);
        else if (typeof value === "object" && value !== null) walkValue(place, value, within);
      }
    }
  };
  const walkFunction = (place: string, call: Call, within: Names, owner: string): void => {
    if (known.settled.has(call) || seen.has(call)) return;
    const found = around(place, call);
    const { names } = found.shape;
    const compared = Math.max(shared(names, within), shared(names, own));
    if (!known.entered.has(call)) {
      const way = `${within.join("<")}|${place}|${Function.prototype.toString.call(call)}`;
      // The functions of one object share the variables around them, as far as those bear the same names.
      const first = `${owner}|${names.join("<")}`;
      if (!known.firsts.has(first)) known.firsts.set(first, place);
      if (!known.ways.has(way)) known.ways.set(way, compared < names.length && known.firsts.get(first) === place);
      if (known.ways.get(way) === false) {
        known.settled.add(call);
        return;
      }
      known.entered.add(call);
    }
    entered.push(call);
    walkScopes(call, found, compared);
  };
  const walkValue = (place: string, value: object, within: Names): void => {
    if (seen.has(value)) return;
    const { names, held } = contents(value);
    seen.set(value, { place, names, held });
    const holder = isHolder(value);
    for (let index = 0; index < held.length; index += 1) {
      const each = held[index];
      if (typeof each === "function") {
        if (known.settled.has(each as Call)) continue;
        const at = `${place}.${names[index] ?? String(index)}`;
        walkFunction(at, each as Call, within, names.length === 0 ? at : place);
      } else if (typeof each === "object" && each !== null && !seen.has(each) && (holder || isHolder(each))) {
        walkValue(`${place}.${names[index] ?? String(index)}`, each, within);
      }
    }
  };
  walkScopes(handler, around("", handler), 0);
  readFor.set(handler, entered);
  return seen;
}

/** The places that hold something else in `after`. */
function changed(before: Seen, after: Seen): readonly string[] {
  const gone: string[] = [];
  const written: string[] = [];
  for (const [by, { place, names, held }] of before) {
    const now = after.get(by);
    if (now === undefined) gone.push(place);
    else if (now.held.length !== held.length) written.push(place);
    else {
      for (let index = 0; index < held.length; index += 1) {
        if (Object.is(held[index], now.held[index]) && names[index] === now.names[index]) continue;
        written.push([place, names[index] ?? String(index)].filter((part) => part !== "").join("."));
      }
    }
  }
  // What is gone was held by something that changed itself, or the two looks did not go the same way.
  return gone.length > 0 && written.length === 0 ? [`something that the comparison lost (${gone.join(", ")})`] : written;
}

const promised = "a promise";
/** `call` of `handler`, and the places it wrote, `promised` among them if it made one, or why the comparison failed, which is no fault of the handler. */
export function writtenBy<T>(handler: Call, call: () => T): { readonly outcome: () => T; readonly written: readonly string[]; readonly failure: unknown } {
  let failure: unknown = null;
  const trying = <R>(act: () => R): R | null => {
    try {
      return act();
    } catch (error) {
      failure ??= error;
      return null;
    }
  };
  const before = trying(() => reached(handler));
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
  const written = before === null ? [] : trying(() => changed(before, reached(handler))) ?? [];
  // Also after a comparison that failed.
  handles.clear();
  read.clear();
  exchange.given = null;
  exchange.taken = [];
  trying(() => asked("Runtime.releaseObjectGroup", group));
  return { outcome, written: [...new Set(written), ...promises > 0 ? [promised] : []], failure };
}

/** What a validator or a Query handler may write all the same, each with why that changes no command. `validators-write-nothing.test.ts` has each written. */
export const allowed: Readonly<Record<string, string>> = {
  "judgedOnce.kept": "It is given once, to the handler of the same Update, instant and state, and any other judges anew and comes to the same.",
  "hostIngress.early": "No command reads it, only whether a sender is the chain being reached. It is begun anew for each item of the queue, of which none comes back, whoever asks first.",
  "a promise of the validator of registrationVerdict": "Whether there is a verdict is asked by its promise, whose rejection `RegistrationOrder.verdict` handles, which `registration-handover.test.ts` protects and this does not.",
};
/** Those of `allowed` that were written in this process. */
export const allowedWritten = new Set<string>();

/** What was told already: a flood of calls would tell it thousands of times. */
const told = new Set<string>();
/** Fails the test that runs, beside what the host is answered, which would take an error for its handler's; and the process, since an error fails nothing once the test is over. */
function fail(fault: string): void {
  process.exitCode = 1;
  if (!told.has(fault)) queueMicrotask(() => { throw new Error(fault); });
  told.add(fault);
}

/** What `call` of `handler`, by its `name`, comes to. One that writes what it may not fails the test, and so does a comparison that fails. */
export function writesNothing<T>(name: string, handler: Call, call: () => T): T {
  const { outcome, written, failure } = writtenBy(handler, call);
  if (failure !== null) fail(`what ${name} writes could not be compared (written-by.ts): ${failure instanceof Error ? failure.stack ?? String(failure) : String(failure)}`);
  const places = written.map((place) => place === promised ? `${promised} of ${name}` : place);
  for (const place of places) if (place in allowed) allowedWritten.add(place);
  const refused = places.filter((place) => !(place in allowed));
  if (refused.length > 0) fail(`${name} wrote ${refused.join(", ")}, which a rebuild of the Run would not have (written-by.ts)`);
  return outcome();
}
