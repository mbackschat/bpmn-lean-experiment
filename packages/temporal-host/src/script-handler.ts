/**
 * JavaScript Script Tasks, run as a recorded effect
 * ([script semantics](../../../docs/kernel/semantics/SCRIPT-SEMANTICS-SPEC.md), items 4 to 8): the Activity's result is
 * committed like any effect result, so replay never runs a Script again.
 *
 * The Script runs in Node's built-in `vm` under a timeout, as one classic script in a fresh context whose global
 * object holds the effect's arguments and the ECMAScript 2021 intrinsics: the built-ins of later editions that
 * `removed` lists, and every host object, are taken out, so a Script calling one fails as it does on CIB's GraalJS
 * `21.3.12`. The arguments are writable globals built from JSON inside the context. The global object is the context's
 * own as well (`DONT_CONTEXTIFY`): one handed in from outside would inherit from this process's `Object.prototype`,
 * where a Script could leave something for the next one. So whatever a Script writes to is discarded with its context,
 * and as the callbacks of a `FinalizationRegistry` never run, none of its code runs once it is evaluated. The `vm` is
 * no security boundary: Scripts are trusted model content. What the profile cannot represent (a read of a variable it
 * leaves out or was handed without its value, a reference to `execution` or `Java`, a result outside the portable domain) is `unsupported`; a throw, the
 * timeout or a variable whose name JavaScript keeps for itself is the effect's technical failure, which the profile turns
 * into an incident or a rollback.
 */
// guard-exception(13): a Script Task's source is model content run as an effect, never the model compiled to code.
import vm from "node:vm";
import { types } from "node:util";

import { isJavascriptFormat } from "@bpmn-lean/kernel/admission";

import { unsupportedScriptFormat } from "./host-contract.js";
import type { ScriptRequest } from "./host-machine.js";
import { EffectResultKind, ScriptFailure, type JsonValue, type ScriptResult, type ScriptSource } from "./port.js";
import { ScriptRefusal } from "./script-ends.js";

export interface ScriptOptions {
  readonly timeoutMs: number;
}

/** A Script in a language other than JavaScript reached the host: admission refuses them, so this is a host fault. */
export class UnsupportedScriptFormat extends Error {
  override readonly name = unsupportedScriptFormat;
}

/**
 * Java's `int` range: a whole number in it is stored as an Integer and every other finite number as a Double. The number
 * alone decides: CIB may store the same whole number as a `Double`, which the source does not tell (CIB-LIM-0052).
 * Nothing after this host checks the range of a Script Task's result again.
 */
const minResultInteger = -(2 ** 31);
const maxResultInteger = 2 ** 31 - 1;

/** A Double's bits between a value's decimal text and JavaScript's number, which is the same IEEE 754 binary64. */
const word = new DataView(new ArrayBuffer(8));

function bitsOf(value: number): string {
  word.setFloat64(0, value);
  return word.getBigUint64(0).toString();
}

function numberOf(bits: string): number {
  word.setBigUint64(0, BigInt(bits));
  return word.getFloat64(0);
}

/**
 * A variable's value as the context builds it: a primitive as itself, a Double as `["n", text]`, since JSON has no
 * infinity and no NaN, a list as `["l", items]`, a map as `["m", [[name, value], …]]`; `null` stands for JSON `null` only.
 */
type ScriptForm = string | number | boolean | null | readonly ["n", string] | readonly ["l", readonly ScriptForm[]] | readonly ["m", readonly (readonly [string, ScriptForm])[]];

class LeftOut extends Error {}

function record(value: JsonValue | undefined): { readonly [key: string]: JsonValue } {
  if (value === null || value === undefined || typeof value !== "object" || Array.isArray(value)) {
    throw new TypeError("malformed script argument");
  }
  return value as { readonly [key: string]: JsonValue };
}

function items(value: JsonValue | undefined): readonly JsonValue[] {
  if (!Array.isArray(value)) throw new TypeError("malformed script argument list");
  return value;
}

/**
 * A `variableValue` in the context's form (item 4): String, Boolean, Null, Integer and Double as themselves, a list or
 * `stringList` as an array, a map as an object; any other kind, a decimal or one this host does not know, or a
 * collection holding one, has no form and is left out, so reading it is `unsupported`, never a host fault.
 */
function scriptForm(value: JsonValue): ScriptForm {
  const object = record(value);
  switch (object["kind"]) {
    case "null": return null;
    case "boolean": case "integer": case "string": return object["value"] as boolean | number | string;
    case "double": return ["n", String(numberOf(String(object["bits"])))];
    case "stringList": return ["l", items(object["value"]) as readonly string[]];
    case "list": return ["l", items(object["value"]).map(scriptForm)];
    case "map": return ["m", items(object["value"]).map((entry) => {
      const binding = record(entry);
      return [String(binding["name"]), scriptForm(binding["value"] ?? null)] as const;
    })];
    // The arguments arrive as untyped JSON, so a kind this host does not know reaches here at run time.
    case "decimal": default: throw new LeftOut();
  }
}

/** A completion value in the portable form (item 5), `null` for none to write, `undefined` when it has none. */
function resultValue(value: unknown, { textBytes, canonicalBytes }: ScriptSource["resultBounds"]): JsonValue | null | undefined {
  switch (typeof value) {
    case "undefined": return null;
    case "boolean": return { kind: "boolean", value };
    case "number":
      // CIB stores an infinity and a NaN as Doubles; the profile admits neither as a Script's result (CIB-LIM-0052).
      if (!Number.isFinite(value)) return undefined;
      // Adding 0 makes negative zero the Integer 0.
      return Number.isInteger(value) && value >= minResultInteger && value <= maxResultInteger
        ? { kind: "integer", value: value + 0 }
        : { kind: "double", bits: bitsOf(value) };
    case "string": {
      const result = { kind: "string", value };
      return value.isWellFormed() && Buffer.byteLength(value, "utf8") <= textBytes &&
        Buffer.byteLength(JSON.stringify(result), "utf8") <= canonicalBytes ? result : undefined;
    }
    case "object": return value === null ? null : undefined;
    case "bigint": case "function": case "symbol": return undefined;
  }
}

/**
 * Runs in the fresh context: takes out the host objects and the listed later-edition built-ins, defines each argument
 * as a writable global from JSON parsed inside the context, frozen, a map as a null-prototype object, and guards each
 * name without a value and `execution` and `Java` with an accessor that records the access and throws. It returns the probe
 * the host reads after the run: the first unsupported access's code, or `null`. An assignment to a guarded name
 * replaces the accessor with a plain value, since the Script then reads its own value, not the variable, and one to an
 * object that inherits the name gives that object the value, as it would beside a plain variable. A variable may
 * have the name of any built-in, so what is used once the first is defined, by the guards too, is taken before. The
 * global object refuses to redefine `undefined`, `NaN` and `Infinity`, which `bound` then tells.
 *
 * `FinalizationRegistry` gives way to one that never calls back, which ECMAScript allows, since it does not promise that
 * any object is ever collected: Node would run the callbacks after the evaluation, without a time limit (Node 26.14.0).
 */
const prepare = `(function (text) {
  "use strict";
  const iterators = Object.getPrototypeOf(Object.getPrototypeOf([][Symbol.iterator]()));
  const typed = Object.getPrototypeOf(Uint8Array).prototype;
  const removed = [
    [globalThis, ["FinalizationRegistry", "console", "WebAssembly", "Temporal", "Iterator", "DisposableStack", "AsyncDisposableStack", "SuppressedError", "Float16Array"]],
    [Array.prototype, ["at", "findLast", "findLastIndex", "toReversed", "toSorted", "toSpliced", "with"]],
    [typed, ["at", "findLast", "findLastIndex", "toReversed", "toSorted", "with"]],
    [String.prototype, ["at", "isWellFormed", "toWellFormed"]],
    [Array, ["fromAsync"]],
    [Object, ["hasOwn", "groupBy"]],
    [Map, ["groupBy"]],
    [Promise, ["withResolvers", "try"]],
    [Set.prototype, ["union", "intersection", "difference", "symmetricDifference", "isSubsetOf", "isSupersetOf", "isDisjointFrom"]],
    [iterators, ["map", "filter", "take", "drop", "flatMap", "reduce", "toArray", "forEach", "some", "every", "find"]],
    [RegExp, ["escape"]],
    [Math, ["f16round"]],
    [Error, ["isError"]],
    [Atomics, ["waitAsync", "pause"]],
    [ArrayBuffer.prototype, ["maxByteLength", "resizable", "resize", "transfer", "transferToFixedLength", "detached"]],
    [SharedArrayBuffer.prototype, ["maxByteLength", "growable", "grow"]],
    [Uint8Array, ["fromBase64", "fromHex"]],
    [Uint8Array.prototype, ["toBase64", "setFromBase64", "toHex", "setFromHex"]],
    [DataView.prototype, ["getFloat16", "setFloat16"]],
    [Symbol, ["dispose", "asyncDispose"]],
  ];
  for (const [owner, names] of removed) for (const name of names) Reflect.deleteProperty(owner, name);
  const [scope, numberOf, NoValue, Refused, Tokens] = [globalThis, Number, ReferenceError, TypeError, WeakSet];
  const { create, freeze } = Object;
  const { apply, defineProperty } = Reflect;
  const { add, delete: remove } = Tokens.prototype;
  const isObject = (value) => typeof value === "object" ? value !== null : typeof value === "function";
  class FinalizationRegistry {
    #tokens = new Tokens();
    constructor(cleanup) { if (typeof cleanup !== "function") throw new Refused("the cleanup callback is no function"); }
    register(target, held) {
      const token = arguments[2];
      const tokens = this.#tokens;
      if (!isObject(target) || target === held) throw new Refused("the target is no object, or is the held value");
      if (isObject(token)) apply(add, tokens, [token]);
      else if (token !== undefined) throw new Refused("the unregister token is no object");
    }
    unregister(token) {
      const tokens = this.#tokens;
      if (!isObject(token)) throw new Refused("the unregister token is no object");
      return apply(remove, tokens, [token]);
    }
  }
  defineProperty(FinalizationRegistry.prototype, Symbol.toStringTag, { value: "FinalizationRegistry", configurable: true });
  defineProperty(scope, "FinalizationRegistry", { value: FinalizationRegistry, writable: true, configurable: true });
  const build = (form) => {
    if (form === null || typeof form !== "object") return form;
    if (form[0] === "n") return numberOf(form[1]);
    if (form[0] === "l") return freeze(form[1].map(build));
    const map = create(null);
    for (const [name, value] of form[1]) map[name] = build(value);
    return freeze(map);
  };
  let bound = true;
  const define = (name, descriptor) => { if (!defineProperty(scope, name, descriptor)) bound = false; };
  const data = (value) => ({ value, writable: true, enumerable: true, configurable: true });
  let access = null;
  const guard = (name, code) => define(name, {
    get() { if (access === null) access = code; throw new NoValue(name + " has no value in this context"); },
    set(value) { if (isObject(this)) defineProperty(this, name, data(value)); },
    enumerable: true, configurable: true,
  });
  for (const [name, form, refused] of JSON.parse(text)) {
    if (refused === null) define(name, data(build(form))); else guard(name, refused);
  }
  guard("execution", "${ScriptRefusal.HostObject}");
  guard("Java", "${ScriptRefusal.HostObject}");
  return { access: () => access, bound };
})`;

function unsupported(code: ScriptRefusal): ScriptResult {
  return { kind: EffectResultKind.Unsupported, code };
}

/**
 * Whether `error` is Node's own at the time limit, which it makes in the Script's context, so that only its `code` tells it. No
 * code of the Script runs here, since that would have no limit: a Proxy is no native error, and an accessor is not called.
 */
function isTimeLimit(error: unknown): boolean {
  return types.isNativeError(error) && Object.getOwnPropertyDescriptor(error, "code")?.value === "ERR_SCRIPT_EXECUTION_TIMEOUT";
}

/**
 * Evaluates the Script over the effect's arguments. Without a result variable the completion value is discarded
 * whatever it is, as CIB writes nothing then (`ScriptTaskActivityBehavior.java:56-59`).
 */
export function evaluateScript(request: ScriptRequest, options: ScriptOptions): ScriptResult {
  const { format, source, resultVariable } = request.script;
  if (!isJavascriptFormat(format)) {
    throw new UnsupportedScriptFormat(`script-format-unsupported: ${format}`);
  }
  // A malformed argument is a host fault and throws here, before the context exists.
  const argumentsText = JSON.stringify(request.context.map((variable) => {
    if ("unnamed" in variable) return [variable.name, null, ScriptRefusal.Unnamed];
    try {
      return [variable.name, scriptForm(variable.value), null];
    } catch (error) {
      if (error instanceof LeftOut) return [variable.name, null, ScriptRefusal.Value];
      throw error;
    }
  }));
  const context = vm.createContext(vm.constants.DONT_CONTEXTIFY, { codeGeneration: { strings: true, wasm: false }, microtaskMode: "afterEvaluate" });
  const { access: probe, bound } = (vm.runInContext(prepare, context) as
    (text: string) => { readonly access: () => ScriptRefusal | null; readonly bound: boolean })(argumentsText);
  // CIB hands every variable to GraalJS before it runs the Script, which throws for such a name (CIB-EXT-0048).
  if (!bound) return { kind: EffectResultKind.TechnicalFailure, scriptFailure: ScriptFailure.Name };
  let completion: unknown;
  let failure: ScriptFailure | null = null;
  try {
    completion = new vm.Script(source, { filename: `script:${request.occurrence.elementId}` })
      // To show an error Node would read its `stack` after the limit has ended, and with it code of the Script (Node 26.14.0).
      .runInContext(context, { timeout: options.timeoutMs, displayErrors: false });
  } catch (error) {
    // The Script's own exception, its syntax error or its timeout, which CIB reports as the command's or job's failure.
    failure = isTimeLimit(error) ? ScriptFailure.Time : ScriptFailure.Threw;
  }
  const access = probe();
  if (access !== null) return unsupported(access);
  if (failure !== null) return { kind: EffectResultKind.TechnicalFailure, scriptFailure: failure };
  if (resultVariable === null) return { kind: EffectResultKind.Success, outputs: [] };
  const value = resultValue(completion, request.script.resultBounds);
  if (value === undefined) return unsupported(ScriptRefusal.Result);
  return { kind: EffectResultKind.Success, outputs: value === null ? [] : [{ name: resultVariable, value }] };
}
