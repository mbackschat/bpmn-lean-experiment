/**
 * JavaScript Script Tasks run in Node's built-in `vm`
 * ([script semantics](../../../docs/kernel/semantics/SCRIPT-SEMANTICS-SPEC.md), items 4 to 8): the context holds the
 * effect's arguments as writable globals built inside the context, the ECMAScript 2021 intrinsics and no host object;
 * the completion value becomes the result variable when the portable domain has it; what the profile cannot represent
 * is `unsupported`, and a throw or the timeout is the technical failure. The `vm` is no security boundary, so these
 * tests lock the contract, not isolation against hostile models.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { defaultBounds } from "@bpmn-lean/kernel";

const { evaluateScript, UnsupportedScriptFormat } = await import(
  new URL("../dist/script-handler.js", import.meta.url).href
) as typeof import("../src/script-handler.ts");
const { EffectResultKind } = await import(new URL("../dist/port.js", import.meta.url).href) as
  typeof import("../src/port.ts");

type Binding = { readonly name: string; readonly value: Record<string, unknown> } | { readonly name: string; readonly unnamed: true };

const occurrence = { processInstanceId: "I", elementId: "Script", activation: 1 };
const options = { timeoutMs: 200 };
const price: Binding = { name: "price", value: { kind: "integer", value: 3 } };

function run(source: string, resultVariable: string | null = "result", context: readonly Binding[] = [price], format = "javascript") {
  return evaluateScript({ key: "effect:k", occurrence, script: { format, source, resultVariable, resultBounds: defaultBounds }, context: context as never }, options);
}

const written = (value: unknown, name = "result") => ({ kind: EffectResultKind.Success, outputs: [{ name, value }] });
const unsupported = (code: string) => ({ kind: EffectResultKind.Unsupported, code });
const technicalFailure = { kind: EffectResultKind.TechnicalFailure, scriptFailure: "script-error-thrown" };

test("the completion value is written to the result variable", () => {
  assert.deepEqual(run("price * 2"), written({ kind: "integer", value: 6 }));
});

test("without a result variable the completion value is discarded, whatever it is", () => {
  for (const source of ["price * 2", "({})", "-1", "1.5"]) assert.deepEqual(run(source, null), { kind: EffectResultKind.Success, outputs: [] }, source);
});

test("undefined and null write nothing", () => {
  for (const source of ["undefined", "null", "void 0"]) assert.deepEqual(run(source), { kind: EffectResultKind.Success, outputs: [] }, source);
});

test("a result inside the portable domain: a boolean, an integer of Java's int range and a well-formed String of at most as many UTF-8 bytes as the program stores", () => {
  assert.deepEqual(run("true"), written({ kind: "boolean", value: true }));
  assert.deepEqual(run("2147483647"), written({ kind: "integer", value: 2147483647 }));
  assert.deepEqual(run("0"), written({ kind: "integer", value: 0 }));
  for (const [source, value] of [["-1", -1], ["price - 8", -5], ["-price", -3], ["-2147483648", -2147483648], ["0.5 - 1.5", -1]] as const) {
    assert.deepEqual(run(source), written({ kind: "integer", value }), source);
  }
  assert.deepEqual(run("-0"), written({ kind: "integer", value: 0 }), "negative zero is the Integer 0");
  assert.deepEqual(run("'x'.repeat(8192)"), written({ kind: "string", value: "x".repeat(8192) }));
  assert.deepEqual(run("'\\u00e9'.repeat(4096)"), written({ kind: "string", value: "é".repeat(4096) }));
});

const double = (value: number): Record<string, unknown> => {
  const view = new DataView(new ArrayBuffer(8));
  view.setFloat64(0, value);
  return { kind: "double", bits: String(view.getBigUint64(0)) };
};

test("the number decides its kind: a whole one of Java's int range is an Integer, every other finite one a Double", () => {
  for (const [source, value] of [
    ["1.5", 1.5], ["-1.5", -1.5], ["7 / 2", 3.5], ["2147483648", 2147483648], ["-2147483649", -2147483649], ["Math.pow(2, 53)", 2 ** 53],
    ["0.1 + 0.2", 0.1 + 0.2], ["Number.MIN_VALUE", Number.MIN_VALUE], ["Number.MAX_VALUE", Number.MAX_VALUE],
  ] as const) assert.deepEqual(run(source), written(double(value)), source);
  // CIB answers the Double 4.0 and 3.5 for the last two (CIB-LIM-0052).
  const quantity = (value: number): Binding[] => [{ name: "qty", value: { kind: "integer", value } }];
  assert.deepEqual(run("6 / 2"), written({ kind: "integer", value: 3 }));
  assert.deepEqual(run("qty * 0.5", "result", quantity(8)), written({ kind: "integer", value: 4 }));
  assert.deepEqual(run("qty * 0.5", "result", quantity(7)), written(double(3.5)));
});

test("a Script reads a Double as the number it is, at any depth", () => {
  for (const value of [2.5, 0.1, Number.MIN_VALUE, -1.7976931348623157e308]) {
    const context: Binding[] = [{ name: "amount", value: double(value) }, { name: "held", value: { kind: "list", value: [double(value)] } }];
    assert.deepEqual(run("amount", "result", context), written(double(value)), String(value));
    assert.deepEqual(run("held[0] === amount", "result", context), written({ kind: "boolean", value: true }), String(value));
  }
  const context: Binding[] = [{ name: "nan", value: double(NaN) }, { name: "below", value: double(-Infinity) }];
  assert.deepEqual(run("Number.isNaN(nan) && below === -Infinity", "result", context), written({ kind: "boolean", value: true }));
});

test("any other result is unsupported, never a technical failure", () => {
  for (const source of [
    "NaN", "1 / 0", "-1 / 0", "'a\\uD800b'", "'x'.repeat(8193)", "'\\u00e9'.repeat(4097)", "'\"'.repeat(8192)", "({})", "[1]",
    "(function () {})", "Symbol('s')", "10n", "Promise.resolve(1)",
  ]) assert.deepEqual(run(source), unsupported("script-result-unrepresentable"), source);
});

test("arguments are writable globals whose assignments stay in the context", () => {
  assert.deepEqual(run("price = 10; price"), written({ kind: "integer", value: 10 }));
  assert.deepEqual(run("total = price + 1; total"), written({ kind: "integer", value: 4 }));
});

test("collections are frozen and maps have no prototype", () => {
  const context: Binding[] = [
    { name: "items", value: { kind: "list", value: [{ kind: "string", value: "a" }] } },
    { name: "tags", value: { kind: "stringList", value: ["x", "y"] } },
    { name: "order", value: { kind: "map", value: [{ name: "id", value: { kind: "integer", value: 7 } }] } },
  ];
  assert.deepEqual(run("[items.length, items[0], tags.join('+'), order.id, Object.getPrototypeOf(order) === null, Object.isFrozen(items), Object.isFrozen(order)].join('|')",
    "result", context), written({ kind: "string", value: "1|a|x+y|7|true|true|true" }));
  assert.deepEqual(run("items.push('b')", "result", context), technicalFailure);
});

test("a read of a variable the profile leaves out is unsupported, even when the Script catches it", () => {
  const context: Binding[] = [price, { name: "rate", value: { kind: "decimal", coefficient: "125", scale: 2 } }];
  assert.deepEqual(run("rate * 2", "result", context), unsupported("script-value-unrepresentable"));
  assert.deepEqual(run("try { rate } catch (e) {} price", "result", context), unsupported("script-value-unrepresentable"));
  assert.deepEqual(run("price", "result", context), written({ kind: "integer", value: 3 }));
});

test("an assignment to an object that inherits a name without a value stays with that object", () => {
  const context: Binding[] = [price, { name: "rate", value: { kind: "decimal", coefficient: "125", scale: 2 } }];
  const heir = (name: string, then: string) => run(`var heir = Object.create(this); heir.${name} = 5; ${then}`, "result", context);
  for (const name of ["rate", "execution", "Java"]) {
    assert.deepEqual(heir(name, `heir.${name} + Object.keys(heir).length`), written({ kind: "integer", value: 6 }), name);
    assert.deepEqual(heir(name, name), unsupported(name === "rate" ? "script-value-unrepresentable" : "script-host-object"), name);
  }
});

/** The variables as a Script is handed them whose source names `price` alone, and the global object without a word that names it. */
const partly: Binding[] = [{ name: "note", unnamed: true }, { name: "order-id", unnamed: true }, price];
const detour = "var o = Object.prototype; o.__defineGetter__('g', o.valueOf); ";
const readUnnamed = unsupported("script-variable-unnamed");

test("a Script reads a variable it was handed without its value by no way: it is told so, even when the Script catches it", () => {
  assert.deepEqual(run("price * 2", "result", partly), written({ kind: "integer", value: 6 }));
  for (const read of [
    "g['no' + 'te']", "try { g['no' + 'te'] } catch (e) {} 1", "var { ['no' + 'te']: value } = g; value", "with (g) { g['no' + 'te'] }", "Object.assign({}, g); 1",
    "JSON.stringify(g)", "new Proxy(g, {})['no' + 'te']", "Object.create(g)['no' + 'te']", "for (var k in g) g[k]; 1", "Object.defineProperty(g, 'no' + 'te', { enumerable: false }); g['no' + 'te']",
    "Promise.resolve().then(() => g['no' + 'te']).catch(() => {}); 1", "var c = 'const' + 'ructor'; [][c][c]('return no' + 'te')()",
  ]) assert.deepEqual(run(detour + read, "result", partly), readUnnamed, read);
  assert.deepEqual(run(`${detour}g['order' + '-id']`, "result", partly), readUnnamed);
  assert.deepEqual(run("missing + 1", "result", partly), technicalFailure, "a name of no variable is the Script's own error");
});

test("what a Script learns of such a variable without its value is as beside all values: its name, and what the Script itself writes there", () => {
  const all: Binding[] = [{ name: "note", value: { kind: "string", value: "n" } }, { name: "order-id", value: { kind: "integer", value: 7 } }, price];
  for (const source of ["Object.keys(g).join()", "('no' + 'te') in g", "g.hasOwnProperty('no' + 'te')", "g['no' + 'te'] = 5; g['no' + 'te']", "delete g['no' + 'te']; ('no' + 'te') in g",
    "var heir = Object.create(g); heir['no' + 'te'] = 5; Object.keys(heir).join()"]) {
    const answer = run(detour + source, "result", all);
    assert.equal(answer.kind, EffectResultKind.Success, source);
    assert.deepEqual(run(detour + source, "result", partly), answer, source);
  }
});

// Outside the claim (CIB-EXT-0048): an accessor's descriptor has no value in JavaScript, and asking for it calls nothing that could tell of it.
test("the property descriptor of such a variable shows an accessor and no value, and one redefined as read-only reads as undefined", () => {
  for (const source of ["Object.getOwnPropertyDescriptor(g, 'no' + 'te').value", "Object.getOwnPropertyDescriptors(g)['no' + 'te'].value",
    "Object.defineProperty(g, 'no' + 'te', { writable: false }); g['no' + 'te']"]) {
    assert.deepEqual(run(detour + source, "result", partly), { kind: EffectResultKind.Success, outputs: [] }, source);
  }
  assert.deepEqual(run(`${detour}typeof g.__lookupGetter__('no' + 'te')`, "result", partly), written({ kind: "string", value: "function" }));
});

test("a variable named undefined fails every Script, handed over with its value or without", () => {
  assert.deepEqual(run("price", "result", [price, { name: "undefined", unnamed: true }]), { kind: EffectResultKind.TechnicalFailure, scriptFailure: "script-name-unbindable" });
});

// A kind no contract defines, so the witness stays a kind the context has no form for when the value domain widens.
test("a read of a value of a kind the context has no form for is unsupported, like a Decimal's, rather than a host fault", () => {
  const context: Binding[] = [price, { name: "ratio", value: { kind: "notAContractKind", value: 1.5 } }];
  assert.deepEqual(run("ratio * 2", "result", context), unsupported("script-value-unrepresentable"));
  assert.deepEqual(run("price", "result", context), written({ kind: "integer", value: 3 }));
});

test("a reference to execution or Java is unsupported", () => {
  for (const source of ["execution.getVariable('price')", "Java.type('java.lang.Integer')", "typeof execution"]) {
    assert.deepEqual(run(source), unsupported("script-host-object"), source);
  }
});

/** Global names the preparation of the context uses, or that a Script reads as built-ins, which an instance may give a variable. */
const builtIns = ["Object", "Number", "globalThis", "Reflect", "JSON", "Symbol", "ReferenceError", "__proto__"];

test("a variable named like a built-in is a variable, and a Script that does not read it runs as without it", () => {
  // A Double, a collection, a left-out value and a later variable each need a built-in of their own while they are defined.
  const others: Binding[] = [price, { name: "amount", value: double(2.5) }, { name: "items", value: { kind: "list", value: [double(1.5)] } },
    { name: "order", value: { kind: "map", value: [{ name: "id", value: { kind: "integer", value: 7 } }] } }, { name: "rate", value: { kind: "decimal", coefficient: "125", scale: 2 } }];
  for (const name of builtIns) {
    const context: Binding[] = [{ name, value: { kind: "integer", value: 41 } }, ...others];
    assert.deepEqual(run("price + amount + items[0] + order.id", "result", context), written({ kind: "integer", value: 14 }), name);
    assert.deepEqual(run(`${name} + 1`, "result", context), written({ kind: "integer", value: 42 }), name);
    assert.deepEqual(run(`${name} = price; ${name}`, "result", context), written({ kind: "integer", value: 3 }), name);
    assert.deepEqual(run("try { rate } catch (e) {} price", "result", context), unsupported("script-value-unrepresentable"), name);
    assert.deepEqual(run("execution = price; execution", "result", context), written({ kind: "integer", value: 3 }), name);
    const leftOut: Binding[] = [{ name, value: { kind: "decimal", coefficient: "125", scale: 2 } }, ...others];
    assert.deepEqual(run("price", "result", leftOut), written({ kind: "integer", value: 3 }), name);
    assert.deepEqual(run(`${name} + 1`, "result", leftOut), unsupported("script-value-unrepresentable"), name);
  }
});

test("a variable named execution or Java leaves the host object's refusal as it is", () => {
  for (const name of ["execution", "Java"]) {
    const context: Binding[] = [{ name, value: { kind: "integer", value: 41 } }, price];
    assert.deepEqual(run("price", "result", context), written({ kind: "integer", value: 3 }), name);
    assert.deepEqual(run(`${name} + 1`, "result", context), unsupported("script-host-object"), name);
  }
});

test("every Script beside a variable whose name JavaScript keeps for itself fails, whatever its source holds, as GraalJS takes no such variable", () => {
  for (const name of ["undefined", "NaN", "Infinity"]) {
    for (const value of [{ kind: "integer", value: 41 }, { kind: "null" }, { kind: "decimal", coefficient: "125", scale: 2 }]) {
      const context: Binding[] = [{ name, value }, price];
      for (const source of ["price", "", name, "execution", "while (true) {}", "'use strict'; ("]) {
        for (const result of ["result", null]) assert.deepEqual(run(source, result, context), { ...technicalFailure, scriptFailure: "script-name-unbindable" }, `${name}: ${source}`);
      }
      assert.deepEqual(run("price", "result", [{ name: `${name}s`, value: { kind: "null" } }, price]), written({ kind: "integer", value: 3 }), name);
    }
  }
});

test("the context offers no host object, and eval reaches only the context", () => {
  assert.deepEqual(run("[typeof process, typeof require, typeof setTimeout, typeof console, typeof WebAssembly, typeof Temporal].join()"),
    written({ kind: "string", value: "undefined,undefined,undefined,undefined,undefined,undefined" }));
  assert.deepEqual(run("eval('1 + 2')"), written({ kind: "integer", value: 3 }));
  const listed: Binding[] = [{ name: "items", value: { kind: "list", value: [{ kind: "integer", value: 1 }] } }];
  assert.deepEqual(run("Object.getPrototypeOf(items) === Array.prototype && items.constructor.constructor('return typeof process')() === 'undefined'",
    "result", listed), written({ kind: "boolean", value: true }));
});

/**
 * Declares `reached`: every object that can be reached from its arguments, from an accessor of the global object, from the errors of the
 * engine, from what a stack trace offers and from `import()`, each with the way to it.
 */
const reachable = `function reached(...from) {
  const seen = new Map(), queue = [];
  const add = (value, path) => {
    if ((typeof value === "object" && value !== null || typeof value === "function") && !seen.has(value)) { seen.set(value, path); queue.push(value); }
  };
  from.forEach((value, at) => add(value, String(at)));
  Object.defineProperty(globalThis, "receiver", { get() { return this; }, configurable: true });
  add(receiver, "receiver");
  for (const name of ["constructor", "toString", "valueOf", "hasOwnProperty"]) add(globalThis[name], "globalThis." + name);
  add((function () { return this; })(), "this of a function");
  const again = () => again();
  for (const fails of [again, () => null.x, () => missing, () => eval("("), () => new Function("("), () => new Array(-1), () => decodeURIComponent("%"), () => 1n + 1, () => JSON.parse("{"),
    () => Symbol() + "", () => { "use strict"; Object.freeze([]).push(1); }, () => { throw new Proxy({}, {}); }]) {
    try { fails(); } catch (error) { add(error, "error of " + fails); }
  }
  for (const [name, load] of [["import", () => import("node:fs")], ["Function", new Function("return import('node:fs')")]]) {
    const loading = load(); loading.catch(() => undefined); add(loading, name);
  }
  const before = Error.prepareStackTrace;
  Error.prepareStackTrace = (error, sites) => {
    add(error, "error of a stack"); add(sites, "sites");
    for (const site of sites) for (const name of Reflect.ownKeys(Object.getPrototypeOf(site))) {
      try { add(site[name](), "site." + String(name)); } catch (thrown) { add(thrown, "error of site." + String(name)); }
    }
    return "";
  };
  new Error().stack; const captured = {}; Error.captureStackTrace(captured); captured.stack;
  Error.prepareStackTrace = before;
  for (let at = 0; at < queue.length; at += 1) {
    const value = queue[at], path = seen.get(value);
    add(Object.getPrototypeOf(value), path + ".__proto__");
    for (const key of Reflect.ownKeys(value)) {
      const found = Object.getOwnPropertyDescriptor(value, key);
      for (const part of ["value", "get", "set"]) add(found[part], path + "." + String(key));
    }
  }
  return [...seen];
}`;

test("nothing a Script can reach belongs to the process around it", () => {
  // Every object made outside the context inherits this name.
  Object.defineProperty(Object.prototype, "ofTheProcess", { value: true, configurable: true });
  try {
    const listed: Binding[] = [{ name: "items", value: { kind: "list", value: [{ kind: "integer", value: 1 }] } }, { name: "rate", value: { kind: "decimal", coefficient: "1", scale: 0 } }];
    assert.deepEqual(run(`${reachable} reached(this, items).filter(([value]) => "ofTheProcess" in value).map(([, path]) => path).join()`, "result", listed), written({ kind: "string", value: "" }));
    assert.deepEqual(run(`${reachable} reached(this).length > 500`), written({ kind: "boolean", value: true }));
    for (const name of ["constructor", "ofTheProcess", "toString", "valueOf"]) {
      assert.deepEqual(run(`this.${name} === Object.prototype.${name} && globalThis.${name} === Object.prototype.${name}`), written({ kind: "boolean", value: true }), name);
    }
  } finally {
    Reflect.deleteProperty(Object.prototype, "ofTheProcess");
  }
});

test("what a Script leaves behind is gone for the next one, wherever it writes it", () => {
  const context: Binding[] = [{ name: "items", value: { kind: "list", value: [] } }];
  // `kept` stands for the place: the first Script writes to it, the second one reads it.
  for (const place of ["this", "globalThis", "this.constructor", "this.constructor.prototype", "this.toString", "this.__proto__", "Object.getPrototypeOf(this)", "Object.getPrototypeOf(Object.getPrototypeOf(this)) || this",
    "Object.prototype", "Function.prototype", "this.constructor.constructor.prototype", "items.constructor.prototype", "Array.prototype", "Error", "Error.prototype", "Promise.prototype", "(() => { const loading = import('x'); loading.catch(() => undefined); return loading; })().constructor.prototype",
    "(async () => 0).constructor.prototype", "(function* () {}).constructor.prototype", "Math", "JSON", "Reflect", "Atomics", "Intl", "Intl.DateTimeFormat.prototype", "Symbol.for('kept').constructor.prototype", "RegExp.prototype",
    "FinalizationRegistry", "FinalizationRegistry.prototype", "WeakRef.prototype", "eval", "(() => { try { null.x; } catch (error) { return error.constructor.prototype; } })()",
    "(() => { try { undefined(); } catch (error) { return error.constructor.constructor.prototype; } })()"]) {
    assert.deepEqual(run(`(${place}).leftBehind = 1; (${place}).leftBehind`, "result", context), written({ kind: "integer", value: 1 }), place);
    assert.deepEqual(run(`typeof (${place}).leftBehind + typeof ({}).leftBehind + typeof (() => 0).leftBehind`, "result", context), written({ kind: "string", value: "undefinedundefinedundefined" }), place);
  }
  for (const [leaves, reads, value] of [
    ["var a = 1; let b = 2; const c = 3; class D {} function e() {} f = 4", "[typeof a, typeof b, typeof c, typeof D, typeof e, typeof f].join()", "undefined,undefined,undefined,undefined,undefined,undefined"],
    ["/(secret)/.exec('a secret'); RegExp.$1", "RegExp.$1 + RegExp.lastMatch + RegExp.input", ""],
    ["Error.stackTraceLimit = 1; Error.prepareStackTrace = () => 'mine'", "[Error.stackTraceLimit, typeof Error.prepareStackTrace, new Error().stack === 'mine'].join()", "10,undefined,false"],
    ["Math.max = () => 9; Array.prototype.map = 1; JSON.stringify = 1; delete Object.keys; Date.now = () => 1", "[Math.max(1, 2), typeof [].map, typeof JSON.stringify, typeof Object.keys, Date.now() > 1].join()", "2,function,function,function,true"],
    ["Object.freeze(Object.prototype); Object.freeze(Array.prototype); Object.freeze(globalThis)", "[Object.isFrozen(Object.prototype), Object.isFrozen(Array.prototype), Object.isFrozen(this)].join()", "false,false,false"],
  ] as const) {
    run(leaves);
    assert.deepEqual(run(reads), written({ kind: "string", value }), leaves);
  }
  assert.equal("leftBehind" in {}, false, "nor for the process around them");
});

test("nothing of a Script goes on after its evaluation, so what it began to import never answers it", async () => {
  run("import('node:fs').catch(() => { for (;;); }); (async () => { try { await import('x'); } finally { for (;;); } })(); 1");
  await new Promise((resolve) => setTimeout(resolve, 50));
  assert.deepEqual(run("price"), written({ kind: "integer", value: 3 }));
});

test("a FinalizationRegistry is there with everything it has but the calls of its callback, and leads to no other one", () => {
  for (const [source, value] of [
    ["typeof FinalizationRegistry + FinalizationRegistry.name + FinalizationRegistry.length", "functionFinalizationRegistry1"],
    ["FinalizationRegistry.prototype.constructor === FinalizationRegistry && new FinalizationRegistry(() => 0).constructor === FinalizationRegistry", "true"],
    ["Object.getOwnPropertyDescriptor(globalThis, 'FinalizationRegistry').enumerable || Object.keys(FinalizationRegistry.prototype).length > 0", "false"],
    ["const registry = new FinalizationRegistry(() => 0), token = {}; registry.register({}, 1, token); [registry instanceof FinalizationRegistry, registry.unregister(token), registry.unregister(token), String(registry)].join()", "true,true,false,[object FinalizationRegistry]"],
    ["class Mine extends FinalizationRegistry { hold(value) { return this.register(value, 1); } } const mine = new Mine(() => 0); [mine instanceof Mine, mine instanceof FinalizationRegistry, typeof mine.hold({})].join()", "true,true,undefined"],
    ["[() => FinalizationRegistry(() => 0), () => new FinalizationRegistry(), () => new FinalizationRegistry({}), () => { const held = {}; new FinalizationRegistry(() => 0).register(held, held); }]" +
      ".map((fails) => { try { fails(); return 'none'; } catch (error) { return error.constructor === TypeError; } }).join()", "true,true,true,true"],
  ] as const) assert.deepEqual(run(`String(${/^(?:const|class)/u.test(source) ? `eval(${JSON.stringify(source)})` : source})`), written({ kind: "string", value }), source);
});

test("the built-ins of later editions are taken out, so calling one fails as on GraalJS 21.3.12", () => {
  assert.deepEqual(run("[typeof String.prototype.replaceAll, typeof Array.prototype.at, typeof Object.hasOwn, typeof Array.prototype.findLast].join('|')"),
    written({ kind: "string", value: "function|undefined|undefined|undefined" }));
  for (const source of ["[1].at(0)", "Object.hasOwn({}, 'a')", "[1].toSorted()", "Object.groupBy([], (x) => x)", "'a'.at(0)", "[3].findLastIndex((x) => x)"]) {
    assert.deepEqual(run(source), technicalFailure, source);
  }
});

test("an exception, a syntax error or the timeout is the effect's technical failure, by a code that holds no word of the Script's", () => {
  for (const source of ["throw new Error('x')", "unknownName", "'use strict'; (", "throw 1", "throw null"]) {
    assert.deepEqual(run(source), technicalFailure, source);
  }
  const late = { ...technicalFailure, scriptFailure: "script-time-exceeded" };
  for (const source of ["while (true) {}", "try { while (true) {} } catch (e) { 1 }", "function again() { Promise.resolve().then(again); } again()"]) assert.deepEqual(run(source), late, source);
});

test("nothing a Script throws is read outside its time, which no accessor, Proxy or text of it can outlast", () => {
  const forever = "{ for (;;); }";
  const started = performance.now();
  for (const source of [`throw { toString() ${forever} }`, `throw Object.defineProperty(new Error(), "code", { get() ${forever} })`,
    `throw Object.defineProperty(new Error(), "stack", { get() ${forever} })`, `Error.prepareStackTrace = () => ${forever}; throw new Error()`,
    `throw new (class extends Error { get name() ${forever} })()`, `throw new Proxy(new Error(), { get() ${forever}, getPrototypeOf() ${forever} })`,
    `throw Object.setPrototypeOf(new Error(), new Proxy({}, { get() ${forever}, getPrototypeOf() ${forever} }))`,
    "const { proxy, revoke } = Proxy.revocable({}, {}); revoke(); throw proxy", "throw 'x'.repeat(2 ** 28)"]) {
    assert.deepEqual(run(source), technicalFailure, source);
  }
  assert.ok(performance.now() - started < 5_000);
});

test("the format is read ignoring ASCII case, and any other language is a host refusal", () => {
  for (const format of ["JavaScript", "ECMAScript", "js", "JS"]) assert.deepEqual(run("1", "result", [], format), written({ kind: "integer", value: 1 }), format);
  for (const format of ["groovy", "juel", "javascrİpt"]) assert.throws(() => run("1", null, [], format), UnsupportedScriptFormat, format);
});
