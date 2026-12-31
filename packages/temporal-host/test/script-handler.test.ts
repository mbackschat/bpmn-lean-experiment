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

type Binding = { readonly name: string; readonly value: Record<string, unknown> };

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
