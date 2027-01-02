import assert from "node:assert/strict";
import { readdirSync, readFileSync } from "node:fs";
import path from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

import { deepAssertBudget, nodeCount } from "./deep-assert-budget.ts";

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");

/** A value of `count` nodes: an array of `count - 1` numbers. */
const sized = (count: number): number[] => Array.from({ length: count - 1 }, (_, index) => index);

test("a deep assertion over a value larger than the budget is refused before it compares", () => {
  assert.equal(nodeCount(sized(deepAssertBudget)), deepAssertBudget);
  assert.equal(nodeCount(sized(deepAssertBudget + 10)), deepAssertBudget + 1, "counting stops one past the budget");
  assert.deepEqual(sized(deepAssertBudget), sized(deepAssertBudget));
  const comparisons: Readonly<Record<string, (actual: unknown, expected: unknown) => void>> = {
    deepEqual: assert.deepEqual, deepStrictEqual: assert.deepStrictEqual,
    notDeepEqual: assert.notDeepEqual, notDeepStrictEqual: assert.notDeepStrictEqual,
  };
  for (const [name, compare] of Object.entries(comparisons)) {
    assert.throws(() => compare(sized(deepAssertBudget + 1), sized(deepAssertBudget + 1)), /more than 2000 nodes; compare a large value by digest/u, name);
    assert.throws(() => compare([], sized(deepAssertBudget + 1)), /the expected value holds more than/u, name);
  }
  assert.throws(() => assert.deepEqual({ a: 1 }, { a: 2 }), assert.AssertionError, "a small comparison still fails as it did");
  assert.throws(() => assert.deepEqual(sized(deepAssertBudget + 1), [], "finding 1, finding 2"), /never whole \(ENGINEERING-POLICY\.md\): finding 1, finding 2$/u);
});

test("every engine test command loads the deep-assertion budget", () => {
  const commands = (file: string, preload: string): Array<readonly [string, string, string]> =>
    Object.entries((JSON.parse(readFileSync(path.join(root, file), "utf8")) as { scripts?: Record<string, string> }).scripts ?? {})
      .map(([name, command]) => [`${file} ${name}`, command, preload] as const);
  const engine = [
    ...commands("package.json", "./scripts/deep-assert-budget.ts")
      .filter(([, command]) => /node (?:--import \S+ )?--test[^&]*packages\/(?:kernel|temporal-host|differential|engine-api|bpmn-source)\//u.test(command)),
    ...["bpmn-source", "engine-api", "kernel", "temporal-host", "differential"].flatMap((name) => {
      try {
        return commands(`packages/${name}/package.json`, "../../scripts/deep-assert-budget.ts").filter(([, command]) => /node (?:--import \S+ )?--test/u.test(command));
      } catch {
        return [];
      }
    }),
  ];
  assert.ok(engine.length >= 8, `the engine test commands were found: ${String(engine.length)}`);
  // A repository script that starts the test runner itself passes its arguments as an array.
  const spawners = readdirSync(path.join(root, "scripts")).filter((file) => file.endsWith(".ts") && !/\.(?:test|platform-test)\.ts$/u.test(file))
    .flatMap((file) => readFileSync(path.join(root, "scripts", file), "utf8").split("\n").map((line, index) => [`scripts/${file}:${String(index + 1)}`, line] as const))
    .filter(([, line]) => line.includes('"--test"'));
  assert.ok(spawners.length >= 2, `the scripts that start the test runner were found: ${String(spawners.length)}`);
  for (const [where, line] of spawners) {
    assert.ok(line.includes('"--import", "./scripts/deep-assert-budget.ts", "--test"'), `${where} loads the budget before --test`);
  }
  for (const [where, command, preload] of engine) {
    for (const invocation of command.split("&&").filter((part) => / --test\b/u.test(part) && part.includes("node "))) {
      assert.ok(invocation.includes(`node --import ${preload} --test`), `${where} loads ${preload} before --test`);
    }
  }
});
