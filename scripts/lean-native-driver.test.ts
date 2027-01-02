import assert from "node:assert/strict";
import { test } from "node:test";

import { checkedNativeLeanDriver, declaredLeanExecutables, nativeLeanDriverFor } from "./lean-native-driver.ts";

const lakefile = `name = "example"

[[lean_lib]]
name = "Kernel"

[[lean_exe]]
name = "kernelRun"
root = "Kernel.Run"

[[lean_exe]]
root = "Kernel.Nested.OtherMain"
name = "emitOther"
`;

test("declared executables map each driver root module to its executable name", () => {
  assert.deepEqual([...declaredLeanExecutables(lakefile)], [
    ["Kernel.Run", "kernelRun"],
    ["Kernel.Nested.OtherMain", "emitOther"],
  ]);
});

test("a driver source resolves to the executable whose root is its module", () => {
  assert.equal(nativeLeanDriverFor(lakefile, "Kernel/Run.lean"), "kernelRun");
  assert.equal(nativeLeanDriverFor(lakefile, "Kernel/Nested/OtherMain.lean"), "emitOther");
});

test("an undeclared driver or a non-driver path is refused rather than interpreted", () => {
  assert.throws(() => nativeLeanDriverFor(lakefile, "Kernel/MissingMain.lean"),
    /Kernel\/MissingMain\.lean has no \[\[lean_exe\]\] whose root is Kernel\.MissingMain/u);
  assert.throws(() => nativeLeanDriverFor(lakefile, "scripts/ExampleMain.lean"), /not a Kernel driver source/u);
  assert.throws(() => nativeLeanDriverFor(lakefile, "BpmnSemantics/ExampleMain.lean"), /not a Kernel driver source/u);
});

const driverSource = "Kernel/Run.lean";

test("a fresh driver is checked without a build and resolves to its binary", async () => {
  const calls: ReadonlyArray<string>[] = [];
  const binary = await checkedNativeLeanDriver(driverSource, async (command, args) => {
    calls.push([command, ...args]);
    return { stdout: "", stderr: "" };
  });
  assert.deepEqual(calls, [["./scripts/lake.sh", "build", "--no-build", "kernelRun"]]);
  assert.match(binary, /\/\.lake\/build\/bin\/kernelRun$/u);
});

test("a stale driver fails with the command that builds it", async () => {
  await assert.rejects(
    checkedNativeLeanDriver(driverSource, async () => { throw new Error("./scripts/lake.sh exited with 3\nerror: target is out-of-date"); }),
    /kernelRun is not built from this checkout's Lean sources; build it first: \.\/scripts\/lake\.sh build kernelRun/u,
  );
});

test("any other failure of the check is reported as it is", async () => {
  const refused = new Error("./scripts/lake.sh exited with 75\nLEAN_BUILD_REFUSED another Lean build is active");
  await assert.rejects(checkedNativeLeanDriver(driverSource, async () => { throw refused; }), refused);
});
