/**
 * Native Lean test drivers.
 *
 * A package test that needs Lean's answer runs the driver's `main` as a native executable built once per source
 * change, not through `lake run`, which interprets the whole kernel on every call: on the hosted runner (2026-10-22)
 * twelve cases took 15.5 s interpreted and 0.51 s native, with byte-identical output. A driver's executable is the
 * `[[lean_exe]]` whose `root` is the driver module, so `lakefile.toml` stays the one list of drivers.
 *
 * A test never builds the driver: after a Lean edit its closure is nearly the whole library, a heavy lane nobody asked
 * for. {@link nativeLeanDriver} checks once per process that the binary is fresh, and the lane or the contributor builds
 * it first, under {@link nativeLeanDriverBuildTimeoutMs} where a script does.
 * The wrapper's `exe` subcommand stays forbidden, because it re-checks and may re-native-compile the closure on each call
 * (CI run 33748926595 spent its job limit that way).
 */
import { readFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

import { runCommand } from "./run-command.ts";

const projectRoot = fileURLToPath(new URL("../", import.meta.url));

/**
 * Allowance for one focused native driver build.
 *
 * Measured on the old library: a cold build of one driver's closure took 3 min 36 s at one Lean thread on the hosted
 * runner (2026-10-22); the kernel's clean executable build is bounded by guard 15's stage budget (`cleanBuildBound`).
 */
export const nativeLeanDriverBuildTimeoutMs = 600_000;

/** Allowance for Lake's freshness check of one driver, which took 0.4 s fresh and 1.1 s stale (2026-12-24). */
const nativeLeanDriverCheckTimeoutMs = 60_000;

/** Each declared `[[lean_exe]]` root module mapped to its executable name, in declaration order. */
export function declaredLeanExecutables(lakefile: string): ReadonlyMap<string, string> {
  const executables = new Map<string, string>();
  for (const block of lakefile.split(/^\[\[lean_exe\]\]$/mu).slice(1)) {
    const table = block.split(/^\[/mu)[0] ?? "";
    const name = /^name = "([^"]+)"$/mu.exec(table)?.[1];
    const root = /^root = "([^"]+)"$/mu.exec(table)?.[1];
    if (name === undefined || root === undefined) {
      throw new TypeError(`[[lean_exe]] block needs a name and a root: ${table.trim()}`);
    }
    executables.set(root, name);
  }
  return executables;
}

/** The declared executable for a `Kernel/<Module>.lean` driver source. */
export function nativeLeanDriverFor(lakefile: string, sourcePath: string): string {
  const relative = /^Kernel\/[\w/]+(?=\.lean$)/u.exec(sourcePath)?.[0];
  if (relative === undefined) {
    throw new TypeError(`${sourcePath} is not a Kernel driver source`);
  }
  const module = relative.replaceAll("/", ".");
  const name = declaredLeanExecutables(lakefile).get(module);
  if (name === undefined) {
    throw new TypeError(`${sourcePath} has no [[lean_exe]] whose root is ${module}`);
  }
  return name;
}

/** What {@link checkedNativeLeanDriver} runs the check with: `runCommand`, or a test's stand-in. */
type CommandRunner = (...call: Parameters<typeof runCommand>) => ReturnType<typeof runCommand>;

/** Lake's exit code under `--no-build` when a target would have to be built (Lake's `noBuildCode`). */
const staleTargetExit = /exited with 3\n/u;

/**
 * The absolute path of the driver's binary, after Lake confirms that it is built from this checkout's Lean sources. A
 * stale or missing binary is an error that names the build command.
 */
export async function checkedNativeLeanDriver(sourcePath: string, run: CommandRunner = runCommand): Promise<string> {
  const name = nativeLeanDriverFor(readFileSync(path.join(projectRoot, "lakefile.toml"), "utf8"), sourcePath);
  try {
    await run("./scripts/lake.sh", ["build", "--no-build", name], {
      cwd: projectRoot,
      env: process.env,
      timeoutMs: nativeLeanDriverCheckTimeoutMs,
    });
  } catch (error: unknown) {
    if (!(error instanceof Error) || !staleTargetExit.test(error.message)) throw error;
    throw new Error(`${name} is not built from this checkout's Lean sources; build it first: ./scripts/lake.sh build ${name}`, { cause: error });
  }
  return path.join(projectRoot, ".lake", "build", "bin", name);
}

const checked = new Map<string, Promise<string>>();

/** {@link checkedNativeLeanDriver}, once per process and driver. */
export function nativeLeanDriver(sourcePath: string): Promise<string> {
  let binary = checked.get(sourcePath);
  if (binary === undefined) {
    binary = checkedNativeLeanDriver(sourcePath);
    checked.set(sourcePath, binary);
  }
  return binary;
}
