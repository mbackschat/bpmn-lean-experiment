import { TemporalSettingsError } from "@bpmn-lean/platform-engine-gateway";
import { writeFailureLine, writeToStderr } from "@bpmn-lean/platform-failure-log";
import type {
  RecoveryCause,
  RecoveryLoopRun,
} from "@bpmn-lean/platform-recovery-runtime";

import type {
  RecoveryWorkerFamily,
  SupervisedRecoveryLoop,
} from "./family-loops.js";
import { recoveryWorkerFamilies } from "./family-loops.js";

export type RecoveryRunReport = Readonly<{
  family: RecoveryWorkerFamily;
  run: RecoveryLoopRun;
}>;

export type RecoveryRunReporter = (
  report: RecoveryRunReport,
) => void | Promise<void>;

/** Told after each batch whether the family could not list or claim its items. */
export type FamilyNote = (family: RecoveryWorkerFamily, isFailing: boolean) => void;

export type CloseableOwner = Readonly<{ close(): void | Promise<void> }>;

export class RecoveryWorkerInfrastructureError extends Error {
  readonly family: RecoveryWorkerFamily;

  /** `cause` is `null` where the family's loop ended without an error although nobody stopped it. */
  constructor(family: RecoveryWorkerFamily, cause: RecoveryCause) {
    super(`recovery-worker family ${family} reported an infrastructure failure`, cause === null ? undefined : { cause: cause.error });
    this.name = "RecoveryWorkerInfrastructureError";
    this.family = family;
  }
}

/** Supervises one closed loop set and owns deterministic, idempotent shutdown ordering. */
export class RecoveryWorkerRuntime {
  readonly #loops: readonly SupervisedRecoveryLoop[];
  readonly #engineOwner: CloseableOwner;
  readonly #postgresqlOwner: CloseableOwner;
  readonly #report: RecoveryRunReporter;
  readonly #noteFamily: FamilyNote;
  readonly #controller = new AbortController();
  #runPromise: Promise<void> | null = null;
  #closePromise: Promise<void> | null = null;

  constructor(
    loops: readonly SupervisedRecoveryLoop[],
    engineOwner: CloseableOwner,
    postgresqlOwner: CloseableOwner,
    report: RecoveryRunReporter = reportRecoveryRun,
    noteFamily: FamilyNote = () => undefined,
  ) {
    this.#loops = snapshotLoops(loops);
    this.#engineOwner = engineOwner;
    this.#postgresqlOwner = postgresqlOwner;
    this.#report = report;
    this.#noteFamily = noteFamily;
  }

  run(): Promise<void> {
    if (this.#closePromise !== null) {
      return Promise.reject(new Error("recovery-worker runtime is closed"));
    }
    this.#runPromise ??= this.#runAll();
    return this.#runPromise;
  }

  close(): Promise<void> {
    this.#closePromise ??= this.#closeAll();
    return this.#closePromise;
  }

  async #runAll(): Promise<void> {
    let firstFailure: unknown;
    const running = this.#loops.map(async (loop) => {
      try {
        await loop.runUntilAborted(this.#controller.signal, async (run, storeFailure, familyFailure) => {
          this.#noteFamily(loop.family, familyFailure !== null);
          await this.#report({ family: loop.family, run: { ...run } });
          if (run.errors > 0) {
            throw new RecoveryWorkerInfrastructureError(loop.family, storeFailure);
          }
        });
        if (!this.#controller.signal.aborted) {
          throw new RecoveryWorkerInfrastructureError(loop.family, null);
        }
      } catch (error: unknown) {
        firstFailure ??= error;
        this.#controller.abort();
      }
    });
    await Promise.all(running);
    if (firstFailure !== undefined) throw firstFailure;
  }

  async #closeAll(): Promise<void> {
    this.#controller.abort();
    let firstFailure: unknown;
    if (this.#runPromise !== null) {
      try {
        await this.#runPromise;
      } catch (error: unknown) {
        firstFailure ??= error;
      }
    }
    for (const owner of [this.#engineOwner, this.#postgresqlOwner]) {
      try {
        await owner.close();
      } catch (error: unknown) {
        firstFailure ??= error;
      }
    }
    if (firstFailure !== undefined) throw firstFailure;
  }
}

/** Tells the operator once why the worker ended: a wrong setting of the engine's connection in its own words, which quote no value, anything else by class and place. */
export function reportRecoveryWorkerFailure(error: unknown, writeLine: (line: string) => void = writeToStderr): void {
  if (error instanceof TemporalSettingsError) {
    writeLine(`${error.message}\n`);
    return;
  }
  const family = error instanceof RecoveryWorkerInfrastructureError ? { family: error.family } : {};
  writeFailureLine({ event: "recoveryWorkerFailure", message: "The recovery worker ended", ...family }, error, writeLine);
}

/** Emits bounded domain counters only, never exception text or credentials. */
export function reportRecoveryRun(report: RecoveryRunReport): void {
  if (
    report.run.claimed === 0 &&
    report.run.completed === 0 &&
    report.run.retried === 0 &&
    report.run.permanentlyFailed === 0 &&
    report.run.leaseLost === 0 &&
    report.run.errors === 0
  ) {
    return;
  }
  process.stdout.write(`${JSON.stringify({ family: report.family, ...report.run })}\n`);
}

function snapshotLoops(
  loops: readonly SupervisedRecoveryLoop[],
): readonly SupervisedRecoveryLoop[] {
  if (loops.length !== recoveryWorkerFamilies.length) {
    throw new TypeError(`recovery-worker runtime requires exactly ${recoveryWorkerFamilies.length} loops`);
  }
  const byFamily = new Map(loops.map((loop) => [loop.family, loop]));
  if (byFamily.size !== recoveryWorkerFamilies.length ||
      recoveryWorkerFamilies.some((family) => !byFamily.has(family))) {
    throw new TypeError("recovery-worker runtime requires the closed loop family set");
  }
  return recoveryWorkerFamilies.map((family) => byFamily.get(family)!);
}
