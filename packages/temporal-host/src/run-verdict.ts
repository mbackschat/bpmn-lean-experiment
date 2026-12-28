/**
 * What the Worker tells a Run about the admission of its program. No bound of a program bounds what its admission costs, and
 * the SDK ends whatever a Workflow computes for more than 5 s, on every attempt. So no Workflow admits: the Worker asks the
 * admission's thread (`admission-service.ts`) each time it builds the Workflow, before the Workflow exists, and hands over
 * the answer as the Run's second argument (`engine-worker.ts`). It counts for this one building only, and no history holds it.
 */
import { AdmissionOutOfMemory, AdmissionTookTooLong, type AdmissionReporter, type AdmissionVerdict } from "./admission-service.js";
import { RunKind, type ProgramVerdict } from "./host-contract.js";
import type { JsonValue } from "./port.js";

/** What of a Workflow Task's time stays for all else than the verdict: the replay of a full Run above all (`instanceTaskTimeout`). */
const besideVerdictMs = 10_000;

/** How long a Workflow Task of `taskTimeoutMs` may wait for the verdict. A short one, which none of our clients asks for, waits half its time. */
export function verdictWaitMs(taskTimeoutMs: number): number {
  return Math.max(taskTimeoutMs - besideVerdictMs, taskTimeoutMs / 2);
}

/** A Run the Worker is about to build, for the first time or again. */
export interface RunToBuild {
  readonly workflowId: string;
  /** Its first argument as it came, which anyone may have sent. */
  readonly args: unknown;
  /** Whether it completed a Workflow Task before. */
  readonly replaying: boolean;
  readonly taskTimeoutMs: number;
}

export interface Judges {
  readonly admit: (program: JsonValue, waitMs: number, report: AdmissionReporter) => Promise<AdmissionVerdict>;
  /** Whether the server still holds the Run open. */
  readonly open: () => Promise<boolean>;
  readonly warn: (message: string, about: Readonly<Record<string, unknown>>) => void;
  /** Aborted once the Worker is told to stop. */
  readonly stopping: AbortSignal;
}

/** The program of a first Run that goes on is refused, as only an admission stricter than its start's does. */
export class RefusedWhileRunning extends Error {
  override readonly name = "RefusedWhileRunning";
}

const goesOn: ProgramVerdict = { refused: null };

/**
 * The verdict the Workflow is built with. A throw fails the Workflow Task, which Temporal repeats: nothing of the Run is
 * lost, and its next attempt may meet the finished answer or another Worker.
 *
 * A program whose own check takes too long or too much memory goes on, since repeating it helps nobody and a failing Task
 * would hold an instance that ran until now. The kernel's bounds hold whatever admission says; what a program that
 * admission would refuse then does, no proof covers, so the log names the instance.
 */
export async function programVerdict(run: RunToBuild, judges: Judges): Promise<ProgramVerdict> {
  const { kind, program } = (run.args ?? {}) as { readonly kind?: unknown; readonly program?: JsonValue };
  // The Workflow tells its caller itself what a program is that nobody can decode.
  if (program === undefined) return goesOn;
  const answer = await unlessStopping(judges.stopping, judges.admit(program, verdictWaitMs(run.taskTimeoutMs), () => undefined));
  if (answer === "undecodable") return goesOn;
  if ("unfinished" in answer) {
    const { unfinished } = answer;
    if (!(unfinished instanceof AdmissionTookTooLong || unfinished instanceof AdmissionOutOfMemory)) throw unfinished;
    judges.warn("An instance runs a program whose check did not finish", { workflowId: run.workflowId, reason: unfinished.message });
    return goesOn;
  }
  const refused = answer.refusals[0]?.code ?? null;
  // Its Workflow would answer the refusal as a start does and so end the Run: sdk-core sends a replayed Run's end, which its
  // history lacks, with the next live Task (SDK 1.27.0; hosted run 52329806588, 2026-12-28). A continued Run throws by itself.
  if (refused !== null && kind !== RunKind.Continue && run.replaying && await judges.open()) {
    throw new RefusedWhileRunning(`the admission of this version refuses the program of a running instance: ${refused}`);
  }
  return { refused };
}

/** `work`, given up once `stopping` aborts, so that no wait for a verdict keeps a Worker that is told to stop. */
function unlessStopping<T>(stopping: AbortSignal, work: Promise<T>): Promise<T> {
  return new Promise((resolve, reject) => {
    const stop = (): void => { reject(new Error("the Worker stops before the program is checked; another one takes the Workflow Task")); };
    if (stopping.aborted) stop();
    stopping.addEventListener("abort", stop, { once: true });
    work.then(resolve, reject).finally(() => { stopping.removeEventListener("abort", stop); });
  });
}
