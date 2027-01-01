/**
 * What the Worker tells a Run about the admission of its program. No bound of a program bounds what its admission costs, and
 * the SDK ends whatever a Workflow computes for more than 5 s, on every attempt. So no Workflow admits: the Worker asks the
 * admission's process (`admission-service.ts`) each time it builds the Workflow, before the Workflow exists, and hands over
 * the answer as the Run's second argument (`engine-worker.ts`). It counts for this one building only, and no history holds it.
 */
import { AdmissionOutOfMemory, AdmissionRepeated, AdmissionTookTooLong, type AdmissionReporter, type AdmissionVerdict } from "./admission-service.js";
import { RunKind, admissionNoVerdictCode, type ProgramVerdict } from "./host-contract.js";
import { assertNever } from "./host-machine.js";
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

/** How a first Run ended, by the server's records: the code its Workflow refused its program with, `null` for any other end. */
export type RunEnd = Readonly<{ refused: string | null }>;

export interface Judges {
  readonly admit: (program: JsonValue, waitMs: number, report: AdmissionReporter) => Promise<AdmissionVerdict>;
  /** How the Run ended, `open` while it may go on, a paused one included, and `unknown` to a replay Worker, which has no server. */
  readonly end: () => Promise<RunEnd | "open" | "unknown">;
  readonly warn: (message: string, about: Readonly<Record<string, unknown>>) => void;
  /** Aborted once the Worker is told to stop. */
  readonly stopping: AbortSignal;
}

/** This release cannot run the program of an instance that another one began, so its Workflow Task or Query fails here. */
export class UnfitRelease extends Error {
  override readonly name = "UnfitRelease";
}

/** Tells the Worker's log of an admission that needed its repeat. Why one gave no verdict reaches the log by what becomes of the Run or the Activity. */
const tellingRepeat = (warn: Judges["warn"], about: Readonly<Record<string, unknown>> = {}): AdmissionReporter => (error) => {
  if (error instanceof AdmissionRepeated) warn(error.message, { ...about, reason: error.cause.message });
};

const goesOn: ProgramVerdict = { refused: null };

/**
 * The verdict the Workflow is built with
 * ([table](../../../docs/TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#verdict-before-the-workflow)). A throw fails the Workflow Task,
 * which Temporal repeats: nothing of the Run is lost, and its next attempt may meet the finished answer or another Worker.
 *
 * A Workflow that is replayed has to do what its history holds. One whose program this release refuses would end instead,
 * and sdk-core sends the end of a replayed Run, which its history lacks, with the next live Task (SDK 1.27.0; hosted run
 * 52329806588, 2026-12-28). So the server is asked how such a first Run stands; a continued Run throws by itself.
 */
export async function programVerdict(run: RunToBuild, judges: Judges): Promise<ProgramVerdict> {
  const { kind, program, population } = (run.args ?? {}) as { readonly kind?: unknown; readonly program?: JsonValue; readonly population?: unknown };
  // The Workflow tells its caller itself what a program is that nobody can decode.
  if (program === undefined) return goesOn;
  const answer = await unlessStopping(judges.stopping, judges.admit(program, verdictWaitMs(run.taskTimeoutMs), tellingRepeat(judges.warn, { workflowId: run.workflowId })));
  const judged = judgement(answer);
  if (judged.kind === "admitted") return goesOn;
  const first = kind !== RunKind.Continue;
  const end = first && run.replaying ? await judges.end() : "unknown";
  if (typeof end === "object" && end.refused !== null) return { refused: end.refused };
  switch (judged.kind) {
    case "unfinished":
      // Nothing of it ran yet, and nobody judged it: a program in a population was, as its deployment registered (`judgedDeployment`).
      if (first && !run.replaying && population == null) return { refused: admissionNoVerdictCode };
      // Repeating the check helps nobody, and a failing Task would hold an instance that ran until now. The kernel's bounds
      // hold whatever admission says; what a program that admission would refuse then does, no proof covers.
      judges.warn("An instance runs a program whose check did not finish", { workflowId: run.workflowId, reason: judged.reason });
      return goesOn;
    case "undecodable":
      if (end !== "unknown") throw new UnfitRelease("the program of an instance that another release began cannot be read by this one");
      return goesOn;
    case "refused":
      if (end === "open") throw new UnfitRelease(`the admission of this release refuses the program of a running instance: ${judged.code}`);
      return end === "unknown" ? { refused: judged.code } : goesOn;
  }
  return assertNever(judged);
}

type Judgement = Readonly<{ kind: "admitted" } | { kind: "undecodable" } | { kind: "refused"; code: string } | { kind: "unfinished"; reason: string }>;

/** What `answer` says of the program; throws what says nothing of it, a check nobody got to or that broke, for Temporal to repeat. */
function judgement(answer: AdmissionVerdict): Judgement {
  if (answer === "undecodable") return { kind: "undecodable" };
  if ("unfinished" in answer) {
    const { unfinished } = answer;
    if (!(unfinished instanceof AdmissionTookTooLong || unfinished instanceof AdmissionOutOfMemory)) throw unfinished;
    return { kind: "unfinished", reason: unfinished.message };
  }
  const [refusal] = answer.refusals;
  return refusal === undefined ? { kind: "admitted" } : { kind: "refused", code: refusal.code };
}

/** How long a deployment's program may wait for its check within one attempt of its Activity, which has a minute: it takes 10 s, and others may stand before it. */
const deploymentWaitMs = 40_000;

/**
 * The verdict on a program that is to be registered, `admissionNoVerdictCode` where its check does not finish: an Activity of
 * the ingress asks, before it computes anything of the program (`PopulationActivities.judgeProgram`).
 */
export async function judgedDeployment(program: JsonValue, admit: Judges["admit"], warn: Judges["warn"]): Promise<ProgramVerdict> {
  const judged = judgement(await admit(program, deploymentWaitMs, tellingRepeat(warn)));
  switch (judged.kind) {
    case "admitted": return goesOn;
    case "refused": return { refused: judged.code };
    case "undecodable":
    case "unfinished": return { refused: admissionNoVerdictCode };
  }
  return assertNever(judged);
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
