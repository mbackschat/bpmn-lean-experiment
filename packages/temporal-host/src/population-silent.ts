/**
 * When an instance that is asked for its receivers counts as one that does not answer
 * ([population ingress](../../../docs/kernel/ARCHITECTURE-SPEC.md#population-ingress)). Whether it waits for a Message or a
 * Signal only its Workflow tells, so a command cannot go on past one whose Worker cannot run it: the command that asks is
 * refused after a time, as long as it reached nobody, and those behind it go on.
 *
 * Only attempts of the asking Activity count in which the instance's registry shard answered, so that a Worker or a server
 * that is away refuses nobody. Time is the server's, the instant it scheduled an attempt (`currentAttemptScheduledTimestampMs`):
 * a silence begins with the attempt after the first that found it, since that one may have waited for a Worker before it
 * asked, and never counts more than has passed.
 */

/** A command whose scan met an instance that did not answer; the instance stays registered. */
export const receiverUnansweredCode = "host.population.receiverUnanswered";

/** How long an instance is silent before a command is refused for it, and how long a silence stands that nobody found again. */
export const silenceLimit = { ms: 600_000 };

/** The silences an ingress Run remembers, the newest: more instances silent at once are each waited for anew. */
export const silencesKept = 16;

/** An instance that did not answer: since when, `null` after a first attempt, and the last attempt that found it so. */
export interface Silence {
  readonly workflowId: string;
  readonly sinceMs: number | null;
  readonly seenMs: number;
}

/** Whether a command is refused for `silence`. */
export const isUnanswered = ({ sinceMs, seenMs }: Silence): boolean => sinceMs !== null && seenMs - sinceMs >= silenceLimit.ms;

/** `kept` with `silence` as its newest. */
export const remembered = (kept: readonly Silence[], silence: Silence): readonly Silence[] =>
  [silence, ...kept.filter(({ workflowId }) => workflowId !== silence.workflowId)].slice(0, silencesKept);

/** The silences one attempt knows, scheduled at `nowMs`, and what it finds of them. */
export class Silences {
  private readonly held: Map<string, Silence>;

  constructor(known: readonly Silence[], private readonly nowMs: number) {
    this.held = new Map(known.filter(({ seenMs }) => nowMs - seenMs < silenceLimit.ms).map((silence) => [silence.workflowId, silence]));
  }

  /** The first of `workflows` to ask side by side: a silent one alone, since it may take the time that the others need. */
  together(workflows: readonly string[]): readonly string[] {
    const silent = workflows.findIndex((workflowId) => this.held.has(workflowId));
    return silent < 0 ? workflows : workflows.slice(0, Math.max(1, silent));
  }

  /** That `workflowId` did not answer, however often this attempt asked it. */
  found(workflowId: string): Silence {
    const held = this.held.get(workflowId);
    if (held?.seenMs === this.nowMs) return held;
    const silence = { workflowId, sinceMs: held === undefined ? null : held.sinceMs ?? this.nowMs, seenMs: this.nowMs };
    this.held.set(workflowId, silence);
    return silence;
  }

  answered(workflowId: string): void {
    this.held.delete(workflowId);
  }
}
