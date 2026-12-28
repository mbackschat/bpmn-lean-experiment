/**
 * When an instance that is asked for its receivers counts as one that does not answer
 * ([population ingress](../../../docs/kernel/ARCHITECTURE-SPEC.md#population-ingress)). Whether it waits for a Message or a
 * Signal only its Workflow tells, so a command cannot go on past one whose Worker cannot run it: the command that asks is
 * refused, as long as it reached nobody, and those behind it go on.
 *
 * The first one costs `silenceLimit`. A release that breaks one instance mostly breaks many, so from then on, and until each
 * instance refused for has answered, shown otherwise that it runs or lapsed (`silenceKeptMs`), the ingress's Run refuses a
 * command for any instance that fails twice in a row within it. One failure alone never refuses.
 *
 * Only attempts of the asking Activity count in which the instance's registry shard answered, and no time in which nobody
 * could ask (`silenceGapMs`), so that a Worker or a server that is away refuses nobody. Time is the server's, the instant it
 * scheduled an attempt (`currentAttemptScheduledTimestampMs`): a silence begins with the attempt after the first that found
 * it, since that one may have waited for a Worker before it asked, and never counts more than has passed.
 */

/** A command whose scan met an instance that did not answer; the instance stays registered. */
export const receiverUnansweredCode = "host.population.receiverUnanswered";

/** How long an instance is silent before a command is refused for it, while the ingress's Run knows of no other. */
export const silenceLimit = { ms: 600_000 };

/**
 * How far apart two attempts that found a silence may be scheduled for it to go on: an attempt and the pause behind it take
 * at most a minute each, so in a longer time nobody asked.
 */
export const silenceGapMs = 180_000;

/** How many instances it refused commands for an ingress Run remembers, the newest. */
export const silencesKept = 16;

/** An instance that did not answer one command: since when, `null` after a first attempt, and the last attempt that found it so. */
export interface Silence {
  readonly workflowId: string;
  readonly sinceMs: number | null;
  readonly seenMs: number;
}

/**
 * How long after the last refusal for it an instance is remembered: one that was repaired or ended is not asked again, and
 * would have others refused for as long as the ingress's Run lasts.
 */
export const silenceKeptMs = 3_600_000;

/** An instance a command was refused for at `atMs`, by the ingress's clock. */
export interface RefusedFor {
  readonly workflowId: string;
  readonly atMs: number;
}

/** `kept` with `refused` as its newest. */
export const remembered = (kept: readonly RefusedFor[], refused: RefusedFor): readonly RefusedFor[] =>
  [refused, ...kept.filter(({ workflowId }) => workflowId !== refused.workflowId)].slice(0, silencesKept);

/** The Workflow IDs of `kept` that have not lapsed at `nowMs`. */
export const stillSilent = (kept: readonly RefusedFor[], nowMs: number): readonly string[] =>
  kept.filter(({ atMs }) => nowMs - atMs < silenceKeptMs).map(({ workflowId }) => workflowId);

/**
 * What one attempt, scheduled at `nowMs`, knows of silent instances: those the Run refused commands for, `silent`, without
 * the ones this command `heard` from, by their places, and the one the last attempt ended at, `left`.
 */
export class Silences {
  private readonly known: Set<string>;
  private readonly answers: Set<number>;

  constructor(private readonly silent: readonly string[], heard: readonly number[], private left: Silence | null, private readonly nowMs: number) {
    this.answers = new Set(heard);
    this.known = new Set(silent.filter((_workflowId, place) => !this.answers.has(place)));
  }

  /** The places in `silent` of those that answered this command. */
  get heard(): readonly number[] {
    return [...this.answers];
  }

  /** The first of `workflows` to ask side by side: a silent one alone, since it may take the time that the others need. */
  together(workflows: readonly string[]): readonly string[] {
    const first = workflows.findIndex((workflowId) => this.known.has(workflowId) || this.left?.workflowId === workflowId);
    return first < 0 ? workflows : workflows.slice(0, Math.max(1, first));
  }

  /** That `workflowId` did not answer, however often this attempt asked it. */
  found(workflowId: string): Silence {
    const before = this.left?.workflowId === workflowId && this.nowMs - this.left.seenMs <= silenceGapMs ? this.left : null;
    if (before?.seenMs === this.nowMs) return before;
    this.left = { workflowId, sinceMs: before === null ? null : before.sinceMs ?? this.nowMs, seenMs: this.nowMs };
    return this.left;
  }

  /** Whether the command is refused for `silence`. */
  refuses({ sinceMs, seenMs }: Silence): boolean {
    return sinceMs !== null && (this.known.size > 0 || seenMs - sinceMs >= silenceLimit.ms);
  }

  answered(workflowId: string): void {
    if (this.left?.workflowId === workflowId) this.left = null;
    if (this.known.delete(workflowId)) this.answers.add(this.silent.indexOf(workflowId));
  }
}
