import { ProcessInstanceStartStatus, PublicApiErrorCode, undecidedStartRetrySeconds } from "@bpmn-lean/platform-contracts";
import type {
  DefinitionVersionStartCommand,
  DeployedDefinitionVersion,
  ProcessInstanceStartResult,
} from "@bpmn-lean/platform-contracts";

import { DefinitionApiError } from "./definitions-api.ts";
import type { DefinitionApiClient } from "./definitions-api.ts";
import { adviseUnlessRefused } from "./submission-refusal.ts";

/** The starts without an instance whose identities a page keeps; a form's values can be large, so it cannot keep them all. */
export const rememberedStarts = 50;

export const repeatStartHere =
  `The instance may start all the same. Start again here with the same version and values: that gives the same instance and no second one. The page knows the last ${rememberedStarts} starts without an instance, until it is reloaded. If this answer stays, look for the instance under Operations; if there is none, reload the page and start again, which is a new start.`;

/** The engine has such a start for certain, and Operations lists no instance of it, so `repeatStartHere` would lead to a second one. */
export const keepFailingStart =
  `Do not start it anew, also not after the page was reloaded: once the engine goes on, a second instance would run beside this one. Until the page is reloaded, starting again here with the same version and values repeats this start: that gives the same instance and no second one. The page knows the last ${rememberedStarts} starts without an instance. Tell the operations group.`;

/** How often the page repeats a start by itself whose outcome the server does not know yet. */
export const undecidedStartRepeats = 3;

/** In the place of the server's message, which speaks to programs of the URL. No new start is advised: the instance may exist unlisted. */
export const undecidedStart =
  `It is not known yet whether the instance was started. That does not mean that the start failed: the instance may exist already, also where Operations does not list it. The page asked ${undecidedStartRepeats + 1} times. Wait a little, then start again here with the same version and values: that gives the same instance and no second one. The page knows the last ${rememberedStarts} starts without an instance, until it is reloaded; after that, a start is a new one and may give a second instance. If this answer stays, tell the operations group.`;

const adviceAfter = (cause: unknown): string =>
  cause instanceof DefinitionApiError && cause.code === PublicApiErrorCode.StartFailing ? keepFailingStart : repeatStartHere;

const isUndecided = (cause: unknown): boolean => cause instanceof DefinitionApiError && cause.code === PublicApiErrorCode.StartUndecided;

/**
 * The starts of one page. A start of one version with one set of values keeps its identity until the server answers with its
 * instance, whatever else is started meanwhile, so sending it again repeats it. One that was rejected stored nothing, and
 * its identity serves on.
 */
export class DefinitionStartAttempts {
  readonly #createStartId: () => string;
  readonly #wait: (seconds: number) => Promise<void>;
  /** The identity of each start without an instance, by version and values, the one sent last at the end. */
  readonly #open = new Map<string, string>();

  constructor(
    createStartId: () => string = () => globalThis.crypto.randomUUID(),
    wait = (seconds: number): Promise<void> => new Promise((resolve) => { setTimeout(resolve, seconds * 1_000); }),
  ) {
    this.#createStartId = createStartId;
    this.#wait = wait;
  }

  /** Starts one instance, and repeats the start a few times by itself while the server does not know its outcome yet. */
  async start(
    api: Pick<DefinitionApiClient, "start">,
    definition: DeployedDefinitionVersion,
    command: DefinitionVersionStartCommand,
  ): Promise<ProcessInstanceStartResult> {
    const values = JSON.stringify([definition.processId, definition.version, command]);
    const held = this.#open.get(values);
    const startId = held ?? this.#createStartId();
    this.#open.delete(values);
    this.#open.set(values, startId);
    for (const oldest of this.#open.keys()) {
      if (this.#open.size <= rememberedStarts) break;
      this.#open.delete(oldest);
    }
    const result = await this.#sendUntilDecided(held !== undefined, () => api.start(definition, startId, command));
    // A repeat of this start may have been answered before, and the same values started anew since.
    if (result.status === ProcessInstanceStartStatus.Started && this.#open.get(values) === startId) this.#open.delete(values);
    return result;
  }

  async #sendUntilDecided(sentBefore: boolean, send: () => Promise<ProcessInstanceStartResult>): Promise<ProcessInstanceStartResult> {
    for (let repeats = 0; ; repeats += 1) {
      const sent = send();
      try {
        return await sent;
      } catch (cause: unknown) {
        if (!isUndecided(cause)) return await adviseUnlessRefused(adviceAfter, sentBefore || repeats > 0, sent);
        if (repeats === undecidedStartRepeats) throw new Error(undecidedStart, { cause });
        await this.#wait(undecidedStartRetrySeconds);
      }
    }
  }
}
