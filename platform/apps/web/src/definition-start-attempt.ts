import { ProcessInstanceStartStatus, PublicApiErrorCode, undecidedStartRetrySeconds } from "@bpmn-lean/platform-contracts";
import type {
  DefinitionVersionStartCommand,
  DeployedDefinitionVersion,
  ProcessInstanceStartResult,
} from "@bpmn-lean/platform-contracts";

import { DefinitionApiError } from "./definitions-api.ts";
import type { DefinitionApiClient } from "./definitions-api.ts";
import { adviseUnlessRefused } from "./definition-submission-advice.ts";

/** The starts without an instance whose identities a page keeps; a form's values can be large, so it cannot keep them all. */
export const rememberedStarts = 50;

/** Whoever looks a start up needs these; from the start ID the server's README leads to what became of it. */
const tellOperations = (startId: string): string =>
  `the operations group the process, the version and the start ID ${startId}.`;

/** No new start is advised after an open outcome, since Operations lists confirmed starts only. */
const repeatOpenStart = (startId: string): string =>
  `Wait a little, then start again here with the same version, business key and values: that gives the same instance and no second one. The page knows the last ${rememberedStarts} starts without an instance, until it is reloaded; after that, a start is a new one and may give a second instance. If this answer stays, give ${tellOperations(startId)}`;

export const repeatStartHere = (startId: string): string =>
  `The instance may exist already or still start, also where Operations does not list it. ${repeatOpenStart(startId)}`;

/** The engine has such a start for certain and keeps trying by itself. */
export const keepFailingStart = (startId: string): string =>
  `Do not start it anew, also not after the page was reloaded: once the engine goes on, a second instance would run beside this one. Until the page is reloaded, starting again here with the same version, business key and values repeats this start: that gives the same instance and no second one. The page knows the last ${rememberedStarts} starts without an instance. Give ${tellOperations(startId)}`;

/** How often the page repeats a start by itself whose outcome the server does not know yet. */
export const undecidedStartRepeats = 3;

/** In the place of the server's message, which speaks to programs of the URL. */
export const undecidedStart = (startId: string): string =>
  `It is not known yet whether the instance was started. That does not mean that the start failed: the instance may exist already, also where Operations does not list it. The page asked ${undecidedStartRepeats + 1} times. ${repeatOpenStart(startId)}`;

/** Beside the button while the page repeats a start by itself. */
export const stillAsking = "It is not known yet whether the instance was started. The page is asking again.";

const adviceAfter = (startId: string) => (cause: unknown): string =>
  (cause instanceof DefinitionApiError && cause.code === PublicApiErrorCode.StartFailing ? keepFailingStart : repeatStartHere)(startId);

const isUndecided = (cause: unknown): boolean => cause instanceof DefinitionApiError && cause.code === PublicApiErrorCode.StartUndecided;

/**
 * The starts of one page. A start of one version with one business key and one set of values keeps its identity until the server answers with its
 * instance, whatever else is started meanwhile, so sending it again repeats it. One that was rejected stored nothing, and
 * its identity serves on. One that the engine refused has used its identity up, so the same values start anew under another.
 */
export class DefinitionStartAttempts {
  readonly #createStartId: () => string;
  readonly #wait: (seconds: number) => Promise<void>;
  /** The identity of each start without an instance, by version and command, the one sent last at the end. */
  readonly #open = new Map<string, string>();

  constructor(
    createStartId: () => string = () => globalThis.crypto.randomUUID(),
    wait = (seconds: number): Promise<void> => new Promise((resolve) => { setTimeout(resolve, seconds * 1_000); }),
  ) {
    this.#createStartId = createStartId;
    this.#wait = wait;
  }

  /**
   * Starts one instance, and repeats the start a few times by itself while the server does not know its outcome yet, which it tells
   * `onUndecided` before each repeat.
   */
  async start(
    api: Pick<DefinitionApiClient, "start">,
    definition: DeployedDefinitionVersion,
    command: DefinitionVersionStartCommand,
    onUndecided: () => void = () => undefined,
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
    const result = await this.#sendUntilDecided(startId, held !== undefined, () => api.start(definition, startId, command), onUndecided);
    // A repeat of this start may have been answered before, and the same values started anew since.
    if (result.status !== ProcessInstanceStartStatus.Rejected && this.#open.get(values) === startId) this.#open.delete(values);
    return result;
  }

  async #sendUntilDecided(
    startId: string,
    sentBefore: boolean,
    send: () => Promise<ProcessInstanceStartResult>,
    onUndecided: () => void,
  ): Promise<ProcessInstanceStartResult> {
    for (let repeats = 0; ; repeats += 1) {
      const sent = send();
      try {
        return await sent;
      } catch (cause: unknown) {
        // The answer says itself that no instance exists and whether the start is stored.
        if (cause instanceof DefinitionApiError && cause.code === PublicApiErrorCode.OperatorNeeded) throw cause;
        if (!isUndecided(cause)) return await adviseUnlessRefused(adviceAfter(startId), sentBefore || repeats > 0, sent);
        if (repeats === undecidedStartRepeats) throw new Error(undecidedStart(startId), { cause });
        onUndecided();
        await this.#wait(undecidedStartRetrySeconds);
      }
    }
  }
}
