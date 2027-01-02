import { ProcessInstanceStartStatus, PublicApiErrorCode, undecidedStartRetrySeconds } from "@bpmn-lean/platform-contracts";
import type {
  DefinitionVersionStartCommand,
  DeployedDefinitionVersion,
  ProcessInstanceStartResult,
} from "@bpmn-lean/platform-contracts";

import { DefinitionApiError } from "./definitions-api.ts";
import type { DefinitionApiClient } from "./definitions-api.ts";
import { adviseUnlessRefused } from "./definition-submission-advice.ts";
import { isTaken, nothingDone, OpenRequestKind, OpenRequests, rememberedRequests } from "./open-requests.ts";

/** Whoever looks a start up needs these; from the start ID the server's README leads to what became of it. */
const tellOperations = (startId: string): string =>
  `the operations group the process, the version and the start ID ${startId}.`;

const whereKept = `This tab remembers the last ${rememberedRequests} starts without an instance, over a reload too where the browser lets the page store something. Once the tab is closed, and in another tab or browser, a start is a new one and may give a second instance.`;

/** No new start is advised after an open outcome, since Operations lists confirmed starts only. */
const repeatOpenStart = (startId: string): string =>
  `Wait a little, then start again here with the same version, business key and values: that gives the same instance and no second one. ${whereKept} If this answer stays, give ${tellOperations(startId)}`;

export const repeatStartHere = (startId: string): string =>
  `The instance may exist already or still start, also where Operations does not list it. ${repeatOpenStart(startId)}`;

/** The engine has such a start for certain and keeps trying by itself. */
export const keepFailingStart = (startId: string): string =>
  `Do not start it anew, also not in another tab or browser: once the engine goes on, a second instance would run beside this one. Starting again here with the same version, business key and values repeats this start: that gives the same instance and no second one. ${whereKept} Give ${tellOperations(startId)}`;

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
 * instance, whatever else is started meanwhile and also over a reload, so sending it again repeats it. One that was rejected stored
 * nothing, and its identity serves on. One that the engine refused has used its identity up, so the same values start anew under another.
 */
export class DefinitionStartAttempts {
  readonly #createStartId: () => string;
  readonly #wait: (seconds: number) => Promise<void>;
  /** Where the identities are held, also those of the page's other requests. */
  readonly requests: OpenRequests;

  constructor(
    createStartId: () => string = () => globalThis.crypto.randomUUID(),
    wait = (seconds: number): Promise<void> => new Promise((resolve) => { setTimeout(resolve, seconds * 1_000); }),
    requests = new OpenRequests(),
  ) {
    this.#createStartId = createStartId;
    this.#wait = wait;
    this.requests = requests;
  }

  /**
   * Starts one instance, and repeats the start a few times by itself while the server does not know its outcome yet, which it tells
   * `onUndecided` before each repeat. `onEarlierOpen` tells that a rejection leaves an earlier sending of the start open.
   */
  async start(
    api: Pick<DefinitionApiClient, "start">,
    definition: DeployedDefinitionVersion,
    command: DefinitionVersionStartCommand,
    onUndecided: () => void = () => undefined,
    onEarlierOpen: () => void = () => undefined,
  ): Promise<ProcessInstanceStartResult> {
    const sending = await this.requests.send({ kind: OpenRequestKind.Start, definition, values: JSON.stringify(command) }, this.#createStartId);
    const { id: startId, sentBefore } = sending;
    let result: ProcessInstanceStartResult;
    let sendings = 0;
    const send = () => {
      sendings += 1;
      return api.start(definition, startId, command);
    };
    try {
      result = await this.#sendUntilDecided(startId, sentBefore, send, onUndecided);
    } catch (cause: unknown) {
      // The advice added to a failure wraps the server's answer, which says whether anything was done.
      const answer = cause instanceof Error && cause.cause !== undefined ? cause.cause : cause;
      if (nothingDone(answer, sentBefore || sendings > 1)) sending.answered();
      else if (isTaken(answer)) sending.taken();
      else sending.unanswered();
      throw cause;
    }
    if (result.status !== ProcessInstanceStartStatus.Rejected) sending.decided();
    // An earlier sending of this start may still be on its way, and the rejection of a later one says nothing of it.
    else if (sentBefore || sendings > 1) {
      sending.unanswered();
      onEarlierOpen();
    } else sending.answered();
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
        // The answer says itself what is known of the start.
        if (cause instanceof DefinitionApiError && cause.code === PublicApiErrorCode.OperatorNeeded) throw cause;
        // No repeat helps here, and the message speaks of an ID that the page shows nowhere else.
        if (isTaken(cause)) throw new Error(`${(cause as DefinitionApiError).message} The start ID is ${startId}.`, { cause });
        if (!isUndecided(cause)) return await adviseUnlessRefused(adviceAfter(startId), sentBefore || repeats > 0, sent);
        if (repeats === undecidedStartRepeats) throw new Error(undecidedStart(startId), { cause });
        onUndecided();
        await this.#wait(undecidedStartRetrySeconds);
      }
    }
  }
}
