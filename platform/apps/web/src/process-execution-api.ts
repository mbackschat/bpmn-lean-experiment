import {
  decodeExecutionPublicationExport,
  decodePublicExecutionPublicationPage,
  decodePublicApiErrorResponse,
  executionPublicationExportFormat,
  executionPublicationExportPath,
  executionPublicationPath,
  ExecutionPublicationApiErrorCodes,
  ExecutionPublicationUnavailableMessage,
  parseWireJson,
  ProjectionFreshnessHttpHeader,
  publicationIdentityForPublicProcessInstance,
  samePublicationIdentity,
  serializeCanonicalExecutionPublicationValue,
} from "@bpmn-lean/platform-contracts";
import type {
  CommittedTransitionBatch,
  ExecutionHistoryGap,
  ExecutionPublicationExport,
  PublicationIdentity,
  PublicProcessInstanceIdentity,
} from "@bpmn-lean/platform-contracts";

import { thisInstant, withAge } from "./answer-age.ts";
import type { Aging } from "./answer-age.ts";
import { browserFetch } from "./browser-fetch.ts";
import { LatestRequest } from "./latest-request.ts";

const publicationPageLimit = 100;
/**
 * A head page without `current` means an input committed between the engine's publication and state reads, so the
 * client re-reads from the same cursor. Two re-reads absorb an isolated concurrent commit; a head that still moves
 * on the third read is committing faster than one read completes, so the view reports unavailable instead of spinning.
 */
const movedHeadRereadLimit = 2;
const jsonMediaType = "application/json";

export type ExecutionPublicationDownload = Readonly<{
  file: Blob;
  filename: string;
}>;

/** In local mode nobody reads an instance in the background. Such a server does not say how fresh its reading is, and a shared one always does. */
export type ShownExecution = Aging<ExecutionPublicationExport & Readonly<{ inLocalMode: boolean }>>;

export type ProcessExecutionApi = Readonly<{
  /** `held` is what an earlier reading of the instance answered, which this one reads on from. */
  getComplete(instance: PublicProcessInstanceIdentity, held?: ShownExecution): Promise<ShownExecution>;
  /** `end` ends the request, and with it the server's reading, once nobody waits for the file. */
  getExport(instance: PublicProcessInstanceIdentity, end?: AbortSignal): Promise<ExecutionPublicationDownload>;
  invalidate(): void;
}>;

export class ProcessExecutionApiError extends Error {
  readonly status: number;
  readonly code: string;

  constructor(status: number, code: string, message: string) {
    super(message);
    this.name = "ProcessExecutionApiError";
    this.status = status;
    this.code = code;
  }
}

export class ProcessExecutionUnavailableError extends Error {
  /** `message` is the server's reason, where it gave one. */
  constructor(message: string = ExecutionPublicationUnavailableMessage) {
    super(message);
    this.name = "ProcessExecutionUnavailableError";
  }
}

/** An export that began to arrive and did not end. `message` is for the reader of the page. */
export class ProcessExecutionIncompleteDownloadError extends Error {
  constructor(options?: ErrorOptions) {
    super("The file arrived incomplete, so it was not saved. The server's log may say why.", options);
    this.name = "ProcessExecutionIncompleteDownloadError";
  }
}

/** A newer request, or the end of the view, took the place of this one: it says nothing of the publication. */
export class ProcessExecutionSupersededError extends Error {
  constructor() {
    super("The committed execution request was superseded.");
    this.name = "ProcessExecutionSupersededError";
  }
}

export class ProcessExecutionProtocolError extends Error {
  constructor(message: string, options?: ErrorOptions) {
    super(message, options);
    this.name = "ProcessExecutionProtocolError";
  }
}

/** An error that is not the platform's own, as a proxy answers while the server is started anew: it says nothing of the instance. */
export class ProcessExecutionForeignAnswerError extends ProcessExecutionProtocolError {
  constructor(message: string, options?: ErrorOptions) {
    super(message, options);
    this.name = "ProcessExecutionForeignAnswerError";
  }
}

/** HTTP-only client for one complete committed publication and its exact canonical export. */
export class ProcessExecutionApiClient implements ProcessExecutionApi {
  readonly #origin: string;
  readonly #fetch: typeof fetch;
  readonly #publicationRequests = new LatestRequest();
  readonly #exportRequests = new LatestRequest();

  constructor(baseUrl: string | URL, fetcher?: typeof fetch) {
    const url = new URL(baseUrl);
    if (url.protocol !== "http:" && url.protocol !== "https:") {
      throw new TypeError("Process execution API base URL must use HTTP or HTTPS");
    }
    this.#origin = url.origin;
    this.#fetch = fetcher ?? browserFetch;
  }

  /**
   * The complete history of the instance. `held` is what an earlier reading answered: only what follows its head is asked for, so
   * that an instance that did not go on costs one request however long its history is. Where the server refuses that cursor or
   * answers what does not go on from `held`, as it can after a restore of its database, everything is loaded anew, once.
   */
  async getComplete(
    requestedInstance: PublicProcessInstanceIdentity,
    held?: ShownExecution,
  ): Promise<ShownExecution> {
    const instance = snapshotInstance(requestedInstance);
    const identity = publicationIdentityForPublicProcessInstance(instance);
    const generation = this.#publicationRequests.begin();
    if (held !== undefined && samePublicationIdentity(held, identity)) {
      try {
        return await this.#readOn(identity, generation, held);
      } catch (error: unknown) {
        if (!doesNotGoOn(error)) throw error;
      }
    }
    return await this.#readOn(identity, generation);
  }

  async #readOn(identity: PublicationIdentity, generation: number, held?: ShownExecution): Promise<ShownExecution> {
    const batches: CommittedTransitionBatch[] = [...held?.batches ?? []];
    const gaps: ExecutionHistoryGap[] = [...held?.gaps ?? []];
    let afterRevision = held?.headRevision ?? 0;
    let observedHead = afterRevision;
    let movedHeadReads = 0;

    while (true) {
      const response = await this.#fetch(this.#url(executionPublicationPath({
        processInstanceId: identity.processInstanceId,
        afterRevision,
        limit: publicationPageLimit,
      })), { headers: { accept: jsonMediaType } });
      const cameAt = thisInstant();
      this.#requireCurrent(this.#publicationRequests, generation);
      if (response.status !== 200) await this.#throwApiError(response);
      const value = await readStrictJson(response);
      this.#requireCurrent(this.#publicationRequests, generation);
      let page;
      try {
        page = decodePublicExecutionPublicationPage(value, {
          ...identity,
          afterRevision,
          limit: publicationPageLimit,
        });
      } catch (cause: unknown) {
        throw new ProcessExecutionProtocolError(
          "execution publication page violates the public contract",
          { cause },
        );
      }
      if (page.headRevision < observedHead) {
        throw new ProcessExecutionProtocolError("execution publication head revision regressed");
      }
      observedHead = page.headRevision;
      if (page.pageThroughRevision === page.headRevision && page.current === null) {
        movedHeadReads += 1;
        if (movedHeadReads > movedHeadRereadLimit) throw new ProcessExecutionUnavailableError();
        continue;
      }
      batches.push(...page.batches);
      gaps.push(...page.gaps);
      if (page.current !== null) {
        const candidate: ExecutionPublicationExport = {
          format: executionPublicationExportFormat,
          ...identity,
          headRevision: page.headRevision,
          batches,
          gaps,
          current: page.current,
        };
        try {
          return withAge({
            // What is read on is whole by construction, as each page is checked to begin at the revision asked from. Checking
            // all of it again at each reading would cost with the length of the history.
            ...held === undefined ? decodeExecutionPublicationExport(candidate, identity) : candidate,
            inLocalMode: !response.headers.has(ProjectionFreshnessHttpHeader.ObservedAfterEpochMs),
          }, response.headers, cameAt);
        } catch (cause: unknown) {
          throw new ProcessExecutionProtocolError(
            "complete execution publication violates the public contract",
            { cause },
          );
        }
      }
      if (page.pageThroughRevision <= afterRevision) {
        throw new ProcessExecutionProtocolError("execution publication page made no progress");
      }
      afterRevision = page.pageThroughRevision;
    }
  }

  async getExport(
    requestedInstance: PublicProcessInstanceIdentity,
    end?: AbortSignal,
  ): Promise<ExecutionPublicationDownload> {
    const identity = publicationIdentityForPublicProcessInstance(requestedInstance);
    const generation = this.#exportRequests.begin();
    const response = await this.#fetch(this.#url(
      executionPublicationExportPath(identity.processInstanceId),
    ), { headers: { accept: jsonMediaType }, signal: end ?? null });
    this.#requireCurrent(this.#exportRequests, generation);
    if (response.status !== 200) await this.#throwApiError(response);
    requireJsonMediaType(response, "execution publication export");
    const filename = requireAttachmentFilename(response.headers.get("content-disposition"));
    const file = await wholeFile(response, identity.processInstanceId);
    this.#requireCurrent(this.#exportRequests, generation);
    return { file, filename };
  }

  invalidate(): void {
    this.#publicationRequests.invalidate();
    this.#exportRequests.invalidate();
  }

  #url(pathname: string): URL {
    return new URL(pathname, this.#origin);
  }

  #requireCurrent(requests: LatestRequest, generation: number): void {
    if (!requests.isCurrent(generation)) {
      throw new ProcessExecutionSupersededError();
    }
  }

  async #throwApiError(response: Response): Promise<never> {
    let decoded;
    try {
      decoded = decodePublicApiErrorResponse(
        await readStrictJson(response),
        ExecutionPublicationApiErrorCodes,
      );
    } catch (cause: unknown) {
      throw new ProcessExecutionForeignAnswerError(
        "execution publication API error violates the public contract",
        { cause },
      );
    }
    if (response.status === 503 && decoded.error.code === "executionPublicationUnavailable") {
      throw new ProcessExecutionUnavailableError(decoded.error.message);
    }
    throw new ProcessExecutionApiError(
      response.status,
      decoded.error.code,
      decoded.error.message,
    );
  }
}

/** Starts a browser download of the file as it arrived. */
export function downloadExecutionPublication(
  download: ExecutionPublicationDownload,
): void {
  const url = URL.createObjectURL(download.file);
  try {
    const anchor = document.createElement("a");
    anchor.href = url;
    anchor.download = download.filename;
    anchor.click();
  } finally {
    URL.revokeObjectURL(url);
  }
}

/** Whether the server refused the cursor or answered what does not go on from what is held. Of an error page that is not the server's neither is known. */
function doesNotGoOn(error: unknown): boolean {
  return (error instanceof ProcessExecutionProtocolError && !(error instanceof ProcessExecutionForeignAnswerError)) || (error instanceof ProcessExecutionApiError && error.status === 400);
}

async function readStrictJson(response: Response): Promise<unknown> {
  requireJsonMediaType(response, "execution publication");
  // A body that breaks off is no answer, and its error stays what it is: only what came in full can break the contract.
  const bytes = new Uint8Array(await response.arrayBuffer());
  try {
    return parseWireJson(bytes);
  } catch (cause: unknown) {
    throw new ProcessExecutionProtocolError(
      "execution publication API returned malformed JSON",
      { cause },
    );
  }
}

function requireJsonMediaType(response: Response, label: string): void {
  const mediaType = response.headers.get("content-type")
    ?.split(";", 1)[0]?.trim().toLowerCase();
  if (mediaType !== jsonMediaType) {
    throw new ProcessExecutionProtocolError(`${label} has an unexpected media type`);
  }
}

/**
 * The body of an answer, as a file only where all of it came. The page does not read it: the server judges the history that
 * it sends, part by part, and ends the answer short where it finds a fault too late to refuse.
 */
async function wholeFile(response: Response, processInstanceId: string): Promise<Blob> {
  let file: Blob;
  try {
    file = await response.blob();
  } catch (cause: unknown) {
    throw new ProcessExecutionIncompleteDownloadError({ cause });
  }
  const length = response.headers.get("content-length");
  // Where a coding is named, the length is that of the coded bytes, and the file holds the decoded ones.
  if (length !== null && response.headers.get("content-encoding") === null && file.size !== Number(length)) {
    throw new ProcessExecutionIncompleteDownloadError();
  }
  if (!await endsAsWhole(file, processInstanceId)) throw new ProcessExecutionIncompleteDownloadError();
  return file;
}

/**
 * Whether `file` ends as a whole export does. A proxy may drop the length and end an answer by closing the connection, which
 * looks like the answer's own end. The file is canonical JSON, whose last two members are the head revision and the
 * instance, and the server writes them after every batch. An occurrence within a batch ends with the instance too, so the
 * head revision before it is looked for as well.
 */
async function endsAsWhole(file: Blob, processInstanceId: string): Promise<boolean> {
  const named = serializeCanonicalExecutionPublicationValue({ processInstanceId }).subarray(1);
  // Forty bytes are more than the head revision and its name take.
  const end = await file.slice(-(named.byteLength + 40)).text();
  const last = new TextDecoder().decode(named);
  return end.endsWith(last) && /"headRevision":\d+,$/u.test(end.slice(0, -last.length));
}

function requireAttachmentFilename(value: string | null): string {
  const match = /^attachment; filename="([A-Za-z0-9._-]+\.json)"$/u.exec(value ?? "");
  if (match?.[1] === undefined || !match[1].startsWith("execution-")) {
    throw new ProcessExecutionProtocolError(
      "execution publication export has an invalid attachment filename",
    );
  }
  return match[1];
}

function snapshotInstance(
  instance: PublicProcessInstanceIdentity,
): PublicProcessInstanceIdentity {
  return structuredClone(instance);
}
