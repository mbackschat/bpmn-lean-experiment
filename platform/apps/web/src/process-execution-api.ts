import {
  decodeCanonicalExecutionPublicationExport,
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
} from "@bpmn-lean/platform-contracts";
import type {
  CommittedTransitionBatch,
  ExecutionHistoryGap,
  ExecutionPublicationExport,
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
  bytes: Uint8Array;
  filename: string;
}>;

/** In local mode nobody reads an instance in the background. Such a server does not say how fresh its reading is, and a shared one always does. */
export type ShownExecution = Aging<ExecutionPublicationExport & Readonly<{ inLocalMode: boolean }>>;

export type ProcessExecutionApi = Readonly<{
  getComplete(instance: PublicProcessInstanceIdentity): Promise<ShownExecution>;
  getExport(instance: PublicProcessInstanceIdentity): Promise<ExecutionPublicationDownload>;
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

  async getComplete(
    requestedInstance: PublicProcessInstanceIdentity,
  ): Promise<ShownExecution> {
    const instance = snapshotInstance(requestedInstance);
    const identity = publicationIdentityForPublicProcessInstance(instance);
    const generation = this.#publicationRequests.begin();
    const batches: CommittedTransitionBatch[] = [];
    const gaps: ExecutionHistoryGap[] = [];
    let afterRevision = 0;
    let observedHead = 0;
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
        const candidate = {
          format: executionPublicationExportFormat,
          ...identity,
          headRevision: page.headRevision,
          batches,
          gaps,
          current: page.current,
        };
        try {
          return withAge({
            ...decodeExecutionPublicationExport(candidate, identity),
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
  ): Promise<ExecutionPublicationDownload> {
    const instance = snapshotInstance(requestedInstance);
    const identity = publicationIdentityForPublicProcessInstance(instance);
    const generation = this.#exportRequests.begin();
    const response = await this.#fetch(this.#url(
      executionPublicationExportPath(identity.processInstanceId),
    ), { headers: { accept: jsonMediaType } });
    this.#requireCurrent(this.#exportRequests, generation);
    if (response.status !== 200) await this.#throwApiError(response);
    requireJsonMediaType(response, "execution publication export");
    const filename = requireAttachmentFilename(response.headers.get("content-disposition"));
    const bytes = new Uint8Array(await response.arrayBuffer());
    this.#requireCurrent(this.#exportRequests, generation);
    try {
      decodeCanonicalExecutionPublicationExport(bytes, identity);
    } catch (cause: unknown) {
      throw new ProcessExecutionProtocolError(
        "execution publication export is not the exact canonical representation",
        { cause },
      );
    }
    return { bytes: bytes.slice(), filename };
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
      throw new ProcessExecutionProtocolError(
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

/** Starts a browser download without reserializing the already verified canonical bytes. */
export function downloadExecutionPublication(
  download: ExecutionPublicationDownload,
): void {
  const owned = new ArrayBuffer(download.bytes.byteLength);
  new Uint8Array(owned).set(download.bytes);
  const url = URL.createObjectURL(new Blob([owned], { type: jsonMediaType }));
  try {
    const anchor = document.createElement("a");
    anchor.href = url;
    anchor.download = download.filename;
    anchor.click();
  } finally {
    URL.revokeObjectURL(url);
  }
}

async function readStrictJson(response: Response): Promise<unknown> {
  requireJsonMediaType(response, "execution publication");
  try {
    return parseWireJson(new Uint8Array(await response.arrayBuffer()));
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
