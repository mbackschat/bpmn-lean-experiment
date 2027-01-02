import { decodePublicSentSignals, decodeSentSignal, sentSignalAnswer, sentSignalPath, sentSignalsPath } from "@bpmn-lean/platform-contracts";
import type { PublicSentSignals, SendSignalRequest, SentSignal } from "@bpmn-lean/platform-contracts";

import { SentCommandsApiClient } from "./sent-commands-api.ts";
import type { SentCommandsApi } from "./sent-commands-api.ts";

export type SentSignalsApi = SentCommandsApi<SendSignalRequest, SentSignal, PublicSentSignals>;

/** Same-origin client of the Signals that are sent by their names. */
export class SentSignalsApiClient extends SentCommandsApiClient<SendSignalRequest, SentSignal, PublicSentSignals> {
  constructor(baseUrl: string | URL, fetcher?: typeof fetch) {
    super({
      noun: "Signal", path: sentSignalPath, listPath: sentSignalsPath, decode: decodeSentSignal, decodePage: decodePublicSentSignals,
      statusOf: (result) => sentSignalAnswer(result).status,
      isOf: (sent, { name }) => sent.name === name,
    }, baseUrl, fetcher);
  }
}
