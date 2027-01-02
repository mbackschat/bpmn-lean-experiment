import {
  decodePublicSentSignals, decodeSendSignalRequest, decodeSentSignal, matchSentSignalPath, matchSentSignalsPath, sendMessageRequestByteLimit, sentSignalAnswer,
} from "@bpmn-lean/platform-contracts";
import type { InternalFailureReporter, PublicSentSignals, SendSignalRequest, SentSignal } from "@bpmn-lean/platform-contracts";

import { SentCommandHttpRoutes } from "./sent-command-http-routes.js";
import type { SentSignalService } from "./sent-signals.js";

export class SentSignalHttpRoutes extends SentCommandHttpRoutes<SendSignalRequest, SentSignal, PublicSentSignals> {
  constructor({ signals, reportInternalFailure }: Readonly<{ signals: Pick<SentSignalService, "send" | "find" | "list">; reportInternalFailure: InternalFailureReporter }>) {
    super({
      noun: "Signal",
      matchOne: matchSentSignalPath,
      matchList: matchSentSignalsPath,
      requestByteLimit: sendMessageRequestByteLimit,
      decodeRequest: decodeSendSignalRequest,
      async send(commandId, request) {
        const answer = await signals.send(commandId, request);
        return answer.kind === "sent" ? { kind: "sent", sent: answer.signal } : answer;
      },
      find: async (commandId) => await signals.find(commandId),
      list: async (before) => await signals.list(before),
      answer: (signal) => ({ ...sentSignalAnswer(signal.result), body: decodeSentSignal(signal) }),
      page: decodePublicSentSignals,
      forbidden: "Only the operations group may send a Signal, since it reaches everybody who waits for it. Nothing was sent.",
      reportedAs: "SentSignalHttpRoutes",
      reportInternalFailure,
    });
  }
}
