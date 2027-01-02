/** What the sendings of a Message and of a Signal by its name have in common: each reaches the engine once under its sender's identifier. */
import { createHash } from "node:crypto";

import {
  EnginePopulationCommandStatus,
  EnginePopulationResultStatus,
  observeEnginePopulationResult,
  type EngineHost,
  type EnginePopulationCommandAnswer,
  type EnginePopulationCommandResult,
} from "@bpmn-lean/engine-api";
import type { EngineRefusal, OpenSendResult } from "@bpmn-lean/platform-contracts";

import { publicCode, thrownMessageAnswer, unresolvedAnswer, type UnsettledMessage } from "./message-answer.js";
import { engineRefusal, engineRefusalReason } from "./refusal-reason.js";

/** What became of a sending, `conflict` where the engine keeps another one under its identifier. */
export type SendingAnswer<Result> = Readonly<{ kind: "answered"; result: Result }> | Readonly<{ kind: "conflict" }>;

/** The identifier under which the engine gets what its sender calls `commandId`, apart from those of every other `domain`. */
export function sendingCommandId(domain: string, commandId: string): string {
  return `${domain}-sha256:${createHash("sha256").update(JSON.stringify([domain, commandId]), "utf8").digest("hex")}`;
}

/** How long an answer waits for the name of the instance that called the one that was met. */
export const hostingAskedMs = 2_000;

type Settling<Final> = Readonly<{
  host: EngineHost;
  commandId: string;
  contentSha256: string;
  resultOf(result: Pick<EnginePopulationCommandResult, "resolution" | "lostDeployments">): Promise<Final>;
}>;

/**
 * What is settled of a sending. `unsettled` says with `isKnown` whether the engine has it, and in `reached` what it did already where only
 * the Signals of its own step are still under way.
 */
export async function settledSending<Final>(
  { host, commandId, contentSha256, resultOf }: Settling<Final>,
): Promise<SendingAnswer<Final> | Readonly<{ kind: "unsettled"; isKnown: boolean; reached: Final | null }>> {
  const told = await observeEnginePopulationResult({ host, commandId, contentSha256 });
  switch (told.status) {
    case EnginePopulationResultStatus.Settled: return { kind: "answered", result: await resultOf(told.result) };
    case EnginePopulationResultStatus.Pending:
      return { kind: "unsettled", isKnown: true, reached: told.reached === undefined ? null : await resultOf({ resolution: told.reached }) };
    case EnginePopulationResultStatus.Unknown: return { kind: "unsettled", isKnown: false, reached: null };
    case EnginePopulationResultStatus.OtherContent: return { kind: "conflict" };
  }
}

/** Gives the engine one sending with `submit`. What it throws instead of an answer is given to `reportFailure`. */
export async function sendOnce<Final>(sending: Settling<Final> & Readonly<{
  submit(): Promise<EnginePopulationCommandAnswer>;
  /** The code by which an engine refuses that does not serve this kind, which only whoever runs it can change. */
  notServedCode: string | null;
  refused(refusal: EngineRefusal): Final;
  reportFailure(error: unknown): void;
}>): Promise<SendingAnswer<Final | OpenSendResult>> {
  try {
    const submitted = await sending.submit();
    if (submitted.status === EnginePopulationCommandStatus.Resolved) return { kind: "answered", result: await sending.resultOf(submitted.result) };
    const answer = unresolvedAnswer(submitted);
    if (answer.kind === "identityConflict") return { kind: "conflict" };
    if (answer.kind === "notTaken" || answer.code === sending.notServedCode || engineRefusalReason(answer.code) === null) return { kind: "answered", result: openResult(answer) };
    // A content that the engine never takes is refused for good, unless an earlier engine took it.
    const earlier = await settledSending(sending);
    if (earlier.kind !== "unsettled") return earlier;
    return { kind: "answered", result: earlier.isKnown ? { kind: "undecided" } : sending.refused(engineRefusal("rejected", answer.code)) };
  } catch (error: unknown) {
    sending.reportFailure(error);
    return { kind: "answered", result: openResult(thrownMessageAnswer(error)) };
  }
}

function openResult(answer: UnsettledMessage): OpenSendResult {
  switch (answer.kind) {
    case "notTaken": return { kind: "notTaken", code: publicCode(answer) };
    case "notAccepted":
    case "held": return { kind: "operatorNeeded", code: publicCode(answer) };
    case "unknown": return { kind: "undecided" };
  }
}
