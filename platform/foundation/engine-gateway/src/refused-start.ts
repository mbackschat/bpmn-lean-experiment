/** Why the engine refused a start that it took. */
import { engineStartVerdict, EngineStartDescriptionStatus, type EngineHost, type EngineStartVerdict } from "@bpmn-lean/engine-api";
import type { EngineRefusal } from "@bpmn-lean/platform-contracts";

import { engineRefusal } from "./refusal-reason.js";

/** Beside the answer or the description of a refused start; `null` where the engine does not tell why, and absent for every other start. */
export type RefusedStart = Readonly<{ refusal?: EngineRefusal | null }>;

const refusalOf = (verdict: EngineStartVerdict | null): EngineRefusal | null => verdict === null ? null : engineRefusal(verdict.outcome, verdict.code);

export const refusedStart = ({ verdict }: Readonly<{ verdict?: EngineStartVerdict | null }>): RefusedStart =>
  verdict === undefined ? {} : { refusal: refusalOf(verdict) };

/** The refusal that the description `status` of the start under `workflowId` stands for. */
export async function describedRefusal(host: EngineHost, status: EngineStartDescriptionStatus, workflowId: string): Promise<RefusedStart> {
  return status === EngineStartDescriptionStatus.NotCommitted ? { refusal: refusalOf(await engineStartVerdict(host, workflowId)) } : {};
}
