import { noRecoveryCandidates } from "@bpmn-lean/platform-recovery-runtime";
import type { RecoveryCandidatePage, RecoveryShares } from "@bpmn-lean/platform-recovery-runtime";

import type { RecoveryWorkerConfig } from "./config.js";

/** What a family that sends people's work to the engine lists: the actions of operators or the completions of tasks. */
export type SendingLists = Readonly<{
  /** What was not sent yet by this family, `candidateLimit` at most. */
  listUntried: () => Promise<RecoveryCandidatePage>;
  /** What had no answer, once its pause is over. */
  listUnanswered: () => Promise<RecoveryCandidatePage>;
}>;

/** How such a family shares its places (`RecoveryShares`), so that an instance that does not answer holds up the work for no other one. */
export function sendingShares(
  { listUntried, listUnanswered }: SendingLists,
  { candidateLimit, sendingQuestionsAtMost }: Pick<RecoveryWorkerConfig, "candidateLimit" | "sendingQuestionsAtMost">,
): RecoveryShares {
  const nothing = async () => await Promise.resolve(noRecoveryCandidates);
  return {
    listNews: listUntried,
    listUnsettled: listUnanswered,
    listOthers: [],
    listWished: nothing,
    listAtRest: nothing,
    pageSize: candidateLimit,
    attemptsAtMost: sendingQuestionsAtMost,
  };
}
