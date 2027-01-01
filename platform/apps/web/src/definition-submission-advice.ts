import { DefinitionApiError } from "./definitions-api.ts";
import { NotAdmittedError } from "./page-person.ts";
import { refusesSubmission } from "./submission-refusal.ts";

export const lookBeforeDeployingAgain =
  "The version may be stored all the same: look for it under Definitions before you deploy it again, which stores another version.";

/** Beside a refusal of a repeat, which says nothing of the sending before it. */
export const lookForEarlierDeployment = "An earlier try that got no answer may have stored the version all the same: look for it under Definitions.";

/**
 * What `sent` answers. A failure that does not prove that nothing was done also says `advice`: what to do before sending it
 * again, which may depend on the failure. `submittedBefore` is that of `refusesSubmission`.
 */
export async function adviseUnlessRefused<Answer>(
  advice: string | ((cause: unknown) => string),
  submittedBefore: boolean,
  sent: Promise<Answer>,
): Promise<Answer> {
  try {
    return await sent;
  } catch (cause: unknown) {
    if (cause instanceof NotAdmittedError ? !submittedBefore : cause instanceof DefinitionApiError && refusesSubmission(cause, submittedBefore)) throw cause;
    const message = cause instanceof Error ? cause.message : "Unknown platform failure";
    throw new Error(`${/[.!?]$/u.test(message) ? message : `${message}.`} ${typeof advice === "string" ? advice : advice(cause)}`, { cause });
  }
}
