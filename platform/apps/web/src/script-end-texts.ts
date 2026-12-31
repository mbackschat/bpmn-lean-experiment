import { HeldStepReason } from "@bpmn-lean/platform-contracts";
import type { ScriptFailure } from "@bpmn-lean/platform-contracts";

type ScriptHoldReason = Extract<HeldStepReason, `script${string}`>;

/** Of each way a Script ends without a result: what happened, and what can be changed about it. */
export const scriptEndText: Readonly<Record<ScriptHoldReason | ScriptFailure, string>> = {
  [HeldStepReason.ScriptEnded]: "The process that ran the script broke down under it. Change the script, and tell whoever runs the engine if that does not help.",
  [HeldStepReason.ScriptHostObject]: "The script uses execution or Java, which the engine does not offer to scripts. Write it without them: a script reads a variable by its name, and its last value is its result.",
  [HeldStepReason.ScriptLanguage]: "The engine does not run the language of the script, so another attempt ends the same way. Write the script in JavaScript.",
  [HeldStepReason.ScriptLost]: "The process that ran the script was ended from outside three times, usually because the computer was short of memory. Another attempt can end differently only if the computer has more free memory by then. Otherwise change the script so that it needs less.",
  [HeldStepReason.ScriptMemory]: "The script needed more memory than a script may use. Change it so that it builds less at once.",
  [HeldStepReason.ScriptName]: "The instance has a variable named undefined, NaN or Infinity, which JavaScript does not allow, so no script of the instance can run. Rename the variable wherever it is set: in the model, or in the program that starts the instance.",
  [HeldStepReason.ScriptResult]: "The result of the script is nothing the engine can store. Let the script end with true, false, a number other than NaN and Infinity, or a text that is not too long.",
  [HeldStepReason.ScriptThrew]: "The script threw an error. The text of the error is not shown, because it can hold values of the instance. Often a variable does not exist, or the script uses a JavaScript function newer than 2021. Run the script outside the engine with such values to find the mistake.",
  [HeldStepReason.ScriptTime]: "The script did not end within its time limit. Another attempt can end differently only if the computer was overloaded. Otherwise change the script so that it has less to do.",
  [HeldStepReason.ScriptValue]: "The script read a variable whose value no script can be given, such as a Decimal or a date. Change the model so that the script does not read it, or that the value is stored as a text or a number.",
  [HeldStepReason.ScriptVarUnnamed]: "The script read a variable by a name that it puts together or finds only while it runs. The values of the instance are too long together to give a script all of them, so it got only those of the variables whose names are written out in it. Write out the name of every variable that the script reads.",
};

/** What the step, the task or the Event before a Script leads to when the engine refuses to go there. The Script can stand in a called Process or behind an Event of the instance, so it need not be the next one drawn. */
export const tooMuchForScript = "leads to a Script that names more text than the engine hands to a script (64 KiB)";
export const anyVariableNamed = "Each of the words this, globalThis, eval, Function, constructor or \\u counts as naming every variable, also in a comment.";
export const tooMuchForScriptText = `${tooMuchForScript}. Shorten the texts, or let the script name fewer variables. ${anyVariableNamed}`;

/** Of an incident that says that its step is a Script. An engine before the reasons kept none, and a Script that fails again gets one. */
export function scriptFailureText(failure: ScriptFailure | undefined): string {
  return failure === undefined
    ? "The script failed, and the reason is not known, because the engine did not keep it at that time. If the script fails again after a Retry, the reason stands here."
    : scriptEndText[failure];
}

const values = "The script is given the values that its step began with, so changing a variable now does not help.";
const newStart = "cancel the Process instance under Operations, Process instances, correct the model and deploy it, then every process of another file that calls it, and start again.";

/** What `attempt`, the one operation there is, does to a Script's step, and what is left when it does not help. */
export function scriptAttemptText(attempt: "Retry" | "One more attempt"): string {
  return `${attempt} runs the same script again. ${values} If it ends the same way, ${newStart}`;
}

/** What is left where there is no operation. */
export const scriptWithoutAttemptText = `${values} To go on, ${newStart}`;
