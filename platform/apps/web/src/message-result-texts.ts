import { CompletionRefusalReason } from "@bpmn-lean/platform-contracts";
import type { EngineRefusal, MessageInstance, MessageReceivers, MessageResult, SentMessage } from "@bpmn-lean/platform-contracts";

import { messageRefusalText } from "./correlated-message-refusal.ts";

/** How a result is shown: `open` is no failure, and asks for patience or for a person. */
export type MessageResultTone = "done" | "nothingChanged" | "open";

export type MessageResultText = Readonly<{ title: string; tone: MessageResultTone; text: string }>;

const instanceName = (instance: MessageInstance | null, otherwise: string): string => instance === null ? otherwise : `Process instance ${instance.processInstanceId}`;

const lookFirst = "Very rarely the instance has received the Message all the same, so look at it before you send the Message again.";

/** What became of a Message and what the person who reads it can do next. Each text stands below the form and in the list alike. */
export function messageResultText({ receivers, result }: Pick<SentMessage, "receivers" | "result">): MessageResultText {
  switch (result.kind) {
    case "delivered":
      return { title: "Delivered", tone: "done", text: `${instanceName(result.instance, "")} waited for the Message and has gone on with it.${signals(result)}` };
    case "started":
      return { title: "Process started", tone: "done", text: `${receivers === "waitingOrStart" ? "No instance waited for the Message, so it" : "The Message"} started ${instanceName(result.instance, "")}.${signals(result)}` };
    case "noReceiver":
      return { title: "Nobody received it", tone: "nothingChanged", text: `Nothing changed. ${nobody(receivers)} A model under the profile bpmn-2.0.2 takes no Message by its name: send it on the page of its version in Definitions, under Triggers.` };
    case "severalReceivers":
      return {
        title: "Several could receive it", tone: "nothingChanged",
        text: receivers === "start" ? "Nothing changed. More than one process begins with a Message of this name, and the platform chooses none of them. Tell whoever maintains the process models to give each Message a name of its own."
          : "Nothing changed. More than one instance or step waits for this Message, or more than one process begins with it, and the platform chooses none of them. Enter something that only one of them has, such as its business key, its instance ID or one of its values, and send the Message again.",
      };
    case "noLongerWaiting":
      return { title: "The instance went on before", tone: "nothingChanged", text: `The Message changed nothing. ${instanceName(result.instance, "")} went on or ended before it arrived. Look at the instance. If a step still needs the Message, send it again.` };
    case "instanceFull":
      return {
        title: "The instance took nothing then", tone: "nothingChanged",
        text: `The Message was not delivered. ${instanceName(result.instance, "")} still waited for it, but had done as much as the engine lets it do at one stretch. It takes more a moment later, or once a service that it also waits for has answered. ${lookFirst}`,
      };
    case "instanceSilent":
      return {
        title: "An instance does not answer", tone: "nothingChanged",
        text: `The Message was not delivered. ${instanceName(result.instance, "An instance")} may be waiting for it and did not answer, so nobody can tell who would receive it. The tab Incidents names the instances that do not answer and what helps. ${lookFirst}`,
      };
    case "engineUnable":
      return { title: "The engine could not deliver it", tone: "nothingChanged", text: `Nothing changed, and there is nothing wrong with the Message. ${unable(result.code)}` };
    case "refused":
      return { title: "Refused by the engine", tone: "nothingChanged", text: `Nothing changed${result.instance === null ? "" : `, and ${instanceName(result.instance, "")} still waits`}. ${refusal(result.refusal)} The same entries get the same answer.` };
    case "undecided":
      return {
        title: "Not decided yet", tone: "open",
        text: "This is no failure: nobody knows yet whether the Message was delivered. The platform asks the engine for the answer, but does not send the Message again by itself. So if this stays, whoever sent it has to send the same again: a person in the same tab of the browser, a program under the same identifier. Then it stays the same Message and is not delivered twice.",
      };
    case "notTaken":
      return { title: "Not taken yet", tone: "open", text: "This is no failure: the engine had no room for the Message at that moment, and nothing changed. Send the same again after a while. It stays the same Message and is not delivered twice." };
    case "operatorNeeded":
      return { title: "Waits for whoever runs the platform", tone: "open", text: `The engine cannot decide on the Message before somebody helps it. Tell whoever runs the platform the code ${result.code}. Once they say that it goes on, send the same again: it stays the same Message and is not delivered twice.` };
    case "mayHaveBeenDelivered":
      return {
        title: "Nobody knows whether it was delivered", tone: "open",
        text: `The platform can no longer find out what became of the Message, and does not send it again by itself. Look at ${result.instance === null ? "the instance that should have received it" : instanceName(result.instance, "")}. If it still waits, or if the process was not started, send the Message again. That is a new Message, which could do the same a second time.`,
      };
  }
}

function signals(result: Extract<MessageResult, { kind: "delivered" | "started" }>): string {
  return result.signalsUnderWay === true ? " Signals that this step sent are still on their way; the engine brings them to their end by itself." : "";
}

function nobody(receivers: MessageReceivers): string {
  const waits = "no instance waits for a Message with this name that agrees with everything entered";
  const begins = "no deployed process begins with a Message of this name";
  const later = "An instance may come to that step only later: send the Message again then.";
  switch (receivers) {
    case "waiting": return `At that moment ${waits}. Compare the name with the process model, and the key, the ID and the values with the instance. ${later}`;
    case "start": return `At that moment ${begins}. Compare the name with the process model, and look in Definitions whether the process is deployed.`;
    case "waitingOrStart": return `At that moment ${waits}, and ${begins}. Compare the name with the process model, and the key and the values with the instance. ${later}`;
  }
}

/** The engine's refusal of a Message without content at an Event that stores it. */
const contentRequiredCode = "message-payload-required";

/** Why the engine itself could not deliver a Message, each with its own help (`engineOwnStateCodes` of the engine). */
function unable(code: string): string {
  switch (code) {
    case "host.population.historyBudget":
      return "The search for its receiver was more than the engine can hold at once. Send it again and narrow the search: choose either the instances that wait or the processes that begin, not both, and enter the instance ID if you know it.";
    case "host.population.deploymentLost":
      return "The engine has lost the deployed version of a process that this Message may begin. Tell whoever runs the platform the code host.population.deploymentLost. Once they have deployed that process again, send the Message again.";
    default:
      return `Tell whoever runs the platform the code ${code}, and send the Message again once they say that the cause is gone.`;
  }
}

function refusal(refused: EngineRefusal): string {
  const code = refused.code === null ? "" : ` The engine's code is ${refused.code}.`;
  if (refused.code === contentRequiredCode) {
    return `The step stores the Message as a whole, and the platform can only hand over values by their names. Tell whoever maintains the process model to remove the data output of that step.${code}`;
  }
  switch (refused.reason) {
    case CompletionRefusalReason.ValueTooLarge: return `One of the values to hand over is longer than the engine stores. Enter a shorter one.${code}`;
    case CompletionRefusalReason.TooMuchData: return `With the values to hand over the instance would hold or pass on more data at once than the engine can take. Hand over less, and if that does not help, tell whoever maintains the process model.${code}`;
    default: return `${messageRefusalText(refused)}${code}`;
  }
}
