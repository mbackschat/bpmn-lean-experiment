import { CompletionRefusalReason, fanOutCutCodes, listedFailedReceivers } from "@bpmn-lean/platform-contracts";
import type { EngineRefusal, SignalResult } from "@bpmn-lean/platform-contracts";

import { codeText, openResultText, refusalText } from "./send-result-texts.ts";
import type { SendResultText } from "./send-result-texts.ts";
import { notByName } from "./signal-sending.ts";

type Broadcast = Extract<SignalResult, { kind: "broadcast" }>;

const number = (count: number): string => count.toLocaleString("en");
const counted = (count: number, one: string, several: string): string => `${number(count)} ${count === 1 ? one : several}`;

const sentences = (texts: readonly string[]): string => texts.reduce((all, each) => `${all} ${each}`);

const reachesAll = "reaches everybody who waits by then, and every process that begins with it begins once more.";
const reachesAgain = `Before you send the Signal again, look who still needs it: it then ${reachesAll}`;
/** Those who failed wait on, and the engine goes to the receivers in the same order each time. */
const endsAgain = `A new Signal comes to those who failed before it comes to the others, and where they are many it can end at the same place. So first correct or end the instances below, then send it again. It ${reachesAll}`;
const whereToLook = "among the running instances of the process, where they still wait at the same step. A process that did not begin has no instance.";

/** What became of a Signal and what the person who reads it can do next. Each text stands below the form and in the list alike. */
export function signalResultText(result: SignalResult): SendResultText {
  switch (result.kind) {
    case "broadcast":
      return broadcastText(result);
    case "tooManyReceivers":
      return {
        title: "Too many for one Signal", tone: "nothingChanged",
        text: "Nobody received it and nothing changed. More than 1,000 waiting steps and processes would have, which is the most that one Signal reaches; where the instances have long IDs it is fewer. It stays so until fewer wait for it. Tell whoever maintains the process models: instances that wait for Signals with names of their own can be reached one group after another.",
      };
    case "instanceSilent":
      return {
        title: "An instance does not answer", tone: "nothingChanged",
        text: "Nobody received it and nothing changed. An instance that may be waiting for the Signal did not answer, and the engine sends a Signal only once it knows all who wait. The tab Incidents names the instances that do not answer and what helps. Send the Signal again after that.",
      };
    case "engineUnable":
      return { title: "The engine could not send it", tone: "nothingChanged", text: `Nobody received it and nothing changed, and there is nothing wrong with the Signal. ${unable(result.code)}` };
    case "refused":
      return { title: "Refused by the engine", tone: "nothingChanged", text: `Nobody received it and nothing changed. ${refusalText("Signal", result.refusal)} The same entries get the same answer.` };
    case "undecided":
    case "notTaken":
    case "operatorNeeded":
      return openResultText("Signal", result);
    case "mayHaveBeenDelivered":
      return {
        title: "Nobody knows whether it was delivered", tone: "open",
        text: "The platform can no longer find out what became of the Signal, and does not send it again by itself. Look at the instances that should have received it, and at the processes that should have begun. If you send it again, that is a new Signal: it reaches everybody who waits by then, and every process that begins with it begins once more.",
      };
  }
}

function broadcastText(result: Broadcast): SendResultText {
  const { delivered, started, noLongerWaiting, startsNotAsked, failed, cutShort } = result;
  // Where it was cut short, one failure stands for all that were left out.
  const failedOnes = cutShort ? failed - 1 : failed;
  const wentOn = counted(delivered, "waiting step went on with it", "waiting steps went on with it");
  const began = counted(started, "process began", "processes began");
  const isReached = delivered + started > 0;
  const reached = started === 0 ? wentOn : delivered === 0 ? began : `${wentOn}, and ${began}`;
  const facts = [
    ...isReached ? [`${reached}. Counted with them are those whom they reached with Signals of their own.`] : [],
    ...started > 0 ? ["The lists show what began about half a minute later."] : [],
    ...noLongerWaiting > 0 ? [`${number(noLongerWaiting)}${isReached ? " more" : ""} went on or ended before it came there.`] : [],
  ];
  const left = leftOut();
  if (left.length > 0) return { title: "Sent, but not everybody took it", tone: "open", text: sentences([...facts, ...left, cutShort && failedOnes > 0 ? endsAgain : reachesAgain]) };
  if (isReached) return { title: "Sent to all who waited", tone: "done", text: sentences(facts) };
  return {
    title: "Nobody received it", tone: "nothingChanged",
    text: sentences([
      "The Signal is sent and nothing changed: the engine found no instance that waits for it, and no process that begins with it.", ...facts,
      "That is no proof that nobody waited, since an instance that came to the step at that very moment can be missed.",
      `The Signal is not kept for whoever comes to wait later. ${notByName} Compare the name with the process model. If somebody should have received it, send it again.`,
    ]),
  };

  /** Those whom it did not reach although they were there. */
  function leftOut(): readonly string[] {
    const why = cutShort ? ` for a reason of ${failedOnes === 1 ? "its" : "their"} own` : failed === 1 ? " and stays as it was" : " and stay as they were";
    const where = failedOnes === 1 ? "It stands below" : `They stand below${failed > listedFailedReceivers ? `, at first ${String(listedFailedReceivers)} of them` : ""}`;
    return [
      ...cutShort ? ["One Signal reaches at most 1,000 receivers, and fewer where the IDs are long or many do not take it. Those whom its receivers reach by Signals of their own count with them. This one came to its end before all: others were left out, who wait on or did not begin. How many is not known.", `Look for those left out ${whereToLook}`] : [],
      ...failedOnes === 0 ? [] : [`${number(failedOnes)} did not take it${why}. ${where}.`],
      ...startsNotAsked === 0 ? [] : [`The engine has lost the deployed version of ${counted(startsNotAsked, "process", "processes")}, so nobody knows whether a Signal that a receiver sent should have begun ${startsNotAsked === 1 ? "it" : "them"}. Tell whoever runs the platform to deploy what is lost again.`],
    ];
  }
}

function unable(code: string): string {
  return fanOutCutCodes.includes(code)
    ? `There are so many who wait for it that the engine cannot hold them at once. Tell whoever runs the platform the code ${code}.`
    : `Tell whoever runs the platform the code ${code}, and send the Signal again once they say that the cause is gone.`;
}

/** Those who did not take the Signal and whom the answer does not name. */
export function unnamedFailedText(count: number): string {
  return `The platform has no names for ${number(count)} more. Look for them ${whereToLook}`;
}

/** Why one receiver did not take the Signal. Of the one at which it ended the engine does not say whether it was tried. None of it advises to send the Signal again, which helps a whole refused one and here would reach all the others once more. */
export function failedReceiverText(refusal: EngineRefusal): string {
  if (refusal.code !== null && fanOutCutCodes.includes(refusal.code)) return "The Signal came to its end at this one.";
  const alone = (why: string): string => `${why} Nothing moves only this one on: a new Signal reaches everybody who waits by then. Tell whoever maintains the process model.${codeText(refusal)}`;
  switch (refusal.reason) {
    case CompletionRefusalReason.ValueTooLarge: return alone("One of the values that came with the Signal is longer than the engine stores.");
    case CompletionRefusalReason.TooMuchData: return alone("With the values of the Signal it would hold or pass on more data at once than the engine can take.");
    case CompletionRefusalReason.TooManyTimers: return alone("After this Signal it would wait for more Timers at once than the engine can keep.");
    default: return refusalText("Signal", refusal);
  }
}
