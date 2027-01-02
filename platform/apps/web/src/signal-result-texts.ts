import type { EngineRefusal, SignalResult } from "@bpmn-lean/platform-contracts";

import { openResultText, refusalText } from "./send-result-texts.ts";
import type { SendResultText } from "./send-result-texts.ts";
import { notByName } from "./signal-sending.ts";

type Broadcast = Extract<SignalResult, { kind: "broadcast" }>;

const number = (count: number): string => count.toLocaleString("en");
const counted = (count: number, one: string, several: string): string => `${number(count)} ${count === 1 ? one : several}`;

const sentences = (texts: readonly string[]): string => texts.reduce((all, each) => `${all} ${each}`);

const reachesAgain = "Before you send the Signal again, look who still needs it: it then reaches everybody who waits by then, and every process that begins with it begins once more.";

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
  const { delivered, started, noLongerWaiting, startsNotAsked, cutShort } = result;
  const wentOn = counted(delivered, "waiting step went on with it", "waiting steps went on with it");
  const began = counted(started, "process began", "processes began");
  const isReached = delivered + started > 0;
  const reached = started === 0 ? wentOn : delivered === 0 ? began : `${wentOn}, and ${began}`;
  const facts = [
    ...isReached ? [`${reached}. Counted with them are those whom they reached with Signals of their own.`] : [],
    ...started > 0 ? ["The lists show what began about half a minute later."] : [],
    ...noLongerWaiting > 0 ? [`${number(noLongerWaiting)}${isReached ? " more" : ""} went on or ended before it came there.`] : [],
  ];
  const left = leftOut(result);
  if (left.length > 0) return { title: "Sent, but not everybody took it", tone: "open", text: sentences([...facts, ...left, reachesAgain]) };
  if (isReached) return { title: "Sent to all who waited", tone: "done", text: sentences(facts) };
  return {
    title: "Nobody received it", tone: "nothingChanged",
    text: sentences([
      "The Signal is sent and nothing changed: the engine found no instance that waits for it, and no process that begins with it.", ...facts,
      "That is no proof that nobody waited, since an instance that came to the step at that very moment can be missed.",
      `The Signal is not kept for whoever comes to wait later. ${notByName} Compare the name with the process model. If somebody should have received it, send it again.`,
    ]),
  };

  /** Those whom it did not reach although they were there. Where it was cut short, its one failure stands for all that were left out. */
  function leftOut({ failed, firstFailed }: Broadcast): readonly string[] {
    return [
      ...cutShort ? ["One Signal reaches 1,000 at most, with those whom its receivers reach by Signals of their own, and there were more: others were left out, who wait on or did not begin. How many is not known.",
        ...failed > 1 ? ["Some did not take it for a reason of their own, which stands below."] : []]
        : failed === 0 ? []
        : [failed === 1 ? "1 did not take it and stays as it was. It stands below." : `${number(failed)} did not take it and stay as they were. ${failed === firstFailed.length ? "They" : `The first ${String(firstFailed.length)}`} stand below.`],
      ...startsNotAsked === 0 ? [] : [`The engine has lost the deployed version of ${counted(startsNotAsked, "process", "processes")}, so nobody knows whether the Signal should have begun it. Tell whoever runs the platform to deploy what is lost again.`],
    ];
  }
}

/** Where the engine ended a Signal because of its many receivers, whichever of its limits it met first. */
const pastTheLimit: readonly string[] = ["population-cascade-bound", "host.population.fanOutCapacity", "host.population.historyBudget"];

function unable(code: string): string {
  return pastTheLimit.includes(code)
    ? `There are so many who wait for it that the engine cannot hold them at once. Tell whoever runs the platform the code ${code}.`
    : `Tell whoever runs the platform the code ${code}, and send the Signal again once they say that the cause is gone.`;
}

/** Why one receiver did not take the Signal. */
export function failedReceiverText(refusal: EngineRefusal): string {
  if (refusal.code !== null && pastTheLimit.includes(refusal.code)) return "From here on there were more than one Signal reaches.";
  if (refusal.code === "host.population.receiverUnanswered") return "It did not answer the engine, so nobody knows whether it waited for the Signal. Open it to see whether it goes on.";
  return refusalText("Signal", refusal);
}
