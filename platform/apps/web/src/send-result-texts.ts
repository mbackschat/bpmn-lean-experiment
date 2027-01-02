import type { OpenSendResult } from "@bpmn-lean/platform-contracts";

/** How a result is shown: `open` is no failure, and asks for patience or for a person. */
export type SendResultTone = "done" | "nothingChanged" | "open";

export type SendResultText = Readonly<{ title: string; tone: SendResultTone; text: string }>;

/** What is said of a result after which the same is sent again, whatever `noun` was sent. */
export function openResultText(noun: string, result: OpenSendResult): SendResultText {
  switch (result.kind) {
    case "undecided":
      return {
        title: "Not decided yet", tone: "open",
        text: `This is no failure: nobody knows yet whether the ${noun} was delivered. The platform asks the engine for the answer, but does not send the ${noun} again by itself. So if this stays, whoever sent it has to send the same again: a person in the same tab of the browser, a program under the same identifier. Then it stays the same ${noun} and is not delivered twice.`,
      };
    case "notTaken":
      return { title: "Not taken yet", tone: "open", text: `This is no failure: the engine had no room for the ${noun} at that moment, and nothing changed. Send the same again after a while. It stays the same ${noun} and is not delivered twice.` };
    case "operatorNeeded":
      return { title: "Waits for whoever runs the platform", tone: "open", text: `The engine cannot decide on the ${noun} before somebody helps it. Tell whoever runs the platform the code ${result.code}. Once they say that it goes on, send the same again: it stays the same ${noun} and is not delivered twice.` };
  }
}
