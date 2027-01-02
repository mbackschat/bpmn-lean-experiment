import { SingleChoice } from "@bpmn-lean/platform-ui-kit";
import { useState, useSyncExternalStore } from "react";

import { MessagesPanel } from "./messages-panel.tsx";
import type { MessagesPanelProps } from "./messages-panel.tsx";
import { OpenRequestKind, noVersion } from "./open-requests.ts";
import styles from "./sending.module.css";
import type { SentMessagesApi } from "./sent-messages-api.ts";
import type { SentSignalsApi } from "./sent-signals-api.ts";
import { signalKind } from "./signal-sending.ts";
import { SignalsPanel } from "./signals-panel.tsx";

export type SendingWorkspaceProps = Readonly<Omit<MessagesPanelProps, "api"> & {
  messagesApi: SentMessagesApi;
  signalsApi: SentSignalsApi;
}>;

const options = [
  { value: "message", label: "A Message, which one instance or process receives" },
  { value: "signal", label: "A Signal, which everybody receives who waits for it" },
] as const;
type Chosen = typeof options[number]["value"];

/** What a person can send into the platform by its name. Both parts stay mounted, so that neither loses what was entered in it. */
export function SendingWorkspace({ messagesApi, signalsApi, sendTo, onSendToTaken, isActive, ...both }: SendingWorkspaceProps) {
  const { operator: { isOperator }, requests, onOpenInstance, operator } = both;
  const [chosen, setChosen] = useState<Chosen>("message");
  // Whoever comes from an instance's page finds the Messages in the same drawing that hands the instance over, or the focus would go to a hidden field.
  const shown: Chosen = sendTo !== undefined || isOperator === false ? "message" : chosen;
  const openSignals = useSyncExternalStore(requests.watch, () => requests.open(OpenRequestKind.SentSignal, noVersion), () => requests.open(OpenRequestKind.SentSignal, noVersion));
  return (
    <>
      <div className={styles.choice}>
        {isOperator === true || shown === "signal" ? <SingleChoice label="What to send" name="sendingKind" options={options} value={shown} onChange={(value) => { setChosen(value as Chosen); }} /> : null}
        {isOperator === false ? <p>{openSignals.length > 0 ? signalKind.openWithoutRight : signalKind.onlyOperators}</p> : null}
        {isOperator === true && shown === "message" && openSignals.length > 0 ? <p role="status">A Signal that this page sent has no final answer yet. Choose “A Signal” above to ask what became of it.</p> : null}
      </div>
      <div hidden={shown !== "message"}>
        <MessagesPanel {...both} api={messagesApi} isActive={isActive && shown === "message"} sendTo={sendTo} onSendToTaken={() => {
          setChosen("message");
          onSendToTaken?.();
        }} />
      </div>
      {isOperator === false ? null : (
        <div hidden={shown !== "signal"}>
          <SignalsPanel api={signalsApi} requests={requests} operator={operator} isActive={isActive && shown === "signal"} onOpenInstance={onOpenInstance} />
        </div>
      )}
    </>
  );
}
