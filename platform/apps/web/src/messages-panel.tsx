import { Button, ButtonVariant, SingleChoice } from "@bpmn-lean/platform-ui-kit";
import type { MessageReceivers } from "@bpmn-lean/platform-contracts";
import { useQueryClient } from "@tanstack/react-query";
import { useId, useRef } from "react";
import type { FormEvent } from "react";

import { MessageResultNote } from "./message-result.tsx";
import { MessageValues } from "./message-values.tsx";
import styles from "./messages-panel.module.css";
import { OpenRequestNotice } from "./open-request-notice.tsx";
import { OpenRequestKind, noVersion } from "./open-requests.ts";
import type { OpenRequests } from "./open-requests.ts";
import type { SentMessagesApi } from "./sent-messages-api.ts";
import { SentMessagesList, sentMessagesKey } from "./sent-messages-list.tsx";
import type { OperatorRight } from "./signed-in-person.ts";
import { typedEntries } from "./typed-entries.ts";
import { useMessageForm } from "./use-message-form.ts";

export type MessagesPanelProps = Readonly<{
  api: SentMessagesApi;
  /** The Messages of this tab without an answer, which outlive a reload. */
  requests: OpenRequests;
  operator: OperatorRight;
  /** Whether the person is at this tab, which stays mounted behind another one and so keeps what was entered. */
  isActive: boolean;
  /** The instance whose page led here. */
  sendTo?: string | undefined;
  onSendToTaken?: () => void;
  onOpenInstance?: ((processInstanceId: string) => void) | undefined;
}>;

const receiverOptions = [
  { value: "waitingOrStart", label: "An instance that waits for it, or a new one if none waits" },
  { value: "waiting", label: "Only an instance that waits for it" },
  { value: "start", label: "Only a process that begins with it" },
] as const satisfies readonly Readonly<{ value: MessageReceivers; label: string }>[];

const keyHelp: Readonly<Record<MessageReceivers | "open", string>> = {
  open: "An order number or another reference of the instance.",
  waiting: "Only an instance with this business key receives the Message. Spaces before and after the key are left out.",
  start: "The new instance gets it as its own. Everybody who sees a task of the instance sees the key, so enter nothing confidential. Spaces before and after it are left out.",
  waitingOrStart: "Only an instance with this business key receives the Message, and a new one gets it as its own. Everybody who sees a task of the instance sees the key, so enter nothing confidential. Spaces before and after it are left out.",
};

/** Sends a Message by its name, as a program does, and shows the operators those that were sent last. */
export function MessagesPanel({ api, requests, operator, isActive, sendTo, onSendToTaken = () => undefined, onOpenInstance }: MessagesPanelProps) {
  const queryClient = useQueryClient();
  const sendButton = useRef<HTMLButtonElement>(null);
  const nameField = useRef<HTMLInputElement>(null);
  const form = useMessageForm({
    api, requests, operator, sendTo,
    onSendToTaken: () => {
      // The button that led here is gone from view, so the focus goes to what the person enters first.
      nameField.current?.focus();
      onSendToTaken();
    },
    onAnswer: () => { void queryClient.invalidateQueries({ queryKey: [sentMessagesKey] }); },
  });
  const { entries, change, busy, told } = form;
  const help = useId();
  const isBusy = busy !== null;
  const submit = (event: FormEvent<HTMLFormElement>): void => {
    event.preventDefault();
    void form.send(typedEntries.sending(event.currentTarget));
  };
  return (
    <div className={styles.panel} data-ui="messages">
      <section className={styles.form} aria-labelledby="messages-heading">
        <h2 id="messages-heading">Send a Message</h2>
        <p>The Message goes to the instance or the process that the model makes wait for its name, as if a program had sent it.</p>
        <form onSubmit={submit}>
          <label>
            Name of the Message
            <input ref={nameField} name="messageName" type="text" value={entries.name} disabled={isBusy} aria-describedby={`${help}name`} onChange={(event) => { change({ name: event.currentTarget.value }); }} />
          </label>
          <p id={`${help}name`}>The name as the process model has it, with capitals and spaces. Where the model computes the name, enter what it computes for the instance.</p>
          <Receivers operator={operator} isForOperators={form.isForOperators} receivers={entries.receivers} isDisabled={isBusy} onBeginInstead={() => {
            form.beginInstead();
            // This button goes, and the focus is not to go with it.
            nameField.current?.focus();
          }} onChange={(receivers) => { change({ receivers }); }} />
          {entries.receivers !== "waiting" ? entries.processInstanceId === "" || entries.receivers === null || operator.isOperator !== true ? null
            : <p className={styles.unused} role="status">The instance ID {entries.processInstanceId} is not used with this choice. To reach only that instance, choose “Only an instance that waits for it”.</p> : (
            <>
              <label>
                Process instance ID (optional)
                <input name="messageInstance" type="text" value={entries.processInstanceId} disabled={isBusy} aria-describedby={`${help}instance`} onChange={(event) => { change({ processInstanceId: event.currentTarget.value }); }} />
              </label>
              <p id={`${help}instance`}>Only this instance receives the Message. An instance that it calls has an ID of its own: for that one enter its ID, or leave the field empty and enter the business key.</p>
            </>
          )}
          <label>
            Business key (optional)
            <input name="messageKey" type="text" value={entries.businessKey} disabled={isBusy} aria-describedby={`${help}key`} onChange={(event) => { change({ businessKey: event.currentTarget.value }); }} />
          </label>
          <p id={`${help}key`}>{keyHelp[entries.receivers ?? "open"]}</p>
          {entries.receivers === "start" ? entries.match.length === 0 || operator.isOperator !== true ? null
            : <p className={styles.unused} role="status">The values that the instance must have are not used with this choice, since a process that begins has none yet.</p> : (
            <MessageValues title="Values the instance must have" help="Optional. Only an instance that has all of them receives the Message, so that it does not reach another one. A whole number and a text with the same digits are not the same."
              add="Add a value to compare" entries={entries.match} isDisabled={isBusy} onChange={(match) => { change({ match }); }} />
          )}
          <MessageValues title="Values to hand over" help="Optional. Whoever receives the Message gets them as its own, and a value of the same name is replaced."
            add="Add a value to hand over" entries={entries.variables} isDisabled={isBusy} onChange={(variables) => { change({ variables }); }} />
          <div className={styles.actions}>
            <Button ref={sendButton} type="submit" isPending={busy === "send"} isDisabled={busy === "ask" || form.isWaitingForRight} {...(form.isSent ? { "aria-disabled": true } : {})}>{busy === "send" ? "Sending…" : "Send"}</Button>
            {form.isSent ? <Button variant={ButtonVariant.Secondary} onPress={() => {
              form.allowAgain();
              // This button goes, and the focus is not to go with it.
              sendButton.current?.focus();
            }}>Send the same once more…</Button> : null}
          </div>
        </form>
        <div role="status" className={styles.told}>
          {form.isStillAsking ? <p className={styles.open}>It is not known yet what became of the Message, which is no failure. The page is asking again.</p> : null}
          {busy === "ask" ? <p>Asking what became of the Message…</p> : null}
          {told === null || !("message" in told) ? null : <MessageResultNote message={told.message} onOpenInstance={onOpenInstance} />}
          {form.isSent ? <p>These entries were sent, so “Send” takes them no second time. Change something for another Message, or choose “Send the same once more…” and then “Send” if it is meant to arrive twice.</p> : null}
        </div>
        {told === null || !("failure" in told) ? null : <p className={styles.failure} role="alert">{told.failure}</p>}
        <OpenRequestNotice requests={requests} kind={OpenRequestKind.SentMessage} definition={noVersion} afterwards={nameField} onAsk={(id) => { void form.ask(id); }} />
      </section>
      {operator.isOperator === true ? <SentMessagesList api={api} isActive={isActive} operator={operator} onOpenInstance={onOpenInstance} />
        : operator.isOperator === false ? <p>Only members of the operations group see which Messages were sent.</p> : null}
    </div>
  );
}

/** Everybody signed in may begin a process, and only an operator may reach an instance that waits, which can belong to anybody. */
function Receivers({ operator: { isOperator }, isForOperators, receivers, isDisabled, onBeginInstead, onChange }: Readonly<{
  operator: OperatorRight; isForOperators: boolean; receivers: MessageReceivers | null; isDisabled: boolean; onBeginInstead: () => void; onChange: (receivers: MessageReceivers) => void;
}>) {
  switch (isOperator) {
    case null: return <p>Checking to whom you can send a Message…</p>;
    case false: return isForOperators ? (
      <>
        <p>This Message is meant for an instance that waits for it. Only members of the operations group can send one there. Ask one of them, or ask whoever runs the platform to add you to the group.</p>
        <p>You can only let it begin a process, without the instance ID and the values that the instance must have.</p>
        <Button variant={ButtonVariant.Secondary} isDisabled={isDisabled} onPress={onBeginInstead}>Let it begin a process instead</Button>
      </>
    ) : <p>The Message begins a process. Only members of the operations group can send one to an instance that waits. Ask one of them, or ask whoever runs the platform to add you to the group.</p>;
    case true: return <SingleChoice label="Who may receive it" name="messageReceivers" options={receiverOptions} value={receivers} isDisabled={isDisabled} onChange={(value) => { onChange(value as MessageReceivers); }} />;
  }
}
