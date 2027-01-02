import { isFinalSignalResult } from "@bpmn-lean/platform-contracts";
import type { ListedSignal } from "@bpmn-lean/platform-contracts";
import { useQueryClient } from "@tanstack/react-query";
import { useId, useRef } from "react";
import type { FormEvent } from "react";

import { OpenRequestNotice } from "./open-request-notice.tsx";
import { OpenRequestKind, noVersion } from "./open-requests.ts";
import type { OpenRequests } from "./open-requests.ts";
import { SendButtons, SendStatus } from "./send-controls.tsx";
import styles from "./sending.module.css";
import type { SentSignalsApi } from "./sent-signals-api.ts";
import { SentSignalsList, sentSignalsKey } from "./sent-signals-list.tsx";
import { SentValues } from "./sent-values.tsx";
import { SignalQuestion } from "./signal-question.tsx";
import type { SignalQuestionProps } from "./signal-question.tsx";
import { SignalResultNote } from "./signal-result.tsx";
import { notByName } from "./signal-sending.ts";
import type { OperatorRight } from "./signed-in-person.ts";
import { typedEntries } from "./typed-entries.ts";
import { useSignalForm } from "./use-signal-form.ts";

/** Sends a Signal by its name to everybody who waits for it, as a program does, and shows those that were sent last. For operators alone. */
export function SignalsPanel({ api, requests, operator, isActive, onOpenInstance }: Readonly<{
  api: SentSignalsApi;
  /** The Signals of this tab without an answer, which outlive a reload. */
  requests: OpenRequests;
  operator: OperatorRight;
  /** Whether the person is at this part, which stays mounted behind another one and so keeps what was entered. */
  isActive: boolean;
  onOpenInstance?: ((processInstanceId: string) => void) | undefined;
}>) {
  const queryClient = useQueryClient();
  const nameField = useRef<HTMLInputElement>(null);
  const form = useSignalForm({ api, requests, operator, onAnswer: () => { void queryClient.invalidateQueries({ queryKey: [sentSignalsKey] }); } });
  const { entries, change, told } = form;
  const help = useId();
  const isBusy = form.busy !== null;
  /** As the list shows it, this tab's own before any other: a name of more than 200 characters is shortened there and found by nobody. */
  const undecided = (): SignalQuestionProps["undecided"] => {
    const open = queryClient.getQueryData<Readonly<{ sent: readonly ListedSignal[] }>>([sentSignalsKey, null])?.sent.filter(({ name, result }) => name === entries.name && !isFinalSignalResult(result)) ?? [];
    const own = open.find(({ commandId }) => requests.open(OpenRequestKind.SentSignal, noVersion).some(({ id }) => id === commandId));
    const shown = own ?? open[0];
    return shown === undefined ? null : { sentBy: shown.sentBy, isFromHere: shown === own };
  };
  return (
    <div className={styles.panel} data-ui="signals">
      <section className={styles.form} aria-labelledby="signals-heading">
        <h2 id="signals-heading">Send a Signal</h2>
        <p>A Signal goes to everybody at once: to every instance that waits for its name, whoever started it, and to every process whose newest version begins with it. To reach one of them, send a Message, for which its model has to wait.</p>
        <p>{notByName}</p>
        <form onSubmit={(event: FormEvent<HTMLFormElement>) => {
          event.preventDefault();
          form.press();
        }}>
          <label>
            Name of the Signal
            <input ref={nameField} name="signalName" type="text" value={entries.name} disabled={isBusy} aria-describedby={`${help}name`} onChange={(event) => { change({ name: event.currentTarget.value }); }} />
          </label>
          <p id={`${help}name`}>The name as the process model has it, with capitals and spaces. Where the model computes the name, enter what it computes for the instances.</p>
          <SentValues title="Values to hand over" help="Optional. Everybody who receives the Signal gets them as its own, and a value of the same name is replaced."
            add="Add a value to hand over" entries={entries.variables} isDisabled={isBusy} onChange={(variables) => { change({ variables }); }} />
          <SendButtons sending={form} />
        </form>
        <SendStatus noun="Signal" sending={form} failure={told !== null && "failure" in told ? told.failure : null}
          note={told === null || !("sent" in told) ? null : <SignalResultNote signal={told.sent} onOpenInstance={onOpenInstance} />} />
        <OpenRequestNotice requests={requests} kind={OpenRequestKind.SentSignal} definition={noVersion} afterwards={nameField} onAsk={(id) => { void form.ask(id); }} />
      </section>
      {operator.isOperator === true ? <SentSignalsList api={api} isActive={isActive} operator={operator} onOpenInstance={onOpenInstance} /> : null}
      {form.isAsking ? <SignalQuestion name={entries.name} undecided={undecided()} onCancel={form.keep} onConfirm={() => { void form.confirm(typedEntries.sending(nameField.current)); }} /> : null}
    </div>
  );
}
