import { useEffect, useRef, useState } from "react";
import type { FormEvent, ReactNode } from "react";

import {
  DefinitionCorrelatedMessageResolutionKind,
  DefinitionCorrelatedMessageSemanticOutcomeKind,
  isSameCorrelatedMessageAddress,
  messageCatchKey,
  PublicApiErrorCode,
} from "@bpmn-lean/platform-contracts";
import type {
  DefinitionCorrelatedMessageCapabilities,
  DefinitionCorrelatedMessagePublication,
  DeployedDefinitionVersion,
  PublicCorrelatedMessageCapability,
  PublicMessageCatch,
  PublicProcessInstanceIdentity,
} from "@bpmn-lean/platform-contracts";
import { Button, ButtonVariant } from "@bpmn-lean/platform-ui-kit";

import { CorrelatedMessageUnavailableError, requireSendable } from "./correlated-message-api.ts";
import type { CorrelatedMessageApi } from "./correlated-message-api.ts";
import styles from "./correlated-message-panel.module.css";
import { messageRefusalText } from "./correlated-message-refusal.ts";
import { DefinitionApiError } from "./definitions-api.ts";
import { OpenRequestNotice } from "./open-request-notice.tsx";
import { isTaken, nothingDone, OpenRequestKind } from "./open-requests.ts";
import type { OpenRequests, Sending } from "./open-requests.ts";
import { OperatorOnly } from "./operator-only.tsx";
import type { OperatorRight } from "./signed-in-person.ts";
import { typedEntries } from "./typed-entries.ts";

const CorrelatedMessageFailureKind = {
  Unavailable: "unavailable",
  Error: "error",
} as const;

type CorrelatedMessageFailure = Readonly<{
  kind: typeof CorrelatedMessageFailureKind[keyof typeof CorrelatedMessageFailureKind];
  message: string;
}>;

export type CorrelatedMessagePanelProps = Readonly<{
  api: CorrelatedMessageApi;
  definition: DeployedDefinitionVersion;
  /** The page's requests without an outcome, which outlive this panel. */
  requests: OpenRequests;
  operator: OperatorRight;
  onOpenInstance?: OpenInstance;
}>;

type OpenInstance = (instance: PublicProcessInstanceIdentity, found: boolean) => void;

/** Definition trigger for target-free Message correlation and exact retry identity. */
export function CorrelatedMessagePanel({
  api,
  definition,
  requests,
  operator,
  onOpenInstance,
}: CorrelatedMessagePanelProps) {
  const [capabilities, setCapabilities] =
    useState<DefinitionCorrelatedMessageCapabilities | null>(null);
  const [selectedIndex, setSelectedIndex] = useState(0);
  const [commandId, setCommandId] = useState<string>(
    () => globalThis.crypto.randomUUID(),
  );
  /** Whether the person wrote the command ID or asked for a new one since the last sending, so that it goes as it stands. */
  const [isIdChosen, setIdChosen] = useState(false);
  const commandIdField = useRef<HTMLInputElement>(null);
  const [messageValue, setMessageValue] = useState("");
  const [publication, setPublication] =
    useState<DefinitionCorrelatedMessagePublication | null>(null);
  const [busy, setBusy] = useState<"load" | "publish" | null>("load");
  const [failure, setFailure] = useState<CorrelatedMessageFailure | null>(null);

  useEffect(() => {
    let current = true;
    setCapabilities(null);
    setSelectedIndex(0);
    setPublication(null);
    setFailure(null);
    setBusy("load");
    void api.getCapabilities(definition).then((result) => {
      if (!current) return;
      setCapabilities(result);
    }).catch((cause: unknown) => {
      if (current) setFailure(failureOf(cause));
    }).finally(() => {
      if (current) setBusy(null);
    });
    return () => {
      current = false;
    };
  }, [api, definition]);

  const selected = capabilities?.messages[selectedIndex];
  /** This mounting of the panel, which stays the same while the panel is only hidden. */
  const [panel] = useState(() => ({}));
  useEffect(() => { requests.show(OpenRequestKind.CorrelatedMessage, panel); }, [requests, panel]);

  async function publish(event: FormEvent<HTMLFormElement>): Promise<void> {
    event.preventDefault();
    if (capabilities === null || selected === undefined) return;
    setBusy("publish");
    setFailure(null);
    setPublication(null);
    const sent = typedEntries.sending(commandIdField.current);
    const payload = { kind: "string", value: messageValue } as const;
    let sending: Sending | undefined;
    try {
      // Nothing is remembered that never goes.
      requireSendable(commandId, capabilities, selected, payload);
      sending = await requests.send(
        { kind: OpenRequestKind.CorrelatedMessage, definition, values: JSON.stringify([selected.channel, selected.correlationKeyId, messageValue]) },
        // The field's ID may stand for a Message of another value that is still open.
        () => requests.holds(commandId) ? globalThis.crypto.randomUUID() : commandId,
        isIdChosen ? commandId : undefined,
      );
      setCommandId(sending.id);
      // Chosen for this sending: sent again, its values find it, and other values need another one.
      setIdChosen(false);
      const answer = await api.publish(sending.id, capabilities, selected, payload);
      settle(sending, answer);
      if (answer.resolution.kind === DefinitionCorrelatedMessageResolutionKind.Semantic) sent();
      setPublication(answer);
    } catch (cause: unknown) {
      if (sending !== undefined) {
        const isUnserved = cause instanceof CorrelatedMessageUnavailableError && !sending.sentBefore;
        if (isUnserved || nothingDone(cause, sending.sentBefore)) sending.unused();
        else if (isTaken(cause)) sending.taken();
        else sending.unanswered();
      }
      if (cause instanceof DefinitionApiError && cause.code === PublicApiErrorCode.Forbidden) operator.askAgain();
      setFailure(failureOf(cause));
    } finally {
      setBusy(null);
    }
  }

  async function refreshCapabilities(): Promise<void> {
    setBusy("load");
    setFailure(null);
    try {
      const result = await api.getCapabilities(definition);
      setCapabilities(result);
      setSelectedIndex(selected === undefined ? 0
        : Math.max(0, result.messages.findIndex((message) => isSameCorrelatedMessageAddress(message, selected))));
    } catch (cause: unknown) {
      setFailure(failureOf(cause));
    } finally {
      setBusy(null);
    }
  }

  function beginNewCommand(): void {
    setCommandId(globalThis.crypto.randomUUID());
    setIdChosen(true);
    setPublication(null);
    setFailure(null);
  }

  return (
    <section className={styles.panel} aria-labelledby="correlated-message-heading">
      <div className={styles.heading}>
        <div>
          <p className={styles.eyebrow}>Exact-version Message correlation</p>
          <h2 id="correlated-message-heading">Correlated Message publication</h2>
          <p>
            The Message value supplies the correlation value. The engine selects a unique matching Process; this form supplies no Process locator.
          </p>
        </div>
        <Button everyPress
          variant={ButtonVariant.Secondary}
          isPending={busy !== null}
          onPress={() => { void refreshCapabilities(); }}
        >
          {busy === "load" ? "Loading…" : "Refresh capabilities"}
        </Button>
      </div>

      {capabilities === null ? (
        busy === "load" ? <p className={styles.notice} role="status">Loading correlated Message capabilities…</p> : null
      ) : capabilities.messages.length === 0 ? (
        <p className={styles.notice}>This exact definition version publishes no correlated Message capability.</p>
      ) : (
        <>
          <div className={styles.capabilities} aria-label="Published correlated Message capabilities">
            {capabilities.messages.map((capability, index) => (
              <CorrelatedMessageCapability
                key={index}
                capability={capability}
                selected={index === selectedIndex}
              />
            ))}
          </div>
          <OperatorOnly operator={operator} what="send a Message to a waiting instance" otherwise="Everybody reads here for which Messages this version waits.">
          <form className={styles.form} onSubmit={(event) => { void publish(event); }}>
            {capabilities.messages.length > 1 ? (
              <label>
                Message
                <select
                  name="message"
                  value={selectedIndex}
                  onChange={(event) => {
                    setSelectedIndex(Number(event.currentTarget.value));
                    setPublication(null);
                  }}
                >
                  {capabilities.messages.map(({ channel, correlationKeyId }, index) => (
                    <option key={index} value={index}>
                      {`${channel.messageId} (${channel.interfaceId} / ${channel.interfaceOperationId}), key ${correlationKeyId}`}
                    </option>
                  ))}
                </select>
              </label>
            ) : null}
            <label>
              Command ID
              <input
                ref={commandIdField}
                name="commandId"
                type="text"
                value={commandId}
                onChange={(event) => {
                  setCommandId(event.currentTarget.value);
                  setIdChosen(true);
                  setPublication(null);
                }}
                required
              />
              <small>The engine keeps its answer to a command: the same ID gives the same answer again, and “New command” takes another one.</small>
            </label>
            <label>
              Message value
              <input
                name="messageValue"
                type="text"
                value={messageValue}
                onChange={(event) => {
                  setMessageValue(event.currentTarget.value);
                  setPublication(null);
                }}
                required
              />
              <small>One non-empty string; no separate correlation-key field is accepted.</small>
            </label>
            <div className={styles.actions}>
              <Button type="submit" isPending={busy !== null}>
                {busy === "publish" ? "Publishing…" : "Publish correlated Message"}
              </Button>
              <Button everyPress
                variant={ButtonVariant.Secondary}
                isPending={busy !== null}
                onPress={beginNewCommand}
              >
                New command
              </Button>
            </div>
          </form>
          </OperatorOnly>
          <OpenRequestNotice requests={requests} kind={OpenRequestKind.CorrelatedMessage} definition={definition} afterwards={commandIdField} {...(operator.isOperator === false ? { whyNotAgain } : {})} onForgotten={(id) => {
            // Under the ID that was sent, the engine would answer for the forgotten one.
            if (id !== commandId) return;
            setCommandId(globalThis.crypto.randomUUID());
            setIdChosen(false);
          }} />
        </>
      )}

      {failure === null ? null : <CorrelatedMessageFailureNotice failure={failure} />}
      {publication === null ? null : (
        <CorrelatedMessagePublicationResult publication={publication} {...(onOpenInstance === undefined ? {} : { onOpenInstance })} />
      )}
    </section>
  );
}

/** The form goes with the right, so the notice beside it cannot ask for the Message to be entered there again. */
const whyNotAgain = "Only members of the operations group can ask what became of it. Once you are in the group again, publish the same Message with the same value here. Sent by somebody else, it may be delivered a second time.";

/** Keeps a sent Message open unless the answer says what became of it, or that nothing did and nothing was sent before. */
function settle(sending: Sending, { resolution }: DefinitionCorrelatedMessagePublication): void {
  switch (resolution.kind) {
    case DefinitionCorrelatedMessageResolutionKind.Semantic:
      return sending.decided();
    case DefinitionCorrelatedMessageResolutionKind.NotTaken:
    case DefinitionCorrelatedMessageResolutionKind.NotAccepted:
      return sending.sentBefore ? sending.unanswered() : sending.unused();
    case DefinitionCorrelatedMessageResolutionKind.Held:
    case DefinitionCorrelatedMessageResolutionKind.Indeterminate:
      return sending.unanswered();
    default:
      return assertNever(resolution);
  }
}

function Catches({ catches }: Readonly<{ catches: readonly PublicMessageCatch[] }>) {
  return catches.map((one, index) => (
    <span key={messageCatchKey(one)}>
      {index === 0 ? null : ", "}<code>{one.elementId}</code>
      {one.calledProcess === undefined ? null : <> in called Process <code>{one.calledProcess.processId}</code>, version {one.calledProcess.version}</>}
    </span>
  ));
}

export function CorrelatedMessageCapability({
  capability,
  selected,
}: Readonly<{
  capability: PublicCorrelatedMessageCapability;
  selected: boolean;
}>) {
  return (
    <dl aria-current={selected ? "true" : undefined}>
      <div>
        <dt>Awaited at</dt>
        <dd><Catches catches={capability.catches} /></dd>
      </div>
      <div>
        <dt>Interface Operation</dt>
        <dd><code>{capability.channel.interfaceId} / {capability.channel.interfaceOperationId}</code></dd>
      </div>
      <div>
        <dt>Message</dt>
        <dd><code>{capability.channel.messageId}</code></dd>
      </div>
      <div>
        <dt>Correlation key</dt>
        <dd><code>{capability.correlationKeyId}</code></dd>
      </div>
    </dl>
  );
}

/** The engine's code where one step of it takes long, for whatever reason; under the others an operator has to act (`population-gone.ts`). */
const stepWaitsCode = "host.population.receiverUnanswered";

/** Pure renderer for the closed user-visible resolution union. */
export function CorrelatedMessagePublicationResult({
  publication,
  onOpenInstance,
}: Readonly<{ publication: DefinitionCorrelatedMessagePublication; onOpenInstance?: OpenInstance }>) {
  const { resolution } = publication;
  switch (resolution.kind) {
    case DefinitionCorrelatedMessageResolutionKind.Semantic:
      switch (resolution.outcome.kind) {
        case DefinitionCorrelatedMessageSemanticOutcomeKind.Committed:
          return (
            <ResultFrame publication={publication} tone="accepted" title="Delivered to one matching Process">
              <p>The engine selected Process instance <code>{resolution.outcome.target.processInstanceId}</code>.</p>
            </ResultFrame>
          );
        case DefinitionCorrelatedMessageSemanticOutcomeKind.RejectedNoMatch:
          return (
            <ResultFrame publication={publication} tone="rejected" title="No matching subscription">
              <p>No Process changed. No instance of this version waits for this key. Once an instance waits for it, send the Message with “New command”: the same command gets this answer again. Where another Process calls this one, send the Message on the page of the calling version.</p>
            </ResultFrame>
          );
        case DefinitionCorrelatedMessageSemanticOutcomeKind.RejectedAmbiguous:
          return (
            <ResultFrame publication={publication} tone="rejected" title="Multiple matching subscriptions">
              <p>
                No Process changed. More than one step waits for this value, in one instance or in several, and this page cannot choose between them. Once only one of them still waits, send it again with “New command”. A program can add the business key of the instance through the engine's API, where the instances have different ones.
              </p>
            </ResultFrame>
          );
        case DefinitionCorrelatedMessageSemanticOutcomeKind.RejectedKeyUnreadable: {
          const { target } = resolution.outcome;
          return (
            <ResultFrame publication={publication} tone="rejected" title="A waiting instance has no key">
              <p>
                No Process changed. {target === null ? "An instance of this version" : <>Process instance <code>{target.processInstanceId}</code></>} waits for this Message and has no text to compare the value with, and while it waits so, no instance of this version gets it.{target === null ? " Which instance it is could not be found out." : ""} Once that instance has a text there, went on or was cancelled, send the Message again with “New command”. Tell whoever maintains the process model.
              </p>
              {target === null || onOpenInstance === undefined ? null
                : <Button everyPress variant={ButtonVariant.Secondary} onPress={() => { onOpenInstance({ ...target, definition: publication.definition }, false); }}>View instance in Operations</Button>}
            </ResultFrame>
          );
        }
        case DefinitionCorrelatedMessageSemanticOutcomeKind.RejectedNoLongerWaiting:
          return (
            <ResultFrame publication={publication} tone="rejected" title="No longer waiting">
              <p>
                No Process changed. Process instance <code>{resolution.outcome.target.processInstanceId}</code> went on or ended before the Message reached it. If a step still waits for this value, send it again with “New command”.
              </p>
            </ResultFrame>
          );
        case DefinitionCorrelatedMessageSemanticOutcomeKind.RejectedInstanceFull:
          return (
            <ResultFrame publication={publication} tone="rejected" title="The instance takes nothing now">
              <p>
                No Process changed, and Process instance <code>{resolution.outcome.target.processInstanceId}</code> still waits for the Message. It has done as much as the engine lets it do at one stretch. If it waits for a service too, it takes more once that service has answered: if that takes long, tell whoever runs the service. If it waits for no service, it takes more a moment later. Then send the Message with “New command”: the same command gets this answer again. The instance can be ended with Cancel Process on its page all the same.
              </p>
            </ResultFrame>
          );
        case DefinitionCorrelatedMessageSemanticOutcomeKind.Refused: {
          const { target, refusal } = resolution.outcome;
          return (
            <ResultFrame publication={publication} tone="rejected" title="Refused by the engine">
              <p>
                No Process changed{target === null ? "." : <>, and Process instance <code>{target.processInstanceId}</code> still waits.</>} {messageRefusalText(refusal)} The same command gives the same answer again, so use “New command” once the cause is gone.
                {refusal.code === null ? null : <> The engine&apos;s code is <code>{refusal.code}</code>.</>}
              </p>
            </ResultFrame>
          );
        }
        default:
          return assertNever(resolution.outcome);
      }
    case DefinitionCorrelatedMessageResolutionKind.NotTaken:
      return (
        <ResultFrame publication={publication} tone="rejected" title="Not taken at this moment">
          <p>No Process changed. The engine did not take the Message at that moment. Send it again after a while, with the same command ID and Message value. The engine&apos;s code is <code>{resolution.code}</code>.</p>
        </ResultFrame>
      );
    case DefinitionCorrelatedMessageResolutionKind.NotAccepted:
      return (
        <ResultFrame publication={publication} tone="rejected" title="Publication not accepted">
          <p>
            This sending changed nothing. If you sent this command before, that sending may have been delivered. The engine does not accept the Message as things stand, so tell whoever runs the platform the engine&apos;s code, <code>{resolution.code}</code>.
          </p>
        </ResultFrame>
      );
    case DefinitionCorrelatedMessageResolutionKind.Held:
      return (
        <ResultFrame publication={publication} tone="indeterminate" title="Taken, but not decided">
          {resolution.code === stepWaitsCode ? (
            <p>
              The engine took the Message, but what it does at the moment has taken more than 15 minutes, so it is not decided yet whether the Message will be delivered. It may go on by itself. Send the Message again with the same command ID and Message value: the engine then tells what became of it and does not deliver it twice. If the answer is still this one after some minutes, tell whoever runs the platform the engine&apos;s code, <code>{resolution.code}</code>.
            </p>
          ) : (
            <p>
              The engine took the Message and stands still, so it is not decided yet whether it will be delivered. A repeat does not change that: tell whoever runs the platform the engine&apos;s code, <code>{resolution.code}</code>. Once the engine goes on, send the Message again with the same command ID and Message value: the engine then tells what became of it and does not deliver it twice.
            </p>
          )}
        </ResultFrame>
      );
    case DefinitionCorrelatedMessageResolutionKind.Indeterminate:
      return (
        <ResultFrame publication={publication} tone="indeterminate" title="Delivery indeterminate">
          <p>Nobody knows whether the Message was delivered. Send it again with the same command ID and Message value: the engine then tells what became of it and does not deliver it twice.</p>
        </ResultFrame>
      );
    default:
      return assertNever(resolution);
  }
}

function ResultFrame({
  publication,
  tone,
  title,
  children,
}: Readonly<{
  publication: DefinitionCorrelatedMessagePublication;
  tone: "accepted" | "rejected" | "indeterminate";
  title: string;
  children: ReactNode;
}>) {
  return (
    <div className={`${styles.result} ${styles[tone]}`} aria-live="polite">
      <strong>{title}</strong>
      {children}
      <dl>
        <div>
          <dt>Command</dt>
          <dd><code>{publication.resolution.commandId}</code></dd>
        </div>
        <div>
          <dt>Ingress ordinal</dt>
          <dd>{"ingressOrdinal" in publication.resolution ? publication.resolution.ingressOrdinal : "Not assigned"}</dd>
        </div>
        <div>
          <dt>Message</dt>
          <dd><code>{publication.correlatedMessage.channel.messageId}</code></dd>
        </div>
      </dl>
    </div>
  );
}

/** Pure renderer that keeps the engine's correlation unavailability apart from a failed request. */
export function CorrelatedMessageFailureNotice({
  failure,
}: Readonly<{ failure: CorrelatedMessageFailure }>) {
  switch (failure.kind) {
    case CorrelatedMessageFailureKind.Unavailable:
      return (
        <p className={styles.notice} role="status">
          <strong>Message correlation unavailable</strong> {failure.message}
        </p>
      );
    case CorrelatedMessageFailureKind.Error:
      return <p className={styles.error} role="alert">{failure.message}</p>;
  }
}

function failureOf(cause: unknown): CorrelatedMessageFailure {
  if (cause instanceof CorrelatedMessageUnavailableError) {
    return { kind: CorrelatedMessageFailureKind.Unavailable, message: cause.message };
  }
  return {
    kind: CorrelatedMessageFailureKind.Error,
    message: cause instanceof Error ? cause.message : "Unknown platform failure",
  };
}

function assertNever(value: never): never {
  throw new Error(`unexpected correlated Message value: ${String(value)}`);
}
