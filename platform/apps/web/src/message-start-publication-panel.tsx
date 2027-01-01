import { useEffect, useId, useRef, useState } from "react";
import type { FormEvent } from "react";

import { MessageStartPublicationStatus } from "@bpmn-lean/platform-contracts";
import type {
  DefinitionNoticesResponse,
  DeployedDefinitionVersion,
  MessageStartPublication,
  PublicMessageStartCapability,
  PublicProcessInstanceIdentity,
} from "@bpmn-lean/platform-contracts";
import { Button, ButtonVariant } from "@bpmn-lean/platform-ui-kit";

import { requireSendable } from "./message-start-publication-api.ts";
import type { MessageStartPublicationApiClient } from "./message-start-publication-api";
import { businessKeyHelpText, startedBusinessKey } from "./definition-start-input.ts";
import { refusedStartMessage } from "./start-refusal.ts";
import { OpenRequestNotice } from "./open-request-notice.tsx";
import { isTaken, nothingDone, OpenRequestKind } from "./open-requests.ts";
import type { OpenRequests, Sending } from "./open-requests.ts";
import styles from "./message-start-publication-panel.module.css";

/** What came of asking what the model calls its Messages, `null` until there is an answer, and how to ask again. */
export type MessageNamesReading = Readonly<{
  reading: Readonly<{ answer: Pick<DefinitionNoticesResponse, "messageNames"> } | { error: string }> | null;
  readAgain: () => void;
}>;

type OpenInstance = (instance: PublicProcessInstanceIdentity, found: boolean) => void;

export type MessageStartPublicationPanelProps = Readonly<{
  api: MessageStartPublicationApiClient;
  names: MessageNamesReading;
  definition: DeployedDefinitionVersion;
  /** The page's requests without an outcome, which outlive this panel. */
  requests: OpenRequests;
  onOpenInstance?: OpenInstance;
}>;

export function MessageStartPublicationPanel({
  api,
  names,
  definition,
  requests,
  onOpenInstance,
}: MessageStartPublicationPanelProps) {
  const messageStarts = definition.startCapabilities.messageStarts;
  const [selectedIndex, setSelectedIndex] = useState(0);
  const selectedCapability = messageStarts[selectedIndex];
  const messageNames = new Map(names.reading !== null && "answer" in names.reading ? names.reading.answer.messageNames?.map(({ messageId, name }) => [messageId, name]) : []);
  /** What the model calls the Message of a start, `null` where it has no name or the name is not read. */
  const nameOf = ({ channel }: PublicMessageStartCapability): string | null => messageNames.get(channel.messageId) ?? null;
  const [publicationId, setPublicationId] = useState<string>(
    () => globalThis.crypto.randomUUID(),
  );
  /** Whether the person wrote the ID in the field since the last sending, so that it goes as it stands. */
  const [isIdChosen, setIdChosen] = useState(false);
  const [businessKey, setBusinessKey] = useState("");
  const businessKeyHelp = useId();
  const publicationIdField = useRef<HTMLInputElement>(null);
  const [publication, setPublication] = useState<MessageStartPublication | null>(null);
  const [busy, setBusy] = useState<"publish" | "refresh" | null>(null);
  const [error, setError] = useState<string | null>(null);
  /** Two presses can come before React draws the button as pending. */
  const isSending = useRef(false);
  const isBegunAgain = useRef(false);

  /** This mounting of the panel, which stays the same while the panel is only hidden. */
  const [panel] = useState(() => ({}));
  useEffect(() => { requests.show(OpenRequestKind.MessageStart, panel); }, [requests, panel]);

  function show(answer: MessageStartPublication): void {
    setPublication(answer);
    // Its ID is used up, and the form that is shown again needs another.
    if (answer.status === MessageStartPublicationStatus.Refused) {
      setPublicationId(globalThis.crypto.randomUUID());
      setIdChosen(false);
    }
  }

  /** Shows the form for a further publication. One whose outcome is not known stays among the open requests, and its values ask after it. */
  function beginAnother(): void {
    isBegunAgain.current = true;
    setPublication(null);
    setError(null);
    setBusinessKey("");
    setPublicationId(globalThis.crypto.randomUUID());
    setIdChosen(false);
  }
  useEffect(() => {
    if (publication !== null || !isBegunAgain.current) return;
    isBegunAgain.current = false;
    publicationIdField.current?.focus();
  }, [publication]);

  const isOpen = publication === null || publication.status === MessageStartPublicationStatus.Refused;

  async function publish(event: FormEvent<HTMLFormElement>): Promise<void> {
    event.preventDefault();
    if (selectedCapability === undefined || isSending.current) {
      return;
    }
    isSending.current = true;
    setBusy("publish");
    setError(null);
    setPublication(null);
    let sending: Sending | undefined;
    try {
      const key = startedBusinessKey(businessKey);
      // Nothing is remembered that never goes.
      requireSendable(publicationId, definition, selectedCapability, key);
      sending = await requests.send(
        { kind: OpenRequestKind.MessageStart, definition, values: JSON.stringify([selectedCapability.startEventId, key]) },
        // The field's ID may stand for a publication of another business key that is still open.
        () => requests.holds(publicationId) ? globalThis.crypto.randomUUID() : publicationId,
        isIdChosen ? publicationId : undefined,
      );
      setPublicationId(sending.id);
      // Chosen for this sending: sent again, its values find it, and other values need another one.
      setIdChosen(false);
      const answer = await api.publish(sending.id, definition, selectedCapability, key);
      if (isOver(answer)) sending.decided();
      else sending.unanswered();
      show(answer);
    } catch (cause: unknown) {
      if (sending !== undefined && nothingDone(cause, sending.sentBefore)) sending.unused();
      else if (isTaken(cause)) sending?.taken();
      else sending?.unanswered();
      setError(errorMessage(cause));
    } finally {
      isSending.current = false;
      setBusy(null);
    }
  }

  async function refresh(): Promise<void> {
    if (publication === null || selectedCapability === undefined) {
      return;
    }
    setBusy("refresh");
    setError(null);
    const isStillShown = requests.stillShown(OpenRequestKind.MessageStart);
    try {
      const answer = await api.get(
        publication.publicationId,
        definition,
        selectedCapability,
      );
      show(answer);
      // An answer for a panel that is gone was seen by nobody, so its request stays.
      if (isOver(answer) && isStillShown()) requests.drop(OpenRequestKind.MessageStart, definition, answer.publicationId);
    } catch (cause: unknown) {
      setError(errorMessage(cause));
    } finally {
      setBusy(null);
    }
  }

  return (
    <section className={styles.panel} aria-labelledby="message-publication-heading">
      <div className={styles.heading}>
        <div>
          <p className={styles.eyebrow}>Exact-version Message Start</p>
          <h2 id="message-publication-heading">Message Start publication</h2>
          <p>
            One publication remains bound to {definition.processId}, version {definition.version}.
          </p>
        </div>
        {isOpen ? null : (
          <Button everyPress
            variant={ButtonVariant.Secondary}
            isPending={busy !== null}
            onPress={() => { void refresh(); }}
          >
            {busy === "refresh" ? "Refreshing…" : "Refresh publication"}
          </Button>
        )}
      </div>

      <div className={styles.capabilities} aria-label="Published Message Start capabilities">
        {messageStarts.length === 0 ? (
          <p>This exact version publishes no Message Start capability.</p>
        ) : messageStarts.map((messageStart, index) => (
          <MessageStartCapability
            key={index}
            capability={messageStart}
            name={nameOf(messageStart)}
          />
        ))}
      </div>
      {messageStarts.length === 0 || names.reading === null || !("error" in names.reading) ? null : (
        <div className={styles.unnamed}>
          <p role="alert">What the model calls its Messages could not be read, so only their IDs stand here: {names.reading.error}</p>
          <Button everyPress variant={ButtonVariant.Secondary} onPress={names.readAgain}>Read the names again</Button>
        </div>
      )}

      {selectedCapability !== undefined && isOpen ? (
        <form
          className={styles.form}
          onSubmit={(event) => { void publish(event); }}
        >
          {messageStarts.length === 1 ? null : (
            <label>
              Message to start with
              <select
                name="messageStart"
                value={selectedIndex}
                disabled={busy !== null}
                onChange={(event) => {
                  setSelectedIndex(Number(event.currentTarget.value));
                  setPublication(null);
                }}
              >
                {messageStarts.map((messageStart, index) => (
                  <option key={index} value={index}>
                    {`${nameOf(messageStart) ?? messageStart.channel.messageId} (Start Event ${messageStart.startEventId})`}
                  </option>
                ))}
              </select>
            </label>
          )}
          <label>
            Publication ID
            <input
              ref={publicationIdField}
              name="publicationId"
              type="text"
              value={publicationId}
              onChange={(event) => {
                setPublicationId(event.currentTarget.value);
                setIdChosen(true);
              }}
              required
            />
            <small>This caller-owned ID makes an identical retry refer to the same publication.</small>
          </label>
          <label>
            Business key (optional)
            <input
              name="businessKey"
              type="text"
              value={businessKey}
              aria-describedby={businessKeyHelp}
              onChange={(event) => { setBusinessKey(event.currentTarget.value); }}
            />
          </label>
          <p id={businessKeyHelp}>{businessKeyHelpText}</p>
          <Button type="submit" isPending={busy !== null}>
            {busy === "publish" ? "Publishing…" : "Publish Message Start"}
          </Button>
          <OpenRequestNotice requests={requests} kind={OpenRequestKind.MessageStart} definition={definition} afterwards={publicationIdField} onForgotten={(id) => {
            // Under the ID that was sent, a further publication would ask after the forgotten one.
            if (id !== publicationId) return;
            setPublicationId(globalThis.crypto.randomUUID());
            setIdChosen(false);
          }} />
        </form>
      ) : null}

      {error === null ? null : <p className={styles.error} role="alert">{error}</p>}
      <PublicationResult publication={publication} messageName={publication === null ? null : nameOf(publication.messageStart)} />
      {isOpen ? null : (
        <div className={styles.next}>
          {publication.status !== MessageStartPublicationStatus.Accepted || onOpenInstance === undefined ? null
            : <Button everyPress onPress={() => { onOpenInstance(publication.instance, false); }}>View instance in Operations</Button>}
          <Button variant={ButtonVariant.Secondary} isDisabled={busy !== null} onPress={beginAnother}>Publish another Message</Button>
        </div>
      )}
    </section>
  );
}

/** Whether the platform knows what became of a publication, so that the next one is another. */
const isOver = ({ status }: MessageStartPublication): boolean =>
  status === MessageStartPublicationStatus.Accepted || status === MessageStartPublicationStatus.Refused;

function MessageStartCapability({
  capability: { startEventId, channel },
  name,
}: Readonly<{ capability: PublicMessageStartCapability; name: string | null }>) {
  return (
    <dl>
      {name === null ? null : (
        <div>
          <dt>Message</dt>
          <dd>{name}</dd>
        </div>
      )}
      <div>
        <dt>Message ID</dt>
        <dd><code>{channel.messageId}</code></dd>
      </div>
      <div>
        <dt>Start Event</dt>
        <dd><code>{startEventId}</code></dd>
      </div>
      {channel.kind === "directMessage" ? null : (
        <>
          <div>
            <dt>Interface</dt>
            <dd><code>{channel.interfaceId}</code></dd>
          </div>
          <div>
            <dt>Interface Operation</dt>
            <dd><code>{channel.interfaceOperationId}</code></dd>
          </div>
        </>
      )}
    </dl>
  );
}

function PublicationResult({
  publication,
  messageName,
}: Readonly<{ publication: MessageStartPublication | null; messageName: string | null }>) {
  if (publication === null) {
    return null;
  }
  switch (publication.status) {
    case MessageStartPublicationStatus.Pending:
      return (
        <div className={`${styles.result} ${styles.pending}`} aria-live="polite">
          <strong>Delivery pending</strong>
          <code>{publication.publicationId}</code>
          <p>The durable publication has not reached a terminal delivery classification.</p>
        </div>
      );
    case MessageStartPublicationStatus.Accepted:
      return (
        <div className={`${styles.result} ${styles.accepted}`} aria-live="polite">
          <strong>Publication accepted</strong>
          <code>{publication.publicationId}</code>
          <dl>
            <div>
              <dt>Message</dt>
              <dd>{messageName ?? <code>{publication.messageStart.channel.messageId}</code>}</dd>
            </div>
            <div>
              <dt>Process instance</dt>
              <dd><code>{publication.instance.processInstanceId}</code></dd>
            </div>
            <div>
              <dt>Definition</dt>
              <dd>
                {publication.instance.definition.processId}, version {publication.instance.definition.version}
              </dd>
            </div>
          </dl>
        </div>
      );
    case MessageStartPublicationStatus.Indeterminate:
      return (
        <div className={`${styles.result} ${styles.indeterminate}`} aria-live="polite">
          <strong>Delivery indeterminate</strong>
          <code>{publication.publicationId}</code>
          <p>Nobody knows yet whether this publication started an instance. Refresh it later: it says so once the engine tells. Publishing again under the same ID never starts a second instance; under another ID it can.</p>
        </div>
      );
    case MessageStartPublicationStatus.Refused:
      return (
        <div className={`${styles.result} ${styles.indeterminate}`} aria-live="polite">
          <strong>Process instance not started</strong>
          <code>{publication.publicationId}</code>
          {publication.refusal?.code == null ? null : <code>{publication.refusal.code}</code>}
          <p>{refusedStartMessage(publication.refusal, "businessKey")}</p>
        </div>
      );
    default:
      return assertNever(publication);
  }
}

function errorMessage(error: unknown): string {
  return error instanceof Error ? error.message : "Unknown platform failure";
}

function assertNever(value: never): never {
  throw new Error(`unexpected Message Start publication: ${String(value)}`);
}
