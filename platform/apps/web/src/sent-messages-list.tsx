import { PublicApiErrorCode } from "@bpmn-lean/platform-contracts";
import type { ListedMessage, SentMessagePlace } from "@bpmn-lean/platform-contracts";
import { Button, ButtonVariant, DataTable, DataTableCardWidth, DataTableResponsiveMode } from "@bpmn-lean/platform-ui-kit";
import type { DataTableColumn } from "@bpmn-lean/platform-ui-kit";
import { useQuery } from "@tanstack/react-query";
import { useEffect, useState } from "react";

import { DefinitionApiError } from "./definitions-api.ts";
import { messageResultText } from "./message-result-texts.ts";
import { MessageResultNote } from "./message-result.tsx";
import styles from "./messages-panel.module.css";
import { readAgainAfterMs, useReadAgain } from "./read-again.ts";
import type { SentMessagesApi } from "./sent-messages-api.ts";
import type { OperatorRight } from "./signed-in-person.ts";
import { NotReadAgain, OldReading } from "./unread-instances.tsx";

/** Under which the pages of the list are kept, so that a sending can have them read again. */
export const sentMessagesKey = "sent-messages";

/** The Messages sent last, whoever sent them and by whatever way, for the operators alone. */
export function SentMessagesList({ api, isActive, operator, onOpenInstance }: Readonly<{
  api: Pick<SentMessagesApi, "list">;
  isActive: boolean;
  operator: OperatorRight;
  onOpenInstance?: ((processInstanceId: string) => void) | undefined;
}>) {
  const [before, setBefore] = useState<SentMessagePlace | null>(null);
  const page = useQuery({
    queryKey: [sentMessagesKey, before],
    queryFn: () => api.list(before ?? undefined),
    enabled: isActive,
    refetchOnWindowFocus: false,
    retry: false,
  });
  const { isFailing, isOld, isReadingOld, readNow } = useReadAgain({
    isReading: page.isFetching, isOn: isActive, readAtMs: page.data === undefined ? null : page.dataUpdatedAt, afterMs: readAgainAfterMs.quiet,
    read: async () => await page.refetch({ cancelRefetch: false, throwOnError: true }),
  });
  const isForbidden = page.error instanceof DefinitionApiError && page.error.code === PublicApiErrorCode.Forbidden;
  useEffect(() => { if (isForbidden) operator.askAgain(); }, [isForbidden, operator]);
  const isTold = page.data !== undefined && (isFailing || (isOld && page.isError));
  const { messages = [], unnamed, next = null } = page.data ?? {};
  return (
    <section className={styles.list} aria-labelledby="sent-messages-heading">
      <div className={styles.heading}>
        <h2 id="sent-messages-heading">Messages sent last</h2>
        <Button everyPress variant={ButtonVariant.Secondary} isPending={page.isFetching} onPress={readNow}>Refresh Messages</Button>
      </div>
      <p>Every Message that was sent to the platform by its name, on this page or by a program, the last one first.</p>
      {page.isPending ? <p role="status">Loading the Messages…</p> : null}
      {page.data === undefined && page.error !== null ? <p role="alert" className={styles.failure}>{page.error.message}</p> : null}
      <OldReading sinceMs={isReadingOld && !isTold ? page.dataUpdatedAt : null} />
      <NotReadAgain sinceMs={isTold ? page.dataUpdatedAt : null} />
      {unnamed === undefined ? null : <p>{unnamed === 1 ? "The record of one more Message" : `The records of ${String(unnamed)} more Messages`} cannot be read. Tell whoever runs the platform.</p>}
      {page.data !== undefined && messages.length === 0 && unnamed === undefined ? <p>{before === null ? "Nobody has sent a Message by its name." : "No older Messages."}</p> : null}
      {messages.length === 0 ? null : (
        <DataTable
          aria-label="Messages sent last"
          columns={columns}
          rows={messages}
          rowId={({ commandId }) => commandId}
          responsiveMode={DataTableResponsiveMode.Cards}
          rowDetails={{ title: "Details", content: (message) => <MessageResultNote message={message} onOpenInstance={onOpenInstance} /> }}
        />
      )}
      {before === null && next === null ? null : (
        <div className={styles.actions}>
          {next === null ? null : <Button everyPress variant={ButtonVariant.Secondary} isDisabled={page.isFetching} onPress={() => { setBefore(next); }}>Show older Messages</Button>}
          {before === null ? null : <Button everyPress variant={ButtonVariant.Secondary} onPress={() => { setBefore(null); }}>Back to the last ones</Button>}
        </div>
      )}
    </section>
  );
}

const columns: readonly DataTableColumn<ListedMessage>[] = [{
  id: "sent", header: "Sent", responsiveLabel: "Sent", cell: ({ sentAt }) => <time dateTime={sentAt}>{new Date(sentAt).toLocaleString()}</time>,
}, {
  id: "by", header: "By", responsiveLabel: "By", cell: ({ sentBy }) => sentBy,
}, {
  id: "name", header: "Message", responsiveLabel: "Message", cardWidth: DataTableCardWidth.Full, cell: ({ name }) => name,
}, {
  id: "key", header: "Business key", responsiveLabel: "Business key", cell: ({ businessKey }) => businessKey ?? "None",
}, {
  id: "result", header: "Result", responsiveLabel: "Result", cardWidth: DataTableCardWidth.Full, cell: (message) => messageResultText(message).title,
}];
