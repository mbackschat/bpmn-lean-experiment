import type { ListedMessage } from "@bpmn-lean/platform-contracts";
import type { DataTableColumn } from "@bpmn-lean/platform-ui-kit";

import { messageResultText } from "./message-result-texts.ts";
import { MessageResultNote } from "./message-result.tsx";
import type { SentMessagesApi } from "./sent-messages-api.ts";
import type { OperatorRight } from "./signed-in-person.ts";
import { useSentList } from "./use-sent-list.tsx";

/** Under which the pages of the list are kept, so that a sending can have them read again. */
export const sentMessagesKey = "sent-messages";

/** The Messages sent last, whoever sent them and by whatever way, for the operators alone. */
export function SentMessagesList({ api, isActive, operator, onOpenInstance }: Readonly<{
  api: Pick<SentMessagesApi, "list">;
  isActive: boolean;
  operator: OperatorRight;
  onOpenInstance?: ((processInstanceId: string) => void) | undefined;
}>) {
  return useSentList<ListedMessage>({
    noun: "Message", queryKey: sentMessagesKey, isActive, operator, more: [keyColumn],
    read: async (before) => {
      const { messages, ...page } = await api.list(before);
      return { ...page, sent: messages };
    },
    resultTitle: (message) => messageResultText(message).title,
    details: (message) => <MessageResultNote message={message} onOpenInstance={onOpenInstance} />,
  });
}

const keyColumn: DataTableColumn<ListedMessage> = { id: "key", header: "Business key", responsiveLabel: "Business key", cell: ({ businessKey }) => businessKey ?? "None" };
