import type { ListedSignal } from "@bpmn-lean/platform-contracts";

import type { SentSignalsApi } from "./sent-signals-api.ts";
import { signalResultText } from "./signal-result-texts.ts";
import { SignalResultNote } from "./signal-result.tsx";
import type { OperatorRight } from "./signed-in-person.ts";
import { useSentList } from "./use-sent-list.tsx";

/** Under which the pages of the list are kept, so that a sending can have them read again. */
export const sentSignalsKey = "sent-signals";

/** The Signals sent last from outside, whoever sent them and by whatever way. Those that an instance sent are not among them. */
export function SentSignalsList({ api, isActive, operator, onOpenInstance }: Readonly<{
  api: Pick<SentSignalsApi, "list" | "find">;
  isActive: boolean;
  operator: OperatorRight;
  onOpenInstance?: ((processInstanceId: string) => void) | undefined;
}>) {
  return useSentList<ListedSignal>({
    noun: "Signal", queryKey: sentSignalsKey, isActive, operator,
    read: async (before) => {
      const { signals, ...page } = await api.list(before);
      return { ...page, sent: signals };
    },
    resultTitle: ({ result }) => signalResultText(result).title,
    details: (signal) => <SignalResultNote signal={signal} readWhole={async () => await api.find(signal.commandId)} onOpenInstance={onOpenInstance} />,
  });
}
