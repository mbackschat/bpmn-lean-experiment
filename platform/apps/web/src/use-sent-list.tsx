import { PublicApiErrorCode } from "@bpmn-lean/platform-contracts";
import type { SentMessagePlace } from "@bpmn-lean/platform-contracts";
import { Button, ButtonVariant, DataTable, DataTableCardWidth, DataTableResponsiveMode } from "@bpmn-lean/platform-ui-kit";
import type { DataTableColumn } from "@bpmn-lean/platform-ui-kit";
import { useQuery } from "@tanstack/react-query";
import { useEffect, useState } from "react";
import type { ReactNode } from "react";

import { DefinitionApiError } from "./definitions-api.ts";
import { readAgainAfterMs, useReadAgain } from "./read-again.ts";
import styles from "./sending.module.css";
import type { OperatorRight } from "./signed-in-person.ts";
import { NotReadAgain, OldReading } from "./unread-instances.tsx";

type Listed = Readonly<{ commandId: string; sentAt: string; sentBy: string; name: string }>;
type ListedPage<Sent> = Readonly<{ sent: readonly Sent[]; unnamed?: number; next: SentMessagePlace | null }>;

/** Draws those of one kind that were sent last, whoever sent them and by whatever way, for the operators alone. */
export function useSentList<Sent extends Listed>({ noun, queryKey, read, resultTitle, details, more = [], isActive, operator }: Readonly<{
  noun: string;
  /** Under which the pages are kept, so that a sending can have them read again. */
  queryKey: string;
  read: (before: SentMessagePlace | undefined) => Promise<ListedPage<Sent>>;
  resultTitle: (sent: Sent) => string;
  details: (sent: Sent) => ReactNode;
  /** The columns that only this kind has, before that of the result. */
  more?: readonly DataTableColumn<Sent>[];
  isActive: boolean;
  operator: OperatorRight;
}>): ReactNode {
  const [before, setBefore] = useState<SentMessagePlace | null>(null);
  const page = useQuery({
    queryKey: [queryKey, before],
    queryFn: () => read(before ?? undefined),
    enabled: isActive,
    refetchOnWindowFocus: false,
  });
  const { isFailing, isOld, isReadingOld, readNow } = useReadAgain({
    isReading: page.isFetching, isOn: isActive, readAtMs: page.data === undefined ? null : page.dataUpdatedAt, afterMs: readAgainAfterMs.quiet,
    failuresBefore: page.data === undefined && page.isError ? 1 : 0,
    read: async () => await page.refetch({ cancelRefetch: false, throwOnError: true }),
  });
  const isForbidden = page.error instanceof DefinitionApiError && page.error.code === PublicApiErrorCode.Forbidden;
  useEffect(() => { if (isForbidden) operator.askAgain(); }, [isForbidden, operator]);
  const isTold = page.data !== undefined && (isFailing || (isOld && page.isError));
  const { sent = [], unnamed, next = null } = page.data ?? {};
  const title = `${noun}s sent last`;
  const columns: readonly DataTableColumn<Sent>[] = [{
    id: "sent", header: "Sent", responsiveLabel: "Sent", cell: ({ sentAt }) => <time dateTime={sentAt}>{new Date(sentAt).toLocaleString()}</time>,
  }, {
    id: "by", header: "By", responsiveLabel: "By", cell: ({ sentBy }) => sentBy,
  }, {
    id: "name", header: noun, responsiveLabel: noun, cardWidth: DataTableCardWidth.Full, cell: ({ name }) => name,
  }, ...more, {
    id: "result", header: "Result", responsiveLabel: "Result", cardWidth: DataTableCardWidth.Full, cell: resultTitle,
  }];
  return (
    <section className={styles.list} aria-labelledby={`${queryKey}-heading`}>
      <div className={styles.heading}>
        <h2 id={`${queryKey}-heading`}>{title}</h2>
        <Button everyPress variant={ButtonVariant.Secondary} isPending={page.isFetching} onPress={readNow}>{`Refresh ${noun}s`}</Button>
      </div>
      <p>{`Every ${noun} that was sent to the platform by its name, on this page or by a program, the last one first.`}</p>
      {page.isPending ? <p role="status">{`Loading the ${noun}s…`}</p> : null}
      {page.data === undefined && page.error !== null ? <p role="alert" className={styles.failure}>{page.error.message}</p> : null}
      <OldReading sinceMs={isReadingOld && !isTold ? page.dataUpdatedAt : null} />
      <NotReadAgain sinceMs={isTold ? page.dataUpdatedAt : null} />
      {unnamed === undefined ? null : <p>{unnamed === 1 ? `The record of one more ${noun}` : `The records of ${String(unnamed)} more ${noun}s`} cannot be read. Tell whoever runs the platform.</p>}
      {page.data !== undefined && sent.length === 0 && unnamed === undefined ? <p>{before === null ? `Nobody has sent a ${noun} by its name.` : `No older ${noun}s.`}</p> : null}
      {sent.length === 0 ? null : (
        <DataTable
          aria-label={title}
          columns={columns}
          rows={sent}
          rowId={({ commandId }) => commandId}
          responsiveMode={DataTableResponsiveMode.Cards}
          rowDetails={{ title: "Details", content: details }}
        />
      )}
      {before === null && next === null ? null : (
        <div className={styles.actions}>
          {next === null ? null : <Button everyPress variant={ButtonVariant.Secondary} isDisabled={page.isFetching} onPress={() => { setBefore(next); }}>{`Show older ${noun}s`}</Button>}
          {before === null ? null : <Button everyPress variant={ButtonVariant.Secondary} onPress={() => { setBefore(null); }}>Back to the last ones</Button>}
        </div>
      )}
    </section>
  );
}
