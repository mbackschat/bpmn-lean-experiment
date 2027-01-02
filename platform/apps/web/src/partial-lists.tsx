/** Lines about a page that shows only a part, or an old one, of what there is. Only pages that come after the first one need them. */
import { Button, ButtonVariant } from "@bpmn-lean/platform-ui-kit";
import type { ReactNode } from "react";

import { useIsFirstTime } from "./answer-age.ts";
import type { OldAge } from "./answer-age.ts";
import { Since } from "./unread-instances.tsx";
import styles from "./unsupported-entries.module.css";

/** Says how many entries are not shown, and by `children` when they will be. */
export function OmittedEntries({ entries, children }: Readonly<{
  entries: readonly Readonly<{ name: string; shown: number | undefined; omitted: number | undefined }>[];
  children: ReactNode;
}>) {
  const lines = entries.flatMap(({ name, shown = 0, omitted }) =>
    omitted === undefined ? [] : [`${shown} of ${shown + omitted} ${name} are shown.`]);
  return lines.length === 0 ? null : (
    <div className={styles.notices} data-ui="omitted-entries">
      <p>{lines.map((line) => `${line} `)}{children}</p>
    </div>
  );
}

/**
 * The line about an old part of a page, with the button to read it again. Its age goes on counting and is not announced; `nothingNewer`
 * is, which therefore stays the same for as long as nothing newer comes, and names no time that moves. Near the permitted age the line can
 * come and go, so it is announced only the first time.
 */
export function OldPart({ old, what, nothingNewer = null, children, onReadAgain }: Readonly<{
  old: OldAge | null; what: string; nothingNewer?: ReactNode; children: ReactNode; onReadAgain: () => void;
}>) {
  const isFirstTime = useIsFirstTime(old !== null && nothingNewer !== null);
  return old === null ? null : (
    <div className={styles.notices} data-ui="old-part">
      <p>{what} as of <Since epochMs={old.sinceEpochMs} />, {old.words} ago. {children}</p>
      {nothingNewer === null ? null : <p {...(isFirstTime ? { role: "status" } : {})}>{nothingNewer}</p>}
      <div><Button everyPress variant={ButtonVariant.Secondary} onPress={onReadAgain}>Read again</Button></div>
    </div>
  );
}

/** What `OldPart` announces where the server itself gave no answer since `sinceMs`, which is later than the time that the old part is from. `why` is the server's own reason. */
export function NoNewerAnswer({ sinceMs, what, why = null }: Readonly<{ sinceMs: number; what: "answer" | "numbers"; why?: string | null }>) {
  return <>The platform has given no newer {what} since <Since epochMs={sinceMs} />. {why === null ? null : `It says: ${why} `}This page tries again by itself.</>;
}
