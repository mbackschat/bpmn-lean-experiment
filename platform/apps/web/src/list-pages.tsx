import type { WorkTaskSnapshot } from "@bpmn-lean/platform-contracts";
import { Button, ButtonVariant } from "@bpmn-lean/platform-ui-kit";
import type { ReactNode } from "react";

import { countedText } from "./counted-text.ts";
import styles from "./unsupported-entries.module.css";

/** Says how much of the whole list one page shows, and by `children` in which order. Nothing where the page is all there is. */
export function ShownOfAll({ name, list, isLaterPage, children }: Readonly<{ name: string; list: WorkTaskSnapshot | undefined; isLaterPage: boolean; children: ReactNode }>) {
  return list?.allTasks === undefined || list.tasks.length === 0 ? null : (
    <div className={styles.notices} data-ui="shown-of-all">
      <p>{`${list.tasks.length} of ${countedText(list.allTasks)} ${name} are shown. `}{children}{isLaterPage ? " This is a later page. A task that has moved up since then stands on an earlier one." : null}</p>
    </div>
  );
}

/** What stands in the place of the tasks where a page has none although it is not the whole list. */
export function EmptyPage({ list, isLaterPage }: Readonly<{ list: WorkTaskSnapshot | undefined; isLaterPage: boolean }>) {
  if (list === undefined || list.tasks.length > 0 || !isPart(list, isLaterPage)) return null;
  return <p>{list.nextPage === undefined ? "No task is left on this page. Go to the first page." : "The tasks of this page have just ended or moved. More follow on the next page."}</p>;
}

/** Whether there are other pages, so that what this one lacks says nothing of the whole list. */
export const isPart = (list: WorkTaskSnapshot | undefined, isLaterPage: boolean): boolean => isLaterPage || list?.nextPage !== undefined;

/** The ways to the other pages, behind the tasks. `onPage` gets the place of the next one, and `undefined` for the first. */
export function ListPages({ nextPage, isLaterPage, onPage }: Readonly<{ nextPage: string | undefined; isLaterPage: boolean; onPage: (after: string | undefined) => void }>) {
  return !isLaterPage && nextPage === undefined ? null : (
    <nav aria-label="Pages of this list" className={styles.pages}>
      {isLaterPage ? <Button everyPress variant={ButtonVariant.Secondary} onPress={() => { onPage(undefined); }}>First page</Button> : null}
      {nextPage === undefined ? null : <Button everyPress variant={ButtonVariant.Secondary} onPress={() => { onPage(nextPage); }}>Next page</Button>}
    </nav>
  );
}
