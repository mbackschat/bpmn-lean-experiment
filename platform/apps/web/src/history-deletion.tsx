import { useId, useState } from "react";
import type { FormEvent } from "react";

import { Button, ButtonVariant, ConfirmationDialog, InlineDisclosure } from "@bpmn-lean/platform-ui-kit";

import { useNowAmong } from "./answer-age.ts";
import { changeText, countedText, countTexts, defaultText, deletionQuestion, stateText, typedDays, wishNow } from "./history-deletion-texts.ts";
import type { HistoryDeletionSetting } from "./history-deletion-texts.ts";
import styles from "./history-deletion.module.css";
import type { HistoryDeletionChanges, HistoryDeletionView } from "./use-history-deletion.ts";

const heading = "Deletion of ended instances";

/** Whether ended instances are deleted, how many would go, which ones stay and why, and the setting of that. It is no incident. */
export function HistoryDeletionSection({ view, changes }: Readonly<{ view: HistoryDeletionView; changes: HistoryDeletionChanges }>) {
  if (view === null || (view !== "unknown" && view.deletion === null)) return null;
  return (
    <section className={styles.deletion} data-ui="history-deletion" aria-label={heading}>
      <h3>{heading}</h3>
      {view === "unknown" || view.deletion === null
        ? <p role="status">Whether ended instances are deleted is not known: the platform could not read it. Reload the page to ask again.</p>
        : <Setting setting={view.deletion} changes={changes} />}
    </section>
  );
}

function Setting({ setting, changes }: Readonly<{ setting: HistoryDeletionSetting; changes: HistoryDeletionChanges }>) {
  const { canBeTurnedOn, counted, changes: [last] } = setting;
  const now = useNowAmong(last?.deletesFrom === null || last === undefined ? [] : [Date.parse(last.deletesFrom)]);
  const wish = wishNow(setting);
  const question = changes.asked === null ? null : deletionQuestion(changes.asked.wish, setting);
  return (
    <>
      <p>{stateText(setting, now)}</p>
      {counted === null
        ? <p>Nobody has counted the ended instances yet. A recovery Worker of the platform does that soon after it starts. After an update it first notes a time for each instance that ended before, which can take an hour. If this stays, the log of a recovery Worker says why.</p>
        : <>{countTexts(counted, wish.isOn).map((text) => <p key={text}>{text}</p>)}<p>{countedText(counted, last?.revision ?? 0, now)}</p></>}
      <p>{defaultText(wish.defaultDays)}</p>
      <DefaultDays key={last?.revision ?? 0} defaultDays={wish.defaultDays} busy={changes.busy} onSave={(defaultDays) => { changes.want(setting, { ...wish, defaultDays }); }} />
      {wish.isOn ? <Button isDisabled={changes.busy} variant={ButtonVariant.Secondary} onPress={() => { changes.want(setting, { ...wish, isOn: false }); }}>Turn deletion off</Button>
        : canBeTurnedOn ? <Button isDisabled={changes.busy} variant={ButtonVariant.Secondary} onPress={() => { changes.want(setting, { ...wish, isOn: true }); }}>Turn deletion on…</Button>
          : <p>Deletion cannot be turned on yet, because this release of the platform has no part that deletes instances. You can set the default already.</p>}
      {changes.notice === null ? null : <p role={changes.notice.isFailure ? "alert" : "status"}>{changes.notice.text}</p>}
      {setting.changes.length === 0 ? null : (
        <InlineDisclosure title="the changes of this setting">
          <ul>{setting.changes.map((change) => <li key={change.revision}>{changeText(change)}</li>)}</ul>
        </InlineDisclosure>
      )}
      <ConfirmationDialog cancelLabel="Keep everything" confirmLabel="Delete from tomorrow on" isOpen={question !== null} title={question?.title ?? ""} onCancel={() => { changes.answer(false); }} onConfirm={() => { changes.answer(true); }}>
        {question?.consequences.map((text) => <p key={text}>{text}</p>)}
      </ConfirmationDialog>
    </>
  );
}

function DefaultDays({ defaultDays, busy, onSave }: Readonly<{ defaultDays: number | null; busy: boolean; onSave: (defaultDays: number | null) => void }>) {
  const helpId = useId();
  const [typed, setTyped] = useState(defaultDays === null ? "" : String(defaultDays));
  const days = typedDays(typed);
  const save = (event: FormEvent): void => {
    event.preventDefault();
    if (days !== undefined && days !== defaultDays) onSave(days);
  };
  return (
    <form className={styles.default} onSubmit={save}>
      <label>
        <span>Default for models that name no days</span>
        <input type="text" inputMode="numeric" value={typed} disabled={busy} aria-describedby={helpId} aria-invalid={days === undefined} onChange={(event) => { setTyped(event.currentTarget.value); }} />
      </label>
      <Button type="submit" isDisabled={busy || days === undefined || days === defaultDays} variant={ButtonVariant.Secondary}>Save default</Button>
      <span id={helpId} role={days === undefined ? "alert" : undefined}>{days === undefined
        ? "Enter a whole number of days, at most 2,147,483,647, or nothing."
        : "A number of days after the end of an instance. Leave it empty to keep these instances. Days that a model names count before it."}</span>
    </form>
  );
}
