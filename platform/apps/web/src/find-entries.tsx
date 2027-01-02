import { decodeFindText } from "@bpmn-lean/platform-contracts";
import { Button, ButtonVariant } from "@bpmn-lean/platform-ui-kit";
import { useEffect, useId, useRef, useState } from "react";
import type { FormEvent } from "react";

import styles from "./find-entries.module.css";

/**
 * The one field that searches a list. `find` is the search that the page shows and `onFind` gets the next one, `undefined` for the whole
 * list. What a person types stays theirs: only a search that came from elsewhere, as from the browser's Back, replaces it.
 */
export function FindEntries({ label, help, find, onFind }: Readonly<{
  label: string; help: string; find: string | undefined; onFind: (find: string | undefined) => void;
}>) {
  const helpId = useId();
  const field = useRef<HTMLInputElement>(null);
  const [typed, setTyped] = useState(find ?? "");
  const [refusal, setRefusal] = useState<string | null>(null);
  const sent = useRef(find);
  useEffect(() => {
    if (find === sent.current) return;
    sent.current = find;
    setTyped(find ?? "");
    setRefusal(null);
  }, [find]);
  const send = (next: string | undefined): void => {
    sent.current = next;
    setRefusal(null);
    onFind(next);
  };
  const submit = (event: FormEvent<HTMLFormElement>): void => {
    event.preventDefault();
    const words = typed.trim();
    try {
      send(words === "" ? undefined : decodeFindText(words));
    } catch (cause: unknown) {
      setRefusal(cause instanceof Error ? cause.message : "This search is not possible.");
    }
  };
  return (
    <form data-only-shows className={styles.find} role="search" onSubmit={submit}>
      <label>
        {label}
        <input ref={field} type="text" value={typed} aria-describedby={helpId} onChange={(event) => { setTyped(event.currentTarget.value); }} />
      </label>
      <Button everyPress type="submit" variant={ButtonVariant.Secondary}>Search</Button>
      {find === undefined ? null : (
        <Button everyPress
          variant={ButtonVariant.Secondary}
          onPress={() => {
            setTyped("");
            send(undefined);
            // This button goes with the search, so the focus moves to the field, which stays.
            field.current?.focus();
          }}
        >
          Clear search
        </Button>
      )}
      <p id={helpId}>{help}</p>
      {refusal === null ? null : <p className={styles.refusal} role="alert">{refusal}</p>}
    </form>
  );
}
