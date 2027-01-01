import { useMemo, useRef, useState } from "react";

import { HeldStepReceived } from "@bpmn-lean/platform-contracts";
import type { PublicHeldStep, PublicIncidentSnapshot, PublicListedHeldStep } from "@bpmn-lean/platform-contracts";
import {
  Button,
  ConfirmationDialog,
  DataTable,
  DataTableCardWidth,
  DataTableResponsiveMode,
} from "@bpmn-lean/platform-ui-kit";
import type { DataTableColumn } from "@bpmn-lean/platform-ui-kit";

import { EntryMark } from "./entry-mark.tsx";
import {
  heldStepReasonText,
  heldStepReceivedText,
  releaseHeldStepLabel,
  releaseNotices,
} from "./held-step-release.ts";
import type { HeldStepReleaseNotice } from "./held-step-release.ts";
import { IncidentActionOperation, retainedIncidentActionLabel } from "./incident-action-operation.ts";
import type { IncidentOperationsApi } from "./incident-operations-api.ts";
import { BusinessKeyLines, CalledInstance, ListedStep } from "./listed-step.tsx";
import { scriptAttemptText } from "./script-end-texts.ts";
import styles from "./held-steps.module.css";
import { takesClick } from "./takes-click.ts";

export type HeldStepReleases = Readonly<{
  notice: HeldStepReleaseNotice | null;
  busy: boolean;
  /** Whether this page gave the permission of this hold, which a list read before that still shows. */
  allowed: (held: PublicHeldStep) => boolean;
  release: (held: PublicHeldStep) => void;
  resubmit: () => void;
}>;

/** One release at a time under one action ID, until the server tells how it ended; the list is read again before that is told. */
export function useHeldStepReleases(
  api: Pick<IncidentOperationsApi, "submitAction">,
  readList: () => Promise<PublicIncidentSnapshot | null>,
): HeldStepReleases {
  const operation = useMemo(() => new IncidentActionOperation(api), [api]);
  const submitted = useRef<PublicHeldStep | null>(null);
  const [allowed, setAllowed] = useState<ReadonlySet<string>>(new Set());
  const [notice, setNotice] = useState<HeldStepReleaseNotice | null>(null);
  const [busy, setBusy] = useState(false);

  async function submit(held: PublicHeldStep): Promise<void> {
    setBusy(true);
    try {
      for await (const next of releaseNotices(operation, held, readList)) {
        if (next.tone === "success") setAllowed((earlier) => new Set(earlier).add(heldStepKey(held)));
        setNotice(next);
      }
    } finally {
      setBusy(false);
    }
  }

  return {
    notice,
    busy,
    allowed: (held) => allowed.has(heldStepKey(held)),
    release: (held) => {
      operation.begin(crypto.randomUUID(), { kind: "releaseHeldStep", heldStepId: held.heldStep.id });
      submitted.current = held;
      void submit(held);
    },
    resubmit: () => {
      if (submitted.current !== null) void submit(submitted.current);
    },
  };
}

/** What one more attempt of a held step does. */
enum AttemptKind {
  CallsHandler = "callsHandler",
  RunsScript = "runsScript",
  GoesOn = "goesOn",
}

/** A handler always leaves an answer or a failure, so a step where nothing had arrived was held as its Timer or its job came due. */
function attemptOf({ heldStep: { script, received } }: PublicHeldStep): AttemptKind {
  if (script === true) return AttemptKind.RunsScript;
  return received === HeldStepReceived.None ? AttemptKind.GoesOn : AttemptKind.CallsHandler;
}

const noteIds: Readonly<Record<AttemptKind, string>> = {
  [AttemptKind.CallsHandler]: "held-step-release-warning",
  [AttemptKind.RunsScript]: "held-step-script-note",
  [AttemptKind.GoesOn]: "held-step-no-handler-note",
};

const goesOnText = "One more attempt only tries to go on from the Timer or the asynchronous step that had come due. It calls no handler again, so nothing outside this Process is written twice.";

/** The steps that wait because the engine could not use what their attempt brought, each with the one operation there is on it. */
export function HeldSteps({ entries, releases }: Readonly<{ entries: readonly PublicListedHeldStep[]; releases: HeldStepReleases }>) {
  const [asked, setAsked] = useState<PublicHeldStep | null>(null);
  const [closed, setClosed] = useState<PublicHeldStep | null>(null);
  const { notice, busy } = releases;
  // The page reads its list again while a question is open. One whose hold is gone is forgotten here, or it would come back with the next held step.
  if (asked !== null && !entries.some((held) => heldStepKey(held) === heldStepKey(asked))) {
    setAsked(null);
    setClosed(asked);
  }
  if (entries.length === 0 && notice === null && closed === null) return null;
  const heading = "Held steps";
  const has = (kind: AttemptKind) => entries.some((held) => attemptOf(held) === kind);
  return (
    <section className={styles.held} data-ui="held-steps" aria-label={heading}>
      <h3>{heading}</h3>
      {entries.length === 0 ? null : (
        <>
          <p>The engine could not use what these steps brought. Each one waits, and the rest of its Process goes on.</p>
          {has(AttemptKind.CallsHandler) ? (
            <p className={styles.warning} id={noteIds[AttemptKind.CallsHandler]}>
              One more attempt calls the handler of the step again, and anything the handler writes outside this Process can be written again.
              The call has the same idempotency key: a handler that keeps its answers under that key brings the same answer until the kept one is repaired too.
            </p>
          ) : null}
          {has(AttemptKind.RunsScript) ? (
            <p className={styles.warning} id={noteIds[AttemptKind.RunsScript]}>{`Of a step that is a script: ${scriptAttemptText("One more attempt")}`}</p>
          ) : null}
          {has(AttemptKind.GoesOn) ? (
            <p className={styles.warning} id={noteIds[AttemptKind.GoesOn]}>{`Of a step where nothing had arrived: ${goesOnText}`}</p>
          ) : null}
        </>
      )}
      {notice === null ? null : <p className={styles[notice.tone]} role={notice.tone === "error" ? "alert" : "status"}>{notice.message}</p>}
      {notice?.resubmit === true ? (
        <div><Button isDisabled={busy} onPress={releases.resubmit}>{retainedIncidentActionLabel("releaseHeldStep")}</Button></div>
      ) : null}
      {closed === null ? null : (
        <p className={styles.status} role="status">
          {`The question about step ${closed.heldStep.id.occurrence.elementId} was closed, because the list does not show this hold any more. No further attempt was asked for.`}
        </p>
      )}
      {entries.length === 0 ? null : (
        <DataTable
          aria-label={heading}
          columns={columnsFor(releases, (held) => {
            setClosed(null);
            setAsked(held);
          })}
          responsiveMode={DataTableResponsiveMode.Cards}
          rowId={heldStepKey}
          rows={entries}
        />
      )}
      <ConfirmationDialog
        cancelLabel="Keep the step held"
        confirmLabel={releaseHeldStepLabel}
        isOpen={asked !== null}
        title={`Allow one more attempt of step ${asked?.heldStep.id.occurrence.elementId ?? ""}?`}
        onCancel={() => { setAsked(null); }}
        onConfirm={(click) => {
          if (!takesClick(click)) return;
          setAsked(null);
          if (asked !== null) releases.release(asked);
        }}
      >
        {asked === null ? null : <AttemptQuestion kind={attemptOf(asked)} />}
        <p>If the engine cannot use that attempt either, the step is held again.</p>
      </ConfirmationDialog>
    </section>
  );
}

function AttemptQuestion({ kind }: Readonly<{ kind: AttemptKind }>) {
  switch (kind) {
    case AttemptKind.CallsHandler:
      return (
        <>
          <p>This allows one attempt, not a series. It calls the handler of the step again, and anything the handler writes outside this Process can be written again.</p>
          <p>A handler that keeps its answers brings the same one until the kept one is repaired too.</p>
        </>
      );
    case AttemptKind.RunsScript:
      return <p>{`This allows one attempt, not a series. ${scriptAttemptText("One more attempt")}`}</p>;
    case AttemptKind.GoesOn:
      return <p>{`This allows one attempt, not a series. ${goesOnText}`}</p>;
  }
}

function columnsFor(releases: HeldStepReleases, ask: (held: PublicHeldStep) => void): readonly DataTableColumn<PublicListedHeldStep>[] {
  return [{
    id: "processId", header: "Process ID", responsiveLabel: "Process ID",
    cell: ({ hostingInstance }) => <code>{hostingInstance.definition.processId}</code>,
  }, {
    id: "hostingInstance", header: "Hosting Process instance", responsiveLabel: "Hosting Process instance",
    cell: ({ hostingInstance, businessKeys }) => <><code>{hostingInstance.processInstanceId}</code><BusinessKeyLines keys={businessKeys} /></>,
  }, {
    id: "step", header: "Step", responsiveLabel: "Step",
    cell: ({ hostingInstance, heldStep: { id: { occurrence } }, stepName, mayBeOver }) => (
      <>
        <ListedStep elementId={occurrence.elementId} stepName={stepName} />
        <CalledInstance hosting={hostingInstance.processInstanceId} own={occurrence.processInstanceId} />
        <EntryMark mayBeOver={mayBeOver}>This step may no longer be held.</EntryMark>
      </>
    ),
  }, {
    id: "since", header: "Held since", responsiveLabel: "Held since",
    cell: ({ heldStep: { heldAt } }) => <time dateTime={heldAt}>{new Date(heldAt).toLocaleString()}</time>,
  }, {
    id: "reason", header: "Reason", responsiveLabel: "Reason", cardWidth: DataTableCardWidth.Full,
    cell: ({ heldStep: { reason } }) => heldStepReasonText[reason],
  }, {
    id: "received", header: "What had arrived", responsiveLabel: "What had arrived", cardWidth: DataTableCardWidth.Full,
    cell: ({ heldStep: { received } }) => heldStepReceivedText[received],
  }, {
    id: "action", header: "Action", responsiveLabel: "Action", cardWidth: DataTableCardWidth.Full,
    cell: (held) => releases.allowed(held) ? "One more attempt is allowed" : (
      <Button
        aria-describedby={noteIds[attemptOf(held)]}
        isDisabled={releases.busy || releases.notice?.resubmit === true}
        onClick={(click) => { if (takesClick(click)) ask(held); }}
      >
        {releaseHeldStepLabel}
      </Button>
    ),
  }];
}

function heldStepKey({ heldStep: { id: { life, number } } }: PublicHeldStep): string {
  return `${life} ${number}`;
}
