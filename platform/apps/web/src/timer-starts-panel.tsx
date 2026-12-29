import { useCallback, useEffect, useRef, useState } from "react";

import { TimerStartEngineLack, TimerStartState, TimerStartWish, openNotMade } from "@bpmn-lean/platform-contracts";
import type { PublicTimerStart, PublicTimerStartNotMade, TimerStartListResponse } from "@bpmn-lean/platform-contracts";
import { Button, ButtonVariant, ConfirmationDialog, DataTable, DataTableCardWidth, DataTableResponsiveMode } from "@bpmn-lean/platform-ui-kit";
import type { DataTableColumn } from "@bpmn-lean/platform-ui-kit";

import { LatestRequest } from "./latest-request.ts";
import {
  ageText, byHandText, changeQuestion, changedText, doneText, nextText, notMadeText, requestedText, scheduleText, sourceText, startedText, stateText, timerName, untilDeployedText, zonedDate,
} from "./timer-start-texts.ts";
import { failedChangeText, failureSentence } from "./timer-starts-api.ts";
import type { TimerStartsApi } from "./timer-starts-api.ts";
import styles from "./timer-starts-panel.module.css";

export type TimerNotice = Readonly<{ tone: "status" | "success" | "error"; message: string }>;

export type TimerStartsPanelProps = Readonly<{ api: TimerStartsApi; openInstance?: (processInstanceId: string) => void }>;

/** Reads the timers when the page opens and after everything done on it. */
export function TimerStartsPanel({ api, openInstance }: TimerStartsPanelProps) {
  const [list, setList] = useState<TimerStartListResponse | null>(null);
  const [notice, setNotice] = useState<TimerNotice | null>(null);
  const [busy, setBusy] = useState(true);
  const requests = useRef(new LatestRequest());

  const load = useCallback(async (): Promise<string | null> => {
    const generation = requests.current.begin();
    try {
      const next = await api.list();
      if (requests.current.isCurrent(generation)) setList(next);
      return null;
    } catch (cause: unknown) {
      return failureSentence(cause);
    }
  }, [api]);

  const act = useCallback(async (work: () => Promise<TimerNotice | null>): Promise<void> => {
    setBusy(true);
    setNotice(null);
    let next: TimerNotice | null;
    try {
      next = await work();
    } catch (cause: unknown) {
      next = { tone: "error", message: failedChangeText(cause) };
    }
    const unread = await load();
    setNotice(unread === null ? next : { tone: "error", message: `${next === null ? "" : `${next.message} `}The timers could not be read: ${unread}` });
    setBusy(false);
  }, [load]);

  useEffect(() => {
    void act(async () => null);
    return () => { requests.current.invalidate(); };
  }, [act]);

  return (
    <TimerStarts
      busy={busy}
      list={list}
      notice={notice}
      {...(openInstance === undefined ? {} : { openInstance })}
      onChange={(timer, wish) => {
        void act(async () => {
          const { timerStart, alsoHeld } = await api.change(timer, { state: wish, revision: timer.revision });
          return { tone: "success", message: changedText(timerStart, alsoHeld) };
        });
      }}
      onDone={(timer, { reason, refusal, count }) => {
        void act(async () => {
          await api.done(timer, { reason, refusal, count });
          return { tone: "success", message: `Marked as done for ${timerName(timer)}. The entry comes back at the next date without an instance.` };
        });
      }}
      onReload={() => { void act(async () => null); }}
    />
  );
}

type TimerStartsProps = Readonly<{
  list: TimerStartListResponse | null;
  notice: TimerNotice | null;
  busy: boolean;
  openInstance?: (processInstanceId: string) => void;
  onChange: (timer: PublicTimerStart, wish: TimerStartWish) => void;
  onDone: (timer: PublicTimerStart, entry: PublicTimerStartNotMade) => void;
  onReload: () => void;
}>;

type MissedDates = Readonly<{ timer: PublicTimerStart; entry: PublicTimerStartNotMade }>;

export function TimerStarts({ list, notice, busy, openInstance, onChange, onDone, onReload }: TimerStartsProps) {
  const [asked, setAsked] = useState<Readonly<{ timer: PublicTimerStart; wish: TimerStartWish }> | null>(null);
  const timers = list?.timerStarts ?? [];
  const missed = timers.flatMap((timer) => timer.notMade.filter((entry) => openNotMade(entry) > 0).map((entry): MissedDates => ({ timer, entry })));
  const question = asked === null ? null : changeQuestion(asked.timer, asked.wish);
  return (
    <section className={styles.panel} data-ui="timer-starts" aria-labelledby="timer-starts-heading">
      <div className={styles.heading}>
        <h2 id="timer-starts-heading">Timers</h2>
        <Button variant={ButtonVariant.Secondary} isDisabled={busy} onPress={onReload}>Refresh timers</Button>
      </div>
      <p>These processes start instances by themselves at the dates of a timer. A held timer starts none until somebody releases it.</p>
      {notice === null ? null : <p className={styles[notice.tone]} role={notice.tone === "error" ? "alert" : "status"}>{notice.message}</p>}
      {list === null && busy ? <p role="status">Reading the timers…</p> : null}
      {list !== null && timers.length === 0 ? <p>No deployed process starts by a timer.</p> : null}
      {missed.length === 0 ? null : (
        <section className={styles.section} aria-label="Dates without an instance">
          <h3>Dates without an instance</h3>
          <p>Mark an entry as done once you have looked at it. That starts nothing, and the entry comes back at the next such date.</p>
          <DataTable
            aria-label="Dates without an instance"
            columns={missedColumns(busy, onDone)}
            responsiveMode={DataTableResponsiveMode.Cards}
            rowId={({ timer, entry }) => `${timerName(timer)} ${entry.reason} ${entry.refusal ?? ""}`}
            rows={missed}
          />
        </section>
      )}
      {timers.length === 0 ? null : (
        <DataTable
          aria-label="Timers"
          columns={timerColumns(busy, openInstance, (timer, wish) => { setAsked({ timer, wish }); })}
          responsiveMode={DataTableResponsiveMode.Cards}
          rowDetails={{ title: "details", content: (timer) => <TimerDetails timer={timer} /> }}
          rowId={timerName}
          rows={timers}
        />
      )}
      {list?.more === true ? <p role="status">There are more timers than these {timers.length}. Those that the engine has not confirmed come first, and then those with dates without an instance.</p> : null}
      <ConfirmationDialog
        cancelLabel={question?.cancel ?? ""}
        confirmLabel={question?.confirm ?? ""}
        isOpen={asked !== null}
        title={question?.title ?? ""}
        onCancel={() => { setAsked(null); }}
        onConfirm={() => {
          setAsked(null);
          if (asked !== null) onChange(asked.timer, asked.wish);
        }}
      >
        {question?.consequences.map((consequence) => <p key={consequence}>{consequence}</p>)}
      </ConfirmationDialog>
    </section>
  );
}

function missedColumns(busy: boolean, onDone: TimerStartsProps["onDone"]): readonly DataTableColumn<MissedDates>[] {
  return [{
    id: "process", header: "Process", responsiveLabel: "Process",
    cell: ({ timer: { processId, version } }) => <><code>{processId}</code> version {version}</>,
  }, {
    id: "happened", header: "What happened", responsiveLabel: "What happened", cardWidth: DataTableCardWidth.Full,
    cell: ({ entry }) => {
      const done = doneText(entry);
      return <div className={styles.cell}><span>{notMadeText(entry)}</span>{done === null ? null : <span className={styles.source}>{done}</span>}</div>;
    },
  }, {
    id: "action", header: "Action", responsiveLabel: "Action",
    cell: ({ timer, entry }) => (
      <Button aria-label={`Mark as done: ${timerName(timer)}`} variant={ButtonVariant.Secondary} isDisabled={busy} onPress={() => { onDone(timer, entry); }}>
        Mark as done
      </Button>
    ),
  }];
}

function timerColumns(
  busy: boolean, openInstance: TimerStartsProps["openInstance"], ask: (timer: PublicTimerStart, wish: TimerStartWish) => void,
): readonly DataTableColumn<PublicTimerStart>[] {
  const instance = (processInstanceId: string) => openInstance === undefined ? <code>{processInstanceId}</code> : (
    <Button aria-label={`Open Process instance ${processInstanceId}`} variant={ButtonVariant.Secondary} onPress={() => { openInstance(processInstanceId); }}>
      Open instance
    </Button>
  );
  return [{
    id: "process", header: "Process", responsiveLabel: "Process",
    cell: ({ processId, version }) => <><code>{processId}</code> version {version}</>,
  }, {
    id: "state", header: "State", responsiveLabel: "State", cardWidth: DataTableCardWidth.Full,
    cell: (timer) => {
      const age = ageText(timer, Date.now());
      return (
        <div className={styles.cell}>
          <span>{stateText(timer)}</span>
          {age === null ? null : <strong>{age}</strong>}
          {timer.engineLacks === TimerStartEngineLack.LaterVersion ? null : <span className={styles.source}>{sourceText(timer)}</span>}
        </div>
      );
    },
  }, {
    id: "next", header: "Next start", responsiveLabel: "Next start", cardWidth: DataTableCardWidth.Full,
    cell: (timer) => nextText(timer),
  }, {
    id: "last", header: "Last starts", responsiveLabel: "Last starts", cardWidth: DataTableCardWidth.Full,
    cell: ({ startingDueAt, lastStart, lastStartByHand }) => startingDueAt === null && lastStart === null && lastStartByHand === null ? "None" : (
      <div className={styles.cell}>
        {startingDueAt === null ? null : <span>{requestedText(startingDueAt)}</span>}
        {lastStart === null ? null : <><span>{startedText(lastStart.dueAt)}</span>{instance(lastStart.processInstanceId)}</>}
        {lastStartByHand === null ? null : (
          <>
            <span>{byHandText(lastStartByHand)}</span>
            {lastStartByHand.state === "started" ? instance(lastStartByHand.processInstanceId) : null}
          </>
        )}
      </div>
    ),
  }, {
    id: "action", header: "Action", responsiveLabel: "Action",
    cell: (timer) => {
      if (timer.engineLacks === TimerStartEngineLack.LaterVersion || timer.engineLacks !== null && timer.state !== TimerStartState.Active) return untilDeployedText;
      switch (timer.state) {
        case TimerStartState.Active:
          return <Button aria-label={`Hold timer of ${timerName(timer)}`} variant={ButtonVariant.Secondary} isDisabled={busy} onPress={() => { ask(timer, TimerStartWish.Held); }}>Hold timer</Button>;
        case TimerStartState.Held:
          return timer.pending
            ? "Can be released once the engine has confirmed that it is held"
            : <Button aria-label={`Release timer of ${timerName(timer)}`} isDisabled={busy} onPress={() => { ask(timer, TimerStartWish.Active); }}>Release timer</Button>;
        case TimerStartState.Finished:
        case TimerStartState.Replaced:
        case TimerStartState.Stopped:
          return "None";
      }
    },
  }];
}

function TimerDetails({ timer }: Readonly<{ timer: PublicTimerStart }>) {
  return (
    <div className={styles.cell}>
      <p>Dates: {scheduleText(timer.schedule)}</p>
      <p>The state is of {zonedDate(timer.setBy.at)}.</p>
      {timer.notMade.length === 0 ? <p>No date without an instance is counted. Dates during a hold are not counted.</p> : timer.notMade.map((entry) => (
        <p key={`${entry.reason} ${entry.refusal ?? ""}`}>{notMadeText(entry)} {doneText(entry) ?? "Nobody has marked this as done"}.</p>
      ))}
    </div>
  );
}
