import { useCallback, useEffect, useRef, useState } from "react";

import { TimerStartEngineLack, TimerStartState, TimerStartWish, openNotMade } from "@bpmn-lean/platform-contracts";
import type { PublicTimerStart, PublicTimerStartNotMade, TimerStartListResponse } from "@bpmn-lean/platform-contracts";
import { Button, ButtonVariant, ConfirmationDialog, DataTable, DataTableCardWidth, DataTableResponsiveMode } from "@bpmn-lean/platform-ui-kit";
import type { DataTableColumn } from "@bpmn-lean/platform-ui-kit";
import type { ReactNode, RefObject } from "react";

import { LatestRequest } from "./latest-request.ts";
import { changeNotice, inShownOrder, noticeOfReading } from "./timer-start-notices.ts";
import type { TimerChange, TimerNotice } from "./timer-start-notices.ts";
import {
  ageText, byHandText, changeQuestion, doneActionName, doneText, nextText, notMadeText, requestedText, scheduleText, sinceText, sourceText, startedText, stateText, timerName, untilDeployedText,
} from "./timer-start-texts.ts";
import { failedChangeText, failureSentence } from "./timer-starts-api.ts";
import type { TimerStartsApi } from "./timer-starts-api.ts";
import { UnnamedEntries } from "./unnamed-entries.tsx";
import { useListClicks } from "./use-spent-press.ts";
import type { ListEntry } from "./use-spent-press.ts";
import styles from "./timer-starts-panel.module.css";

export type TimerStartsPanelProps = Readonly<{ api: TimerStartsApi; openInstance?: (processInstanceId: string) => void }>;

/** How often the page reads the timers by itself while the engine has not confirmed one of them. */
const readAgainMs = 20_000;

/** `nowMs` is when the list was read, against which it tells how old a state is: a page that did not ask since knows no later one. */
type ReadTimers = Readonly<{ list: TimerStartListResponse; nowMs: number }>;

type Outcome = Readonly<{ notice: TimerNotice; change: TimerChange | null }>;

const outcome = (tone: TimerNotice["tone"], message: string): Outcome => ({ notice: { tone, message }, change: null });

/**
 * Reads the timers when the page opens and after everything done on it, and by itself for as long as the engine has not confirmed one of
 * them. What somebody did is told with the focus on it; a reading by itself takes neither the focus nor an open question away.
 */
export function TimerStartsPanel({ api, openInstance }: TimerStartsPanelProps) {
  const [read, setRead] = useState<ReadTimers | null>(null);
  const [notice, setNotice] = useState<TimerNotice | null>(null);
  const [unread, setUnread] = useState<string | null>(null);
  const [busy, setBusy] = useState(true);
  const requests = useRef(new LatestRequest());
  const pendingChange = useRef<TimerChange | null>(null);
  const told = useRef<HTMLParagraphElement>(null);
  const owesFocus = useRef(false);

  const act = useCallback(async (work: () => Promise<Outcome | null>): Promise<void> => {
    const generation = requests.current.begin();
    setBusy(true);
    setNotice(null);
    pendingChange.current = null;
    let done: Outcome | null;
    try {
      done = await work();
    } catch (cause: unknown) {
      done = outcome("error", failedChangeText(cause));
    }
    let next = done?.notice ?? null;
    try {
      const list = await api.list();
      if (!requests.current.isCurrent(generation)) return;
      setRead({ list, nowMs: Date.now() });
      pendingChange.current = done?.change?.timer.pending === true ? done.change : null;
    } catch (cause: unknown) {
      if (!requests.current.isCurrent(generation)) return;
      next = { tone: "error", message: `${next === null ? "" : `${next.message} `}The timers could not be read: ${failureSentence(cause)}` };
    }
    setUnread(null);
    owesFocus.current = next !== null;
    setNotice(next);
    setBusy(false);
  }, [api]);

  // Only once the notice stands on the page: a frame asked for beside the change can come before it.
  useEffect(() => {
    if (notice === null || !owesFocus.current) return;
    owesFocus.current = false;
    told.current?.focus();
  }, [notice]);

  useEffect(() => {
    void act(async () => null);
    return () => { requests.current.invalidate(); };
  }, [act]);

  const isWaiting = !busy && read !== null && read.list.timerStarts.some(({ pending }) => pending);
  useEffect(() => {
    if (!isWaiting) return;
    let isReading = false;
    const readAgain = async (): Promise<void> => {
      if (isReading || document.visibilityState !== "visible") return;
      isReading = true;
      const generation = requests.current.begin();
      try {
        const list = await api.list();
        if (!requests.current.isCurrent(generation)) return;
        setRead((shown) => ({ list: { ...list, timerStarts: inShownOrder(shown?.list.timerStarts ?? [], list.timerStarts) }, nowMs: Date.now() }));
        setUnread(null);
        const change = pendingChange.current;
        if (change === null) return;
        const later = noticeOfReading(change, list);
        setNotice((shown) => shown?.message === later.message ? shown : later);
        if (!list.timerStarts.some((timer) => timer.pending && timerName(timer) === timerName(change.timer))) pendingChange.current = null;
      } catch (cause: unknown) {
        if (requests.current.isCurrent(generation)) setUnread(failureSentence(cause));
      } finally {
        isReading = false;
      }
    };
    const timer = setInterval(() => { void readAgain(); }, readAgainMs);
    return () => { clearInterval(timer); };
  }, [api, isWaiting]);

  return (
    <TimerStarts
      busy={busy}
      list={read?.list ?? null}
      notice={notice}
      nowMs={read?.nowMs ?? 0}
      told={told}
      unread={unread}
      {...(openInstance === undefined ? {} : { openInstance })}
      onChange={(timer, wish) => {
        void act(async () => {
          const { timerStart, alsoHeld } = await api.change(timer, { state: wish, revision: timer.revision });
          const change = { timer: timerStart, alsoHeld };
          return { notice: changeNotice(change), change };
        });
      }}
      onDone={(timer, { reason, refusal, count }) => {
        void act(async () => {
          await api.done(timer, { reason, refusal, count });
          return outcome("success", `Marked as done for ${timerName(timer)}. The entry comes back at the next date without an instance.`);
        });
      }}
      onReload={() => { void act(async () => outcome("status", "The timers were read again.")); }}
    />
  );
}

type TimerStartsProps = Readonly<{
  list: TimerStartListResponse | null;
  /** When the list was read. */
  nowMs: number;
  notice: TimerNotice | null;
  told?: RefObject<HTMLParagraphElement | null>;
  /** Why the last reading by itself failed. */
  unread: string | null;
  busy: boolean;
  openInstance?: (processInstanceId: string) => void;
  onChange: (timer: PublicTimerStart, wish: TimerStartWish) => void;
  onDone: (timer: PublicTimerStart, entry: PublicTimerStartNotMade) => void;
  onReload: () => void;
}>;

type MissedDates = Readonly<{ timer: PublicTimerStart; entry: PublicTimerStartNotMade }>;

export function TimerStarts({ list, nowMs, notice, told, unread, busy, openInstance, onChange, onDone, onReload }: TimerStartsProps) {
  const [asked, setAsked] = useState<Readonly<{ timer: PublicTimerStart; wish: TimerStartWish }> | null>(null);
  const timers = list?.timerStarts ?? [];
  const missed = timers.flatMap((timer) => timer.notMade.filter((entry) => openNotMade(entry) > 0).map((entry): MissedDates => ({ timer, entry })));
  const question = asked === null ? null : changeQuestion(asked.timer, asked.wish);
  /* “Mark as done” and, in the timers below the dates, “Ask the engine again” act at once: one list to the rule, from the top. */
  const clicks = useListClicks(list === null ? undefined : JSON.stringify([notice?.message, unread]), [
    ...missed.map(({ timer, entry }): ListEntry => [doneButton(timer, entry)]),
    ...timers.map((timer): ListEntry => [againButton(timer), JSON.stringify([timer.state, timer.pending, timer.engineLacks])]),
  ]);
  return (
    <section className={styles.panel} data-ui="timer-starts" aria-labelledby="timer-starts-heading">
      <div className={styles.heading}>
        <h2 id="timer-starts-heading">Timers</h2>
        <Button variant={ButtonVariant.Secondary} isDisabled={busy} onPress={onReload}>Refresh timers</Button>
      </div>
      <p>These processes start instances by themselves at the dates of a timer. A held timer starts none until somebody releases it.</p>
      {notice === null ? null : <p className={styles[notice.tone]} {...(told === undefined ? {} : { ref: told })} role={notice.tone === "error" ? "alert" : "status"} tabIndex={-1}>{notice.message}</p>}
      {unread === null ? null : <p className={styles.status} role="status">The page could not read the timers again: {unread} It shows them as they were before and goes on trying.</p>}
      {list === null && busy ? <p role="status">Reading the timers…</p> : null}
      <UnnamedEntries count={list?.unnamed} one="timer" many="timers">What the engine was told of it stays, so it may go on starting instances.</UnnamedEntries>
      {list !== null && timers.length === 0 && list.unnamed === undefined ? <p>No deployed process starts by a timer.</p> : null}
      {missed.length === 0 ? null : (
        <section className={styles.section} aria-label="Dates without an instance">
          <h3>Dates without an instance</h3>
          <p>Mark an entry as done once you have looked at it. That starts nothing, and the entry comes back at the next such date.</p>
          <DataTable
            aria-label="Dates without an instance"
            columns={missedColumns(busy, onDone, clicks)}
            responsiveMode={DataTableResponsiveMode.Cards}
            rowId={({ timer, entry }) => `${timerName(timer)} ${entry.reason} ${entry.refusal ?? ""}`}
            rows={missed}
          />
        </section>
      )}
      {timers.length === 0 ? null : (
        <DataTable
          aria-label="Timers"
          columns={timerColumns(nowMs, busy, openInstance, (timer, wish) => { setAsked({ timer, wish }); }, (timer, click) => { if (clicks.takes(click, againButton(timer))) onChange(timer, TimerStartWish.Held); }, (timer) => clicks.told(againButton(timer)))}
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

/** Names the “Mark as done” of a date without an instance among the buttons of the page. */
function doneButton(timer: PublicTimerStart, entry: PublicTimerStartNotMade): string {
  return JSON.stringify(["done", timerName(timer), entry.reason, entry.refusal]);
}

/** Names the “Ask the engine again” of a timer among the buttons of the page. */
function againButton(timer: PublicTimerStart): string {
  return JSON.stringify(["again", timerName(timer)]);
}

function missedColumns(busy: boolean, onDone: TimerStartsProps["onDone"], clicks: ReturnType<typeof useListClicks>): readonly DataTableColumn<MissedDates>[] {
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
    cell: ({ timer, entry }) => {
      const button = doneButton(timer, entry);
      return <>
        <Button aria-label={doneActionName(timer, entry)} variant={ButtonVariant.Secondary} isDisabled={busy} onClick={(click) => { if (clicks.takes(click, button)) onDone(timer, entry); }}>
          Mark as done
        </Button>
        {clicks.told(button)}
      </>;
    },
  }];
}

function timerColumns(
  nowMs: number, busy: boolean, openInstance: TimerStartsProps["openInstance"], ask: (timer: PublicTimerStart, wish: TimerStartWish) => void,
  onHoldAgain: (timer: PublicTimerStart, click: Readonly<{ detail: number; timeStamp: number }>) => void,
  toldOfAgain: (timer: PublicTimerStart) => ReactNode,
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
      const age = ageText(timer, nowMs);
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
    cell: (timer) => nextText(timer, nowMs),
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
            ? (
              <div className={styles.cell}>
                <span>Can be released once the engine has confirmed that it is held</span>
                <Button aria-label={`Ask the engine again to hold the timer of ${timerName(timer)}`} variant={ButtonVariant.Secondary} isDisabled={busy} onClick={(click) => { onHoldAgain(timer, click); }}>
                  Ask the engine again
                </Button>
                {toldOfAgain(timer)}
              </div>
            )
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
  const since = sinceText(timer);
  return (
    <div className={styles.cell}>
      <p>Dates: {scheduleText(timer.schedule)}</p>
      {since === null ? null : <p>{since}.</p>}
      {timer.notMade.length === 0 ? <p>No date without an instance is counted. Dates during a hold are not counted.</p> : timer.notMade.map((entry) => (
        <p key={`${entry.reason} ${entry.refusal ?? ""}`}>{notMadeText(entry)} {doneText(entry) ?? "Nobody has marked this as done"}.</p>
      ))}
    </div>
  );
}
