import { useCallback, useMemo, useRef, useState } from "react";
import type { ReactNode } from "react";

import { maximumCountedHistories } from "@bpmn-lean/platform-contracts";
import type { InstanceReleaseRequest, PublicInstanceRelease, PublicUnknownInstance, PublicUnknownInstances } from "@bpmn-lean/platform-contracts";
import { Button, ButtonVariant, ConfirmationDialog, DataTable, DataTableCardWidth, DataTableResponsiveMode, InlineDisclosure } from "@bpmn-lean/platform-ui-kit";
import type { DataTableColumn } from "@bpmn-lean/platform-ui-kit";

import { useNowAmong } from "./answer-age.ts";
import { InstanceList } from "./history-losses.tsx";
import type { IncidentOperationsApi } from "./incident-operations-api.ts";
import { usePagePart } from "./page-part.ts";
import type { PartView } from "./page-part.ts";
import { releaseOf, submitInstanceRelease } from "./unknown-instance-release.ts";
import type { InstanceReleaseNotice } from "./unknown-instance-release.ts";
import { UnnamedEntries } from "./unnamed-entries.tsx";
import styles from "./unknown-instances.module.css";

const heading = "Instances Temporal does not know";

export type UnknownInstancesView = PartView<PublicUnknownInstances>;

/** Whether the view asks for something to be done. Past releases ask for nothing. */
export function tellsUnknownInstance(view: UnknownInstancesView): boolean {
  return view !== null && view !== "unknown" && view.unknown + view.runningAgain.count > 0;
}

/** Reads the unknown instances beside the incidents: neither reading waits for the other or fails with it. */
export function useUnknownInstances(api: Pick<IncidentOperationsApi, "readUnknownInstances">) {
  return usePagePart(useCallback(async () => await api.readUnknownInstances(), [api]));
}

/** Which of the shown instances a release takes, at the time `now`. */
export type ReleaseChoice = Readonly<{
  now: number;
  isTaken: (processInstanceId: string) => boolean;
  toggle: (processInstanceId: string) => void;
  /** Those that can be released by now and are left out only because the first list did not have them or they could not be released then. */
  late: readonly string[];
  takeInLate: () => void;
}>;

type Choice = "takenIn" | "leftOut" | "late";

/**
 * What is due in the first list with instances is taken until somebody leaves it out. What was shown before its date, and what a later reading
 * brings, is left out until somebody takes it in, so that nothing joins a final release by itself after the operator has looked at the list. A
 * page keeps this outside the section, which a reading that fails takes away.
 */
export function useReleaseChoice(view: UnknownInstancesView): ReleaseChoice {
  const listed = view === null || view === "unknown" ? [] : view.instances;
  const now = useNowAmong(listed.map(({ releasableFrom }) => Date.parse(releasableFrom)));
  const [choices, setChoices] = useState<ReadonlyMap<string, Choice>>(new Map());
  const choiceOf = (id: string): Choice => choices.get(id) ?? "takenIn";
  const ids = (isDue: boolean, choice: Choice): readonly string[] => listed
    .filter(({ instance, releasableFrom }) => Date.parse(releasableFrom) <= now === isDue && choiceOf(instance.processInstanceId) === choice)
    .map(({ instance }) => instance.processInstanceId);
  const choose = (chosen: readonly string[], choice: Choice): void => { setChoices((earlier) => new Map([...earlier, ...chosen.map((id) => [id, choice] as const)])); };
  const added = listed.map(({ instance }) => instance.processInstanceId).filter((id) => !choices.has(id));
  // Set while drawing and not in an effect, so that no drawing at the date, or with a new instance taken in, can come first.
  if (added.length > 0) choose(added, choices.size === 0 ? "takenIn" : "late");
  const early = ids(false, "takenIn");
  if (early.length > 0) choose(early, "late");
  const late = ids(true, "late");
  return {
    now, late,
    isTaken: (id) => choiceOf(id) === "takenIn",
    toggle: (id) => { choose([id], choiceOf(id) === "takenIn" ? "leftOut" : "takenIn"); },
    takeInLate: () => { choose(late, "takenIn"); },
  };
}

export type InstanceReleases = Readonly<{
  notice: InstanceReleaseNotice | null;
  busy: boolean;
  choice: ReleaseChoice;
  release: (request: InstanceReleaseRequest) => void;
  resubmit: () => void;
}>;

/** One release at a time under one ID, until the server tells how it ended; the page is read again before that is told. */
export function useInstanceReleases(api: Pick<IncidentOperationsApi, "releaseInstances">, view: UnknownInstancesView, readPage: () => Promise<unknown>): InstanceReleases {
  const choice = useReleaseChoice(view);
  const sent = useRef<Readonly<{ releaseId: string; request: InstanceReleaseRequest }> | null>(null);
  const [notice, setNotice] = useState<InstanceReleaseNotice | null>(null);
  const [busy, setBusy] = useState(false);
  const sending = useMemo((): Omit<InstanceReleases, "choice"> => {
    const submit = async (repeated: boolean): Promise<void> => {
      if (sent.current === null) return;
      setBusy(true);
      try {
        const { releaseId, request } = sent.current;
        const next = await submitInstanceRelease(api, releaseId, request, repeated);
        await readPage();
        setNotice(next);
      } finally {
        setBusy(false);
      }
    };
    return {
      notice, busy,
      release: (request) => {
        sent.current = { releaseId: crypto.randomUUID(), request };
        void submit(false);
      },
      resubmit: () => { void submit(true); },
    };
  }, [api, busy, notice, readPage]);
  return { ...sending, choice };
}

type UnknownInstancesSectionProps = Readonly<{ view: UnknownInstancesView; releases: InstanceReleases; openInstance?: (processInstanceId: string) => void }>;

/** The instances that Temporal does not know, why that may be, the one operation there is on them, and the releases that took place. */
export function UnknownInstancesSection({ view, releases, openInstance }: UnknownInstancesSectionProps) {
  const { notice, busy, resubmit } = releases;
  if (view === null) return null;
  const told = view === "unknown" ? null : view;
  if (told !== null && !tellsUnknownInstance(told) && told.releases.length + told.unreadableReleases === 0 && notice === null) return null;
  return (
    <section className={styles.unknown} data-ui="unknown-instances" aria-label={heading}>
      <h3>{heading}</h3>
      {told === null ? <p role="status">Whether Temporal knows every instance is not known: the platform could not find out. Reload the page to ask again.</p> : null}
      {told === null || told.runningAgain.count === 0 ? null : (
        <>
          <p role="alert">
            {instances(told.runningAgain.count)} that {told.runningAgain.count === 1 ? "was" : "were"} released ran in Temporal after all when the platform last asked. Their tasks and incidents are not
            shown here. End them in Temporal, or ask who is working on them. The platform asks about once a day, so this can go on for a day after they ended.
          </p>
          <InstanceList title="the released instances that run in Temporal" listed={told.runningAgain} openInstance={openInstance} />
        </>
      )}
      {notice === null ? null : <p className={styles[notice.tone]} role={notice.tone === "error" ? "alert" : "status"}>{notice.message}</p>}
      {notice?.resubmit === true ? <div><Button everyPress isDisabled={busy} onPress={resubmit}>Ask again</Button></div> : null}
      {told === null || told.unknown === 0 ? null : <Unknown view={told} releases={releases} openInstance={openInstance} />}
      {told === null || told.releases.length === 0 ? null : <Releases releases={told.releases} />}
      <UnnamedEntries count={told === null || told.unreadableReleases === 0 ? undefined : told.unreadableReleases} one="of the last releases" many="of the last releases">
        {told?.unreadableReleases === 1 ? "It took place all the same, and its Process instances stay released." : "They took place all the same, and their Process instances stay released."}
      </UnnamedEntries>
    </section>
  );
}

function Unknown({ view, releases, openInstance }: Readonly<{ view: PublicUnknownInstances; releases: InstanceReleases; openInstance: ((processInstanceId: string) => void) | undefined }>) {
  const { population, olderSince, withoutEnd, unknown, tooEarly, instances: listed, unreadable } = view;
  const [asked, setAsked] = useState<readonly PublicUnknownInstance[] | null>(null);
  const { choice } = releases;
  const chosen = listed.filter(({ instance, releasableFrom }) => Date.parse(releasableFrom) <= choice.now && choice.isTaken(instance.processInstanceId));
  const more = unknown - listed.length - unreadable;
  return (
    <>
      <p role="status">
        Temporal did not know {number(unknown)} of the {instances(withoutEnd)} whose end the platform has not read when it was last asked for them.
        Their history and the step metrics of their definition versions may not be available. If Temporal knows an instance again, there is nothing to do: the platform goes on with it.
      </p>
      {population !== "same" ? (
        <p>None of them can be released as long as Temporal does not show the engine of this environment. The section about that engine tells what to check.</p>
      ) : (
        <>
          <p>
            Check first that the platform reaches the right Temporal server and Namespace. If it does, release the instances that are gone for good.
            {tooEarly === 0 ? null : <> {number(tooEarly)} of them {tooEarly === 1 ? "is" : "are"} missing too early: find out first what happened to {tooEarly === 1 ? "it" : "them"}.</>}
          </p>
          <DataTable
            aria-label={heading}
            columns={columnsFor(choice, openInstance)}
            responsiveMode={DataTableResponsiveMode.Cards}
            rowId={({ instance }) => instance.processInstanceId}
            rows={listed}
          />
          {unreadable === 0 ? null : <p role="alert">{number(unreadable)} of them cannot be shown or released here, because what the platform stored of {unreadable === 1 ? "it" : "them"} cannot be read. The log of the platform server names {unreadable === 1 ? "it" : "them"}.</p>}
          {more <= 0 ? null : <p>And {unknown >= maximumCountedHistories ? "at least " : ""}{number(more)} more. They follow here once these are released.</p>}
          {choice.late.length === 0 ? null : (
            <>
              <p role="status">
                {choice.late.length === 1
                  ? "1 Process instance is left out: when this page first showed the list, it was not in it or could not be released yet, and now it can."
                  : `${instances(choice.late.length)} are left out: when this page first showed the list, they were not in it or could not be released yet, and now they can.`}
              </p>
              <div>
                <Button everyPress variant={ButtonVariant.Secondary} onPress={choice.takeInLate}>
                  {choice.late.length === 1 ? "Take in this Process instance" : `Take in these ${instances(choice.late.length)}`}
                </Button>
              </div>
            </>
          )}
          <div>
            <Button isDisabled={releases.busy || releases.notice?.resubmit === true || chosen.length === 0} variant={ButtonVariant.Danger} onPress={() => { setAsked(chosen); }}>
              {chosen.length === 0 ? "Release" : `Release ${instances(chosen.length)}`}
            </Button>
          </div>
        </>
      )}
      <ConfirmationDialog
        cancelLabel="Release nothing"
        confirmLabel={olderSince === null ? "Release for good" : "Temporal was put back on purpose: release for good"}
        isOpen={asked !== null}
        title={`Release ${instances(asked?.length ?? 0)} for good?`}
        onCancel={() => { setAsked(null); }}
        onConfirm={() => {
          setAsked(null);
          if (asked !== null) releases.release(releaseOf(asked, olderSince !== null));
        }}
      >
        <ReleaseWarning asked={asked ?? []} older={olderSince !== null} />
      </ConfirmationDialog>
    </>
  );
}

/** What an operator is told before the release. */
export function ReleaseWarning({ asked, older }: Readonly<{ asked: readonly PublicUnknownInstance[]; older: boolean }>) {
  const early = asked.filter(({ cause }) => cause === "tooEarly").length;
  return (
    <>
      {!older ? null : <p>Temporal shows an older state of the engine than the platform saw. Was Temporal put back on purpose, and does no other copy of it still run? If you are not sure, release nothing.</p>}
      {early === 0 ? null : <p>{number(early)} of them {early === 1 ? "is" : "are"} missing too early: find out first what happened to {early === 1 ? "it" : "them"}.</p>}
      <p>The platform will no longer show them as running. Their open tasks and incidents disappear from the lists. What was read whole of their history stays, marked as incomplete. Nothing is sent to Temporal.</p>
      <p><strong>This cannot be undone. If Temporal knows one of them again later, its tasks will be shown to nobody. If that happens within a month and it still runs, the platform says so here.</strong></p>
      <p>Your name and the time are recorded.</p>
    </>
  );
}

function columnsFor({ now, isTaken, toggle }: ReleaseChoice, openInstance: ((processInstanceId: string) => void) | undefined): readonly DataTableColumn<PublicUnknownInstance>[] {
  return [{
    id: "process", header: "Process", responsiveLabel: "Process",
    cell: ({ instance: { definition: { processId, version } } }) => <><code>{processId}</code> version {version}</>,
  }, {
    id: "instance", header: "Process instance", responsiveLabel: "Process instance", cardWidth: DataTableCardWidth.Full,
    cell: ({ instance: { processInstanceId } }) => openInstance === undefined ? <code>{processInstanceId}</code> : (
      <Button everyPress aria-label={`Open Process instance ${processInstanceId}`} variant={ButtonVariant.Secondary} onPress={() => { openInstance(processInstanceId); }}>{processInstanceId}</Button>
    ),
  }, {
    id: "since", header: "Missing since", responsiveLabel: "Missing since",
    cell: ({ unknownSince }) => <Moment at={unknownSince} />,
  }, {
    id: "cause", header: "What may have happened", responsiveLabel: "What may have happened", cardWidth: DataTableCardWidth.Full,
    cell: causeText,
  }, {
    id: "release", header: "Release", responsiveLabel: "Release",
    cell: ({ instance: { processInstanceId }, releasableFrom }) => {
      if (Date.parse(releasableFrom) > now) return <>Can be released from <Moment at={releasableFrom} /> on.</>;
      const offer = isTaken(processInstanceId) ? "Leave out" : "Take in";
      // Not `everyPress`: the second press of a pair would turn the choice round, before a release that cannot be undone.
      return <Button aria-label={`${offer} Process instance ${processInstanceId}`} variant={ButtonVariant.Secondary} onPress={() => { toggle(processInstanceId); }}>{offer}</Button>;
    },
  }];
}

function causeText({ cause, lastReadAt }: PublicUnknownInstance): ReactNode {
  if (lastReadAt === null) {
    return "When it was last read is not known. It may have ended, somebody may have deleted it, or Temporal was put back from an older backup. Its work may not be finished.";
  }
  switch (cause) {
    case "expected":
      return <>It was last read at <Moment at={lastReadAt} />. Until it was missing, more time passed than Temporal keeps an ended instance, so it probably ended or was deleted while the platform was not reading. How it ended is not known.</>;
    case "tooEarly":
      return <>Missing too early: it was last read at <Moment at={lastReadAt} />, and nothing shows that Temporal deleted it after its retention period. Somebody may have deleted it, or Temporal was put back from an older backup. Its work was probably not finished.</>;
  }
}

function Releases({ releases }: Readonly<{ releases: readonly PublicInstanceRelease[] }>) {
  return (
    <InlineDisclosure title="the last releases">
      <ul>
        {releases.map(({ releaseId, recordedAt, actorId, instances: count, temporalPutBack }) => (
          <li key={releaseId}>
            {instances(count)} released at <Moment at={recordedAt} /> by {actorId}.{temporalPutBack ? " It was confirmed that Temporal had been put back on purpose." : ""}
          </li>
        ))}
      </ul>
    </InlineDisclosure>
  );
}

function number(count: number): string {
  return count >= maximumCountedHistories ? `${maximumCountedHistories.toLocaleString("en")} or more` : count.toLocaleString("en");
}

function instances(count: number): string {
  return count === 1 ? "1 Process instance" : `${number(count)} Process instances`;
}

function Moment({ at }: Readonly<{ at: string }>) {
  return <time dateTime={at}>{new Date(at).toLocaleString()}</time>;
}
