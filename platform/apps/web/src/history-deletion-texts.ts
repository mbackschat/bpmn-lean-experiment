import { deletionNoteDays, deletionSoonDays, letsMoreGo, maximumCountedHistories, maximumHistoryDays, maximumNamedDeletionVersions } from "@bpmn-lean/platform-contracts";
import type { HistoryDeletionWish, PublicHistoryDeletion, PublicHistoryDeletionChange, PublicHistoryDeletionCount, PublicStayingInstances } from "@bpmn-lean/platform-contracts";

import { momentText } from "./moment-text.ts";

export type HistoryDeletionSetting = NonNullable<PublicHistoryDeletion["deletion"]>;

/** The wish that the setting is now, which without any change is off and has no default. */
export function wishNow({ changes: [last] }: Pick<HistoryDeletionSetting, "changes">): HistoryDeletionWish {
  return last === undefined ? { isOn: false, defaultDays: null } : { isOn: last.isOn, defaultDays: last.defaultDays };
}

export function stateText({ changes: [last] }: Pick<HistoryDeletionSetting, "changes">, nowEpochMs: number): string {
  if (last === undefined || last.deletesFrom === null) return "Deletion is off. The platform keeps every ended instance, whatever its model says.";
  return Date.parse(last.deletesFrom) > nowEpochMs
    ? `Deletion is on and begins at ${moment(last.deletesFrom)}. Until then nothing is deleted.`
    : "Deletion is on. The platform deletes each ended instance once it is past the days that its model names.";
}

export function defaultText(days: number | null): string {
  return days === null ? "Ended instances whose model names no days stay, because no default is set."
    : days === 0 ? "Ended instances whose model names no days count as past their days as soon as they have ended."
      : `For ended instances whose model names no days the default of ${daysText(days)} counts.`;
}

/** Who made a change of the setting, when, and what it says. */
export function changeText({ actorId, changedAt, isOn, defaultDays }: PublicHistoryDeletionChange): string {
  return `${moment(changedAt)}: ${actorId} set deletion ${isOn ? "on" : "off"}, ${defaultDays === null ? "without a default" : `with a default of ${daysText(defaultDays)}`}.`;
}

/** What the last count says, a sentence for each number that asks for attention. */
export function countTexts({ due, dueSoon, withoutDays, notUnderstood, notRead, notWhole }: PublicHistoryDeletionCount, isOn: boolean): readonly string[] {
  return [
    due === 0 ? "No ended instance is past its days."
      : `${instances(due)} ${is(due)} past ${its(due)} days.${isOn ? "" : ` Deletion is off, so ${due === 1 ? "it stays" : "they stay"}. In CIB Seven’s Tomcat and WildFly packages a nightly run would have deleted ${due === 1 ? "it" : "them"}, except where a default set here counts.`}`,
    ...dueSoon === 0 ? [] : [`${dueSoon === 1 ? "1 more" : `${many(dueSoon)} more`} will be past ${its(dueSoon)} days within ${String(deletionSoonDays)} days.`],
    ...withoutDays === 0 ? [] : [`${instances(withoutDays)} ${stay(withoutDays)} because ${its(withoutDays)} model names no days and no default is set.`],
    ...notUnderstood.instances === 0 ? [] : [
      `${instances(notUnderstood.instances)} ${stay(notUnderstood.instances)} because the days of ${its(notUnderstood.instances)} version were not understood${named(notUnderstood)}. Deploy the model anew with a number of days. That counts for the instances of the new version, and those of the old one stay.`,
    ],
    ...notRead.instances === 0 ? [] : [
      `${instances(notRead.instances)} ${stay(notRead.instances)} because the platform has not read the file of ${its(notRead.instances)} version for its days, or cannot read it${named(notRead)}. A recovery Worker reads such files by itself, at the latest within about a day. If a version stays here, open its page, which says whether its files can be read. If a version has no page, it is lost, and the backup guide says how to bring it back.`,
    ],
    ...notWhole === 0 ? [] : [`${instances(notWhole)} ${stay(notWhole)} because ${its(notWhole)} history is not read whole, so the platform does not know when ${notWhole === 1 ? "it" : "they"} ended. Those that ended a moment ago are among them. If this number stays, a history is damaged, or was not read to its end. The backup guide says what to do, under “If a stored history is damaged”.`],
  ];
}

/** When the numbers were counted, and what that leaves open. `settingRevision` is the number of the last change, 0 for none. */
export function countedText({ countedAt, revision }: PublicHistoryDeletionCount, settingRevision: number, nowEpochMs: number): string {
  const late = nowEpochMs - Date.parse(countedAt) > lateAfterMs;
  return `Counted at ${moment(countedAt)}.${revision === settingRevision ? "" : " The setting has changed since. The numbers follow, mostly within a minute."} ${late
    ? "That should happen every ten minutes. Check that a recovery Worker of the platform is running and reaches the database."
    : "They are counted anew about every ten minutes."}`;
}

/** What is asked before more is deleted than before, and what people lose by it for good. */
export function deletionQuestion({ defaultDays }: HistoryDeletionWish, { changes, counted }: Pick<HistoryDeletionSetting, "changes" | "counted">): Readonly<{ title: string; consequences: readonly string[] }> {
  // The count knows the default of its own time alone. One that no change tells any more is long past.
  const countedFor = counted === null ? undefined : counted.revision === 0 ? null : changes.find(({ revision }) => revision === counted.revision)?.defaultDays;
  // Without a default only fewer go than with any.
  const isMore = countedFor === undefined ? defaultDays !== null : letsMoreGo({ isOn: true, defaultDays: countedFor }, { isOn: true, defaultDays });
  const without = defaultDays === null ? "Instances whose model names no days stay." : defaultDays === 0
    ? "An instance whose model names no days goes as soon as it has ended." : `An instance whose model names no days goes ${daysText(defaultDays)} after its end.`;
  return {
    title: "Delete ended instances from tomorrow on?",
    consequences: [
      `In 24 hours the platform begins to delete each ended instance that is past the days that its model names. ${without}`,
      counted === null ? "How many instances that are is not counted yet."
        : `By the last count, at ${moment(counted.countedAt)}, ${instances(counted.due)} would go then, and ${many(counted.dueSoon)} more within ${String(deletionSoonDays)} days.${counted.due === maximumCountedHistories ? " The platform counts no further, so it can be far more." : ""}${countedFor === defaultDays ? ""
          : ` These numbers were counted ${countedFor === null ? "without a default" : countedFor === undefined ? "for an earlier default" : `for a default of ${daysText(countedFor)}`}, so with yours it ${isMore ? "can be far more" : "can be fewer"}. To see the numbers for yours first, save it while deletion is off and wait for the next count.`}`,
      "A deleted instance is gone for good. Nobody can find, open, export or count it any more, and nobody can learn who did what in it. Only a backup from before brings it back, together with everything else of that time.",
      `For ${String(deletionNoteDays)} days a start that is repeated with the ID of a deleted instance is refused. After that the same ID begins a second instance, so a program that repeats starts must use a new ID by then.`,
      "Until the 24 hours are over, and at any time after, every member of the operations group can turn deletion off at once. What is deleted by then stays deleted.",
    ],
  };
}

/** The default that a person typed, `null` for an empty field and `undefined` for what is no number of days. */
export function typedDays(typed: string): number | null | undefined {
  const text = typed.trim();
  if (text === "") return null;
  return /^[0-9]{1,10}$/u.test(text) && Number(text) <= maximumHistoryDays ? Number(text) : undefined;
}

/** The count comes every ten minutes, and a Worker that is started anew may take a while. */
const lateAfterMs = 1_800_000;

/** The versions by name, which may be none where each name is damaged. */
function named({ versions }: PublicStayingInstances): string {
  const names = new Intl.ListFormat("en").format(versions.map(({ processId, version }) => `${processId} version ${version.toLocaleString("en")}`));
  return `${names === "" ? "" : `: ${names}`}${versions.length === maximumNamedDeletionVersions ? ", and there may be more such versions" : ""}`;
}

const moment = (at: string): string => momentText(new Date(at));
const daysText = (days: number): string => days === 1 ? "1 day" : `${days.toLocaleString("en")} days`;
const many = (count: number): string => count === maximumCountedHistories ? `${count.toLocaleString("en")} or more` : count.toLocaleString("en");
const instances = (count: number): string => count === 1 ? "1 ended instance" : `${many(count)} ended instances`;
const is = (count: number): string => count === 1 ? "is" : "are";
const its = (count: number): string => count === 1 ? "its" : "their";
const stay = (count: number): string => count === 1 ? "stays" : "stay";
