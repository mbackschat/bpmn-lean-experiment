import { maximumCountedHistories, maximumHistoryDays, maximumNamedDeletionVersions } from "@bpmn-lean/platform-contracts";
import type { HistoryDeletionWish, PublicHistoryDeletion, PublicHistoryDeletionChange, PublicHistoryDeletionCount } from "@bpmn-lean/platform-contracts";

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
export function countTexts({ due, dueSoon, notUnderstood, notRead, notWhole }: PublicHistoryDeletionCount, isOn: boolean): readonly string[] {
  const named = new Intl.ListFormat("en").format(notUnderstood.versions.map(({ processId, version }) => `${processId} version ${version.toLocaleString("en")}`));
  return [
    due === 0 ? "No ended instance is past its days."
      : `${instances(due)} ${is(due)} past ${its(due)} days.${isOn ? "" : ` Deletion is off, so ${due === 1 ? "it stays" : "they stay"}. In CIB Seven’s Tomcat and WildFly packages a nightly run would have deleted ${due === 1 ? "it" : "them"}, except where a default set here counts.`}`,
    ...dueSoon === 0 ? [] : [`${dueSoon === 1 ? "1 more is" : `${many(dueSoon)} more are`} past ${its(dueSoon)} days within 30 days.`],
    ...notUnderstood.instances === 0 ? [] : [
      `${instances(notUnderstood.instances)} ${stay(notUnderstood.instances)} because the days of ${its(notUnderstood.instances)} version were not understood${named === "" ? "" : `: ${named}`}${notUnderstood.versions.length === maximumNamedDeletionVersions ? ", and there may be more such versions" : ""}. Deploy the model anew with a number of days. That counts for the instances of the new version, and those of the old one stay.`,
    ],
    ...notRead === 0 ? [] : [`${instances(notRead)} ${stay(notRead)} because the platform has not read the file of ${its(notRead)} version for its days, or cannot read it. A recovery Worker reads such files. If this number stays, its log says why.`],
    ...notWhole === 0 ? [] : [`${instances(notWhole)} ${stay(notWhole)} because ${its(notWhole)} history is not read whole, so the platform does not know when ${notWhole === 1 ? "it" : "they"} ended. Those that ended a moment ago are among them.`],
  ];
}

/** When the numbers were counted, and what that leaves open. `settingRevision` is the number of the last change, 0 for none. */
export function countedText({ countedAt, revision }: PublicHistoryDeletionCount, settingRevision: number, nowEpochMs: number): string {
  const late = nowEpochMs - Date.parse(countedAt) > lateAfterMs;
  return `Counted at ${moment(countedAt)}.${revision === settingRevision ? "" : " The setting has changed since, and the numbers follow within a minute."} ${late
    ? "That should happen every ten minutes. Check that a recovery Worker of the platform is running and reaches the database."
    : "They are counted anew about every ten minutes."}`;
}

/** What is asked before more is deleted than before, and what people lose by it for good. */
export function deletionQuestion({ defaultDays }: HistoryDeletionWish, counted: PublicHistoryDeletionCount | null): Readonly<{ title: string; consequences: readonly string[] }> {
  const without = defaultDays === null ? "Instances whose model names no days stay." : defaultDays === 0
    ? "An instance whose model names no days goes as soon as it has ended." : `An instance whose model names no days goes ${daysText(defaultDays)} after its end.`;
  return {
    title: "Delete ended instances from tomorrow on?",
    consequences: [
      `In 24 hours the platform begins to delete each ended instance that is past the days that its model names. ${without}`,
      counted === null ? "How many instances that are is not counted yet."
        : `By the last count, at ${moment(counted.countedAt)}, ${instances(counted.due)} would go then, and ${many(counted.dueSoon)} more within 30 days.${counted.due === maximumCountedHistories ? " The platform counts no further, so it can be far more." : ""}`,
      "A deleted instance is gone for good. Nobody can find, open, export or count it any more, and nobody can learn who did what in it. Only a backup from before brings it back, together with everything else of that time.",
      "Until the 24 hours are over, and at any time after, every member of the operations group can turn deletion off at once. What is deleted by then stays deleted.",
    ],
  };
}

/** Whether `next` lets instances go that stay by `before`. Only then the platform waits 24 hours and a person is asked. */
export function letsMoreGo(before: HistoryDeletionWish, next: HistoryDeletionWish): boolean {
  return next.isOn && (!before.isOn || (next.defaultDays !== null && (before.defaultDays === null || next.defaultDays < before.defaultDays)));
}

/** The default that a person typed, `null` for an empty field and `undefined` for what is no number of days. */
export function typedDays(typed: string): number | null | undefined {
  const text = typed.trim();
  if (text === "") return null;
  return /^[0-9]{1,10}$/u.test(text) && Number(text) <= maximumHistoryDays ? Number(text) : undefined;
}

/** The count comes every ten minutes, and a Worker that is started anew may take a while. */
const lateAfterMs = 1_800_000;

const moment = (at: string): string => momentText(new Date(at));
const daysText = (days: number): string => days === 1 ? "1 day" : `${days.toLocaleString("en")} days`;
const many = (count: number): string => count === maximumCountedHistories ? `${count.toLocaleString("en")} or more` : count.toLocaleString("en");
const instances = (count: number): string => count === 1 ? "1 ended instance" : `${many(count)} ended instances`;
const is = (count: number): string => count === 1 ? "is" : "are";
const its = (count: number): string => count === 1 ? "its" : "their";
const stay = (count: number): string => count === 1 ? "stays" : "stay";
