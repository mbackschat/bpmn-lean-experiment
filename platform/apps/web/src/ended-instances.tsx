import type { DefinitionNoticesResponse, VersionHistoryDays } from "@bpmn-lean/platform-contracts";
import type { ReactNode } from "react";

/** What came of asking for a version's answer, `null` until there is one. */
export type EndedInstancesProps = Readonly<{
  reading: Readonly<{ answer: Pick<DefinitionNoticesResponse, "historyDays"> & Partial<Pick<DefinitionNoticesResponse, "notices">> } | { error: string }> | null;
}>;

/**
 * What becomes of a version's ended instances, in one line that is there from the beginning, so that no panel below it moves. Of the reasons
 * why they stay, each has its own words: a model without days is the only one that an operator's default will reach.
 */
export function EndedInstances({ reading }: EndedInstancesProps) {
  return <p><strong>Ended instances:</strong> {reading === null ? "reading what the model says of them." : textOf(reading)}</p>;
}

function textOf(reading: NonNullable<EndedInstancesProps["reading"]>): ReactNode {
  if ("error" in reading) return "what the model says of them could not be read.";
  const { historyDays, notices } = reading.answer;
  return daysText(historyDays, notices === null);
}

function daysText(historyDays: VersionHistoryDays, isUnreadable: boolean): ReactNode {
  switch (historyDays.kind) {
    case "days":
      // Somebody may take 0 for "no limit", which it is the opposite of.
      return historyDays.days === 0 ? <>the model wants each deleted as soon as it has ended. {nothingDeleted}</>
        : <>the model keeps each for {historyDays.days.toLocaleString("en-US")} {historyDays.days === 1 ? "day" : "days"}. {nothingDeleted}</>;
    case "none":
      return <>the model names no days for them. {nothingDeleted}</>;
    case "notUnderstood":
      return historyDays.text.trim() === "" ? "they stay for good, since the model gives an empty value, which is no number of days."
        : <>they stay for good, since <code>{historyDays.text}</code> is no number of days.</>;
    case "notRead":
      return isUnreadable ? "they stay for now, since the engine cannot read this version's files as it is set up now."
        : "they stay for now, since nobody has read yet how many days the model keeps them.";
  }
}

const nothingDeleted = "This platform deletes none yet.";
