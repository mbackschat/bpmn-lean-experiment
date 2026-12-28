/** What an answer of a current list would hold too much of, and the most it may hold. */
export type ListCeiling = Readonly<{ counted: "openInstances" | "entries"; limit: number }>;

/** Who set the limit: a version whose number nobody can change, or an installation that configures it. */
export type ListCeilingOwner = "version" | "installation";

const countedNames: Readonly<Record<ListCeiling["counted"], string>> = { openInstances: "Process instances", entries: "entries" };

/** The words for a person who gets no list because of `ceiling`, so that nobody takes it for an engine that is down. */
export function listCeilingMessage({ counted, limit }: ListCeiling, owner: ListCeilingOwner): string {
  return `More than ${limit.toLocaleString("en-US")} ${countedNames[counted]} are open, which is more than this list can hold. ` +
    `This is a limit of this ${owner}, not a failure. The list comes back once there are fewer.`;
}
