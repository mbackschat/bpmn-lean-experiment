/** The commands with which the server's README leads an operator from a start to its Workflow, as they stand there; only the capital words are filled in. */
import { readFile } from "node:fs/promises";

const readme = await readFile(new URL("../../../../apps/server/README.md", import.meta.url), "utf8");
const section = /^## A start whose outcome stays unknown\n(.*?)^## /msu.exec(readme)?.[1] ?? "";
const blocks = [...section.matchAll(/^```(?:sh|sql)\n(.*?)^```/gmsu)].map(([, text]) => text);

function filled(index: number, blank: string, value: string): string {
  const text = blocks[index];
  if (text === undefined || text.split(blank).length !== 2) throw new Error(`block ${String(index)} of the section does not have ${blank} once`);
  return text.replace(blank, () => value);
}

/** The shell command for this start. */
export const instanceIdCommand = (processId: string, version: number, startId: string): string =>
  filled(0, "'PROCESS' 'VERSION' 'START ID'", `'${processId}' '${String(version)}' '${startId}'`);

/** The query for the shared database. */
export const workflowIdQuery = (processInstanceId: string): string => filled(1, "INSTANCE ID", processInstanceId);

/** The query for the file of a local server. */
export const localWorkflowIdQuery = (processInstanceId: string): string => filled(2, "INSTANCE ID", processInstanceId);
