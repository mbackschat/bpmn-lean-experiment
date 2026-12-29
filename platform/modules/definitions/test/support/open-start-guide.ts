/** The commands with which the server's README leads an operator from a start to its Workflow, as they stand there. */
import { readFile } from "node:fs/promises";

const readme = await readFile(new URL("../../../../apps/server/README.md", import.meta.url), "utf8");
const [, section] = /^## A start whose outcome stays unknown\n(.*?)^## /msu.exec(readme) ?? [];

function block(language: string): string {
  const text = new RegExp(`^\`\`\`${language}\\n(.*?)^\`\`\``, "msu").exec(section ?? "")?.[1];
  if (text === undefined) throw new Error(`the section has no ${language} block`);
  return text;
}

/** The shell command for this start. */
export const instanceIdCommand = (processId: string, version: number, startId: string): string =>
  block("sh").replace("'PROCESS' 'VERSION' 'START ID'", () => `'${processId}' '${version}' '${startId}'`);

export const workflowIdQuery = (processInstanceId: string): string => block("sql").replace("INSTANCE ID", processInstanceId);

/** The query as the README says to change it for the file of a local server. */
export const localWorkflowIdQuery = (processInstanceId: string): string =>
  workflowIdQuery(processInstanceId).replace("bpmn_platform.", "").replaceAll(/convert_(?:from|to)\(([^,()]+), 'UTF8'\)/gu, "$1");
