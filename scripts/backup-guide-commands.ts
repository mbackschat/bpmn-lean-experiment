import { readFile } from "node:fs/promises";

const guide = new URL("../docs/BACKUP-AND-RESTORE-GUIDE.md", import.meta.url);

/** The shell commands that the backup and restore guide prints under `heading`, down to the next heading, exactly as a reader copies them. */
export async function backupGuideCommands(heading: string): Promise<string> {
  const lines = (await readFile(guide, "utf8")).split("\n");
  const from = lines.findIndex((line) => /^#{2,4} /u.test(line) && line.replace(/^#+ /u, "") === heading);
  if (from === -1) throw new Error(`the backup guide has no heading "${heading}"`);
  const commands: string[] = [];
  let isCode = false;
  for (const line of lines.slice(from + 1)) {
    if (isCode && line === "```") isCode = false;
    else if (isCode) commands.push(line);
    else if (line === "```sh") isCode = true;
    else if (/^#{1,4} /u.test(line)) break;
  }
  if (commands.length === 0) throw new Error(`the backup guide prints no command under "${heading}"`);
  return commands.join("\n");
}
