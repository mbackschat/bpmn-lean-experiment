import { readFile } from "node:fs/promises";

const guide = new URL("../docs/BACKUP-AND-RESTORE-GUIDE.md", import.meta.url);

/** The blocks of shell commands that `file` prints under `heading`, down to the next heading, each exactly as a reader copies it. */
export async function printedBlocks(file: URL, heading: string): Promise<readonly string[]> {
  const lines = (await readFile(file, "utf8")).split("\n");
  const from = lines.findIndex((line) => /^#{2,4} /u.test(line) && line.replace(/^#+ /u, "") === heading);
  if (from === -1) throw new Error(`${file.pathname} has no heading "${heading}"`);
  const blocks: string[][] = [];
  let isCode = false;
  for (const line of lines.slice(from + 1)) {
    if (isCode && line === "```") isCode = false;
    else if (isCode) blocks.at(-1)!.push(line);
    else if (line === "```sh") {
      isCode = true;
      blocks.push([]);
    } else if (/^#{1,4} /u.test(line)) break;
  }
  if (blocks.length === 0) throw new Error(`${file.pathname} prints no command under "${heading}"`);
  return blocks.map((block) => block.join("\n"));
}

/** All shell commands that the backup and restore guide prints under `heading`. */
export async function backupGuideCommands(heading: string): Promise<string> {
  return (await printedBlocks(guide, heading)).join("\n");
}
