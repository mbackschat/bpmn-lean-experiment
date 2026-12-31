import { readFile } from "node:fs/promises";

export const guide = new URL("../docs/BACKUP-AND-RESTORE-GUIDE.md", import.meta.url);

export type PrintedBlock = Readonly<{ heading: string; language: string; text: string }>;

/** Every block of code that `file` prints, with the heading it stands under, each exactly as a reader copies it. */
export async function everyPrintedBlock(file: URL): Promise<readonly PrintedBlock[]> {
  const blocks: { heading: string; language: string; lines: string[] }[] = [];
  let heading = "";
  let fence: string | null = null;
  for (const line of (await readFile(file, "utf8")).split("\n")) {
    const [, indent, language] = /^(\s*)```(.*)$/u.exec(line) ?? [];
    if (fence !== null) {
      if (line === fence) fence = null;
      else blocks.at(-1)!.lines.push(line);
    } else if (language !== undefined) {
      fence = `${indent!}\`\`\``;
      blocks.push({ heading, language, lines: [] });
    } else heading = /^#{1,4} (.*)$/u.exec(line)?.[1] ?? heading;
  }
  if (fence !== null) throw new Error(`${file.pathname} has a block without an end under "${heading}"`);
  return blocks.map(({ lines, ...block }) => ({ ...block, text: lines.join("\n") }));
}

/** The blocks in `language` that `file` prints under `heading`, down to the next heading. */
export async function printedBlocks(file: URL, heading: string, language = "sh"): Promise<readonly string[]> {
  if (!(await readFile(file, "utf8")).split("\n").some((line) => /^#{2,4} /u.test(line) && line.replace(/^#+ /u, "") === heading)) {
    throw new Error(`${file.pathname} has no heading "${heading}"`);
  }
  const blocks = (await everyPrintedBlock(file)).filter((block) => block.heading === heading && block.language === language);
  if (blocks.length === 0) throw new Error(`${file.pathname} prints no command under "${heading}"`);
  return blocks.map(({ text }) => text);
}

/** All shell commands that the backup and restore guide prints under `heading`. */
export async function backupGuideCommands(heading: string): Promise<string> {
  return (await printedBlocks(guide, heading)).join("\n");
}
