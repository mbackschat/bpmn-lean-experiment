import { readFile } from "node:fs/promises";

export const guide = new URL("../docs/BACKUP-AND-RESTORE-GUIDE.md", import.meta.url);

/** The query that the guide has run before every repair, in the words of PostgreSQL and in those of the files of the local mode. */
export const damagedRecordsQuery = {
  shared: new URL("../deploy/repair/find-damaged-records.sql", import.meta.url),
  local: new URL("../deploy/repair/find-damaged-records.local.sql", import.meta.url),
} as const;

/** The headings whose commands the hosted guide test runs on servers of its own. */
export const headingsRunOnServers: readonly string[] = [
  "What the copy tells of the timers", "A start that was cancelled since the backup", "Taking a backup", "Seeing that nobody is connected",
  "Keeping the database that is there", "The two roles", "Putting the backup back", "Seeing that it is back", "Seeing which versions waited for the engine",
  "Getting the file of a lost version", "The names of the files in the old database", "Temporal in PostgreSQL", "Copying PostgreSQL's files", "Beginning again",
  "Removing what was kept",
];

/** The headings whose commands the walk of the evaluation distribution runs with Compose. */
export const headingsRunWithCompose: readonly string[] = [
  "Taking a backup of both", "What to set first with Compose", "On a new computer, or where the volumes are gone", "Putting back Temporal with Compose",
  "Putting back Product 2's database with Compose", "Seeing that nobody is connected with Compose", "Beginning again with Compose",
  "Seeing that it is back with Compose", "Getting the file of a lost version with Compose", "Starting only the servers with Compose", "Starting with Compose",
  "Copying PostgreSQL's files with Compose", "Removing what was kept with Compose",
];

/** The headings whose statements repair one record of the definitions, which a contract runs on both stores. */
export const headingsOfDefinitionRepairs: readonly string[] = ["Before every repair", "Bringing a waiting version on", "Having a timer read anew", "Taking a planned start away"];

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

/** The statements that the guide prints under `heading` in the words of PostgreSQL, one by one. */
export async function printedStatements(heading: string): Promise<readonly string[]> {
  return (await printedBlocks(guide, heading, "sql"))[0]!.split(/(?<=;)\n+/u);
}

/** A statement of the guide for one damaged record, written for the files of the local mode as the guide's text says below its table; also a statement that stands in another one. */
export function inLocalMode(statement: string): string {
  return statement.replaceAll("bpmn_platform.operate_", "").replaceAll("bpmn_platform.", "")
    .replace(/convert_(?:to|from)\(('[^']*'|[\w.]+), 'UTF8'\)/gu, "$1")
    .replace(/encode\(([\w.]+), ('{1,2})hex\2\)/gu, "lower(hex($1))").replace(/(?:en|de)code\(([\w.]+|'[^']*'|''' \|\| \w+ \|\| '''), ('{1,2})escape\2\)/gu, "$1")
    .replaceAll("current_database()", "(SELECT file FROM pragma_database_list WHERE name = 'main')").replaceAll("REINDEX TABLE ", "REINDEX ").replace(/\bfalse\b/gu, "0").replaceAll("strpos(", "instr(");
}

/** The blocks that `file` prints under `headings` and that stand in none of `scripts`; a block that only sets values is a reader's own. */
export async function blocksMissingFrom(scripts: Iterable<string>, file: URL, headings: readonly string[]): Promise<readonly string[]> {
  const ran = [...scripts];
  return (await everyPrintedBlock(file))
    .filter(({ heading, text }) => headings.includes(heading) && !text.split("\n").every((line) => line.startsWith("export ")))
    .filter(({ text }) => !ran.some((script) => script.includes(text))).map(({ heading, text }) => `${heading}:\n${text}`);
}

/** All shell commands that the backup and restore guide prints under `heading`. */
export async function backupGuideCommands(heading: string): Promise<string> {
  return (await printedBlocks(guide, heading)).join("\n");
}
