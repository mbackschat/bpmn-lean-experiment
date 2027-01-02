import assert from "node:assert/strict";
import { readdirSync, readFileSync } from "node:fs";
import { join } from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

/** The collection of decision records and its index (`docs/adr/README.md` says what a record holds). */
const folder = fileURLToPath(new URL("../docs/adr/", import.meta.url));

const head = ["Status", "Date", "Decided by", "In force at"] as const;
const sections = ["Context", "Decision", "Alternatives not taken", "Consequences"] as const;
const statusForm = /^(?:Accepted|Superseded by \[(\d{4})\]\((\d{4}-[a-z0-9-]+\.md)\))$/u;
const nameForm = /^(\d{4})-[a-z0-9]+(?:-[a-z0-9]+)*\.md$/u;

/** What is wrong with the collection `files`, by name without the index, beside its `index`. */
function findings(files: Readonly<Record<string, string>>, index: string): ReadonlyArray<string> {
  const found: string[] = [];
  const names = Object.keys(files).sort();
  const rows: string[] = [];
  names.forEach((name, place) => {
    const text = files[name] ?? "";
    const number = nameForm.exec(name)?.[1];
    if (number === undefined) { found.push(`${name}: the name is not 0000-short-title.md`); return; }
    if (Number(number) !== place + 1) found.push(`${name}: the numbers have a gap or one twice, ${String(place + 1).padStart(4, "0")} was expected`);
    const title = /^# (\d{4}) (.+)$/mu.exec(text);
    if (title?.[1] !== number) found.push(`${name}: the title does not begin with "# ${number} "`);
    const value = (key: string): string | undefined => new RegExp(`^- \\*\\*${key}:\\*\\* (.+)$`, "mu").exec(text)?.[1];
    for (const key of head) if (value(key) === undefined) found.push(`${name}: "${key}" is missing`);
    if (!/^\d{4}-\d{2}-\d{2}$/u.test(value("Date") ?? "")) found.push(`${name}: the date is not YYYY-MM-DD`);
    if (!/^(?:Owner|Root)\b/u.test(value("Decided by") ?? "")) found.push(`${name}: "Decided by" begins with neither Owner nor Root`);
    const headings = [...text.matchAll(/^## (.+)$/gmu)].map((match) => match[1]);
    if (headings.join("|") !== sections.join("|")) found.push(`${name}: the sections are not ${sections.join(", ")}`);
    sections.forEach((section) => {
      const body = text.split(`\n## ${section}\n`)[1]?.split("\n## ")[0]?.trim();
      if (body === "") found.push(`${name}: "${section}" is empty`);
    });
    const status = value("Status") ?? "", next = statusForm.exec(status);
    if (next === null) found.push(`${name}: the status is neither Accepted nor "Superseded by [0000](file)"`);
    else if (next[2] !== undefined) {
      if (files[next[2]] === undefined || !next[2].startsWith(`${next[1] ?? ""}-`) || Number(next[1]) <= Number(number)) found.push(`${name}: what supersedes it is not a later record`);
      else if (!(files[next[2]] ?? "").includes(`(${name})`)) found.push(`${next[2]}: does not link ${name}, which it supersedes`);
    }
    rows.push(`| [${number}](${name}) | ${title?.[2] ?? ""} | ${status} |`);
  });
  const listed = index.split("\n").filter((line) => /^\| \[\d{4}\]/u.test(line));
  for (const row of rows) if (!listed.includes(row)) found.push(`the index lacks the row ${row}`);
  for (const row of listed) if (!rows.includes(row)) found.push(`the index has a row that fits no record: ${row}`);
  return found;
}

const record = (number: string, more: Readonly<{ status?: string; text?: string }> = {}): string =>
  `# ${number} A choice\n\n- **Status:** ${more.status ?? "Accepted"}\n- **Date:** 2027-01-02\n- **Decided by:** Owner\n- **In force at:** the code\n\n` +
  `## Context\n\nWhy.\n\n## Decision\n\nThis.\n\n## Alternatives not taken\n\nThat.\n\n## Consequences\n\n${more.text ?? "So."}\n`;
const row = (number: string, status = "Accepted"): string => `| [${number}](${number}-a.md) | A choice | ${status} |`;

test("every decision record is whole, and the index names each once with its title and status", () => {
  const names = readdirSync(folder).filter((name) => name !== "README.md");
  assert.ok(names.length > 0);
  const files = Object.fromEntries(names.map((name) => [name, readFileSync(join(folder, name), "utf8")]));
  assert.deepEqual(findings(files, readFileSync(join(folder, "README.md"), "utf8")), []);
});

test("a superseded record names the later one, which links back", () => {
  const status = "Superseded by [0002](0002-a.md)", index = `${row("0001", status)}\n${row("0002")}`;
  assert.deepEqual(findings({ "0001-a.md": record("0001", { status }), "0002-a.md": record("0002", { text: "Replaces [0001](0001-a.md)." }) }, index), []);
  assert.deepEqual(findings({ "0001-a.md": record("0001", { status }), "0002-a.md": record("0002") }, index), ["0002-a.md: does not link 0001-a.md, which it supersedes"]);
  assert.deepEqual(findings({ "0001-a.md": record("0001", { status }) }, row("0001", status)), ["0001-a.md: what supersedes it is not a later record"]);
});

test("a gap, a missing part and a stale index are each reported", () => {
  assert.deepEqual(findings({ "0002-a.md": record("0002") }, row("0002")), ["0002-a.md: the numbers have a gap or one twice, 0001 was expected"]);
  assert.deepEqual(findings({ "0001-a.md": record("0001").replace("## Alternatives not taken\n\nThat.\n\n", "") }, row("0001")), ["0001-a.md: the sections are not Context, Decision, Alternatives not taken, Consequences"]);
  assert.deepEqual(findings({ "0001-a.md": record("0001").replace("That.", "") }, row("0001")), ['0001-a.md: "Alternatives not taken" is empty']);
  assert.deepEqual(findings({ "0001-a.md": record("0001").replace("Owner", "Somebody") }, row("0001")), ['0001-a.md: "Decided by" begins with neither Owner nor Root']);
  assert.deepEqual(findings({ "0001-a.md": record("0001") }, ""), [`the index lacks the row ${row("0001")}`]);
  assert.deepEqual(findings({ "0001-a.md": record("0001") }, `${row("0001")}\n${row("0002")}`), [`the index has a row that fits no record: ${row("0002")}`]);
});
