/**
 * The two rules of every block of the backup guide that changes something: without one of its settings it changes nothing, and it
 * writes over nothing that is there. Each block runs as a person pastes it, in a shell that goes on after an error, on folders that
 * stand for the databases and volumes, with stand-ins for the programs of PostgreSQL and Docker. The hosted tests run the same blocks
 * on the real ones, where they succeed.
 */
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { chmod, cp, mkdir, mkdtemp, readdir, readFile, readlink, rm, symlink, writeFile } from "node:fs/promises";
import os from "node:os";
import path from "node:path";
import { after, before, test } from "node:test";

import { everyPrintedBlock, guide, printedBlocks } from "./backup-guide-commands.ts";

/** One program under several names. A database is a file with what it holds, a volume a folder. */
const standIn = `#!/usr/bin/env bash
set -u
fail() { echo "error: $*" >&2; exit 1; }
last() { eval "printf '%s' \\"\\\${$#}\\""; }
here="$STATE/databases"
case "$(basename "$0")" in
date) case "$*" in *T%H*) echo 2026-12-31T102619Z ;; *) echo 20261231_102619 ;; esac ;;
tar) case " $* " in *" --compare "*) ;; *) exec "$REAL_TAR" "$@" ;; esac ;;
pg_dump) # libpq takes an empty name for the user's own database.
  name="$(last "$@")"; name="\${name:-postgres}"
  [ -f "$here/$name" ] || fail "database $name does not exist"
  echo "dump of $name"; cat "$here/$name" ;;
pg_restore)
  file="$(last "$@")"; case "$file" in --*) file=/dev/stdin ;; esac
  dump="$(cat "$file")" || exit 1
  name="$(sed -n '1s/^dump of //p' <<< "$dump")"; [ -n "$name" ] || fail "no archive"
  case " $* " in *" --create "*)
    [ -e "$here/$name" ] && fail "database $name already exists"
    sed 1d <<< "$dump" > "$here/$name" ;;
  esac ;;
psql)
  database=""; sql=""; given=""
  for argument; do case "$argument" in --dbname=*) database="\${argument#*=}" ;; --file=-) given=file ;; --command=*) given=1; sql+="\${argument#*=}"$'\\n' ;; esac; done
  case " $* " in *" --single-transaction "*) [ -n "$given" ] || fail "--single-transaction needs --command or --file" ;; esac
  [ "$given" = 1 ] || sql="$(cat)"
  [ -f "$here/\${database:-postgres}" ] || fail "database $database does not exist"
  case "$sql" in
  *'\\gexec'*) for name in "$TEMPORAL_DATABASE" "$VISIBILITY_DATABASE"; do [ -e "$here/$name" ] && mv "$here/$name" "$here/\${name}_unfinished_$(date)"; done ;;
  *"CREATE ROLE"*)
    roles="$(sed -n 's/^CREATE ROLE \\([^ ]*\\) .*/\\1/p' <<< "$sql")"
    for role in $roles; do [ -e "$STATE/roles/$role" ] && fail "role $role already exists"; done
    for role in $roles; do touch "$STATE/roles/$role"; echo "CREATE ROLE"; done ;;
  *"RENAME TO"*)
    renamings="$(tr -d '"' <<< "$sql" | sed -n 's/^ALTER DATABASE \\([^ ]*\\) RENAME TO \\([^ ]*\\)$/\\1 \\2/p')"
    while read -r from to; do [ -e "$here/$from" ] || fail "database $from does not exist"; [ -e "$here/$to" ] && fail "database $to already exists"; done <<< "$renamings"
    while read -r from to; do mv "$here/$from" "$here/$to"; done <<< "$renamings" ;;
  *"SELECT encode"*) checksum="$(sed -n "s/.*sha256 = '\\(.*\\)'.*/\\1/p" <<< "$sql")"; sed -n "s/^file $checksum //p" "$here/$database" ;;
  esac ;;
docker)
  echo "$*" >> "$ASKED"
  [ "$1" = compose ] || fail "not Compose"
  action="$2"; shift 2; entry=()
  case "$action" in exec | run) ;; *) exit 0 ;; esac
  while :; do case "$1" in
    -T | --rm | --no-deps) shift ;;
    --user) shift 2 ;;
    -e) export "$2"; shift 2 ;;
    --entrypoint) entry=("$2"); shift 2 ;;
    *) shift; break ;;
  esac; done
  command=()
  for argument in \${entry[@]+"\${entry[@]}"} "$@"; do for volume in temporal postgresql; do argument="\${argument//"/var/lib/$volume"/"$STATE/volumes/$volume"}"; done; command+=("$argument"); done
  exec "\${command[@]}" ;;
esac
`;

type Place = readonly [heading: string, index: number];
type Case = Readonly<{
  place: Place;
  /** What it prints only when all of it worked; a single command has none. */
  lastLine?: string;
  /** The block that has to run before, which makes room. Without it, this one finds its target taken. */
  after?: Place;
  /** Which of the settings differ from \`settings\`, by paths from the scene. */
  settings?: Readonly<Record<string, string>>;
}>;

const compose = { BACKUPS: "bpmn-backups/evening", COPY: "volume.tar" };
const temporal = "Temporal in PostgreSQL";
const [composeTemporal, composeDatabase] = ["Putting back Temporal with Compose", "Putting back Product 2's database with Compose"];
const cases: readonly Case[] = [
  { place: ["Taking a backup", 0], lastLine: "The backup is complete." },
  { place: ["Keeping the database that is there", 0], lastLine: "The database that was there is kept." },
  { place: ["The two roles", 0], lastLine: "The two roles are there." },
  { place: ["Putting the backup back", 0], lastLine: "The backup is put back.", after: ["Keeping the database that is there", 0] },
  { place: ["Getting the file of a lost version", 0], lastLine: "The file is there.", after: ["Keeping the database that is there", 0] },
  { place: [temporal, 1], lastLine: "The backup of Temporal is complete." },
  { place: [temporal, 2], lastLine: "What Temporal had is kept." },
  { place: [temporal, 3], lastLine: "The role of Temporal is there." },
  { place: [temporal, 4], lastLine: "Temporal is put back.", after: [temporal, 2] },
  { place: [temporal, 6] },
  { place: ["Copying PostgreSQL's files", 2], lastLine: "The copy is whole.", settings: { COPY: "new.tar" } },
  { place: ["Copying PostgreSQL's files", 3], lastLine: "The copy is unpacked." },
  { place: ["Beginning again", 0], lastLine: "The unfinished database has another name." },
  { place: ["Taking a backup of both", 0], lastLine: "The backup is complete.", settings: compose },
  { place: [composeTemporal, 0], lastLine: "What Temporal had is kept.", settings: compose },
  { place: [composeTemporal, 1], lastLine: "Temporal is put back.", after: [composeTemporal, 0], settings: compose },
  { place: [composeDatabase, 0], lastLine: "The database that was there is kept.", settings: compose },
  { place: [composeDatabase, 1], lastLine: "The backup is put back.", after: [composeDatabase, 0], settings: compose },
  { place: ["Beginning again with Compose", 0], settings: compose },
  { place: ["Getting the file of a lost version with Compose", 0], lastLine: "The file is there.", after: [composeDatabase, 0], settings: compose },
  { place: ["Copying PostgreSQL's files with Compose", 0], lastLine: "The copy is whole.", settings: compose },
  { place: ["Copying PostgreSQL's files with Compose", 1], lastLine: "The copy is put back.", settings: compose },
  { place: ["Local mode", 0], lastLine: "The copy is complete." },
  { place: ["Local mode", 1], lastLine: "What was there is kept.", settings: { COPY: "local-copy" } },
  { place: ["Local mode", 2], lastLine: "The copy is put back.", after: ["Local mode", 1], settings: { COPY: "local-copy" } },
];

const model = "<definitions/>\n";
const CHECKSUM = createHash("sha256").update(model).digest("hex");
const folder = await mkdtemp(path.join(os.tmpdir(), "bpmn-lean-guide-blocks-"));
const [bin, template] = [path.join(folder, "bin"), path.join(folder, "template")];
let scenes = 0;

before(async () => {
  const write = async (name: string, content: string): Promise<void> => {
    await mkdir(path.dirname(path.join(template, name)), { recursive: true });
    await writeFile(path.join(template, name), content);
  };
  await Promise.all([mkdir(bin), mkdir(path.join(template, "state/roles"), { recursive: true })]);
  for (const name of ["date", "tar", "pg_dump", "pg_restore", "psql", "docker"]) {
    await writeFile(path.join(bin, name), standIn);
    await chmod(path.join(bin, name), 0o755);
  }
  for (const [name, content] of Object.entries({
    "state/databases/postgres": "the user's own\n",
    "state/databases/bpmn_platform": `tonight\nfile ${CHECKSUM} ${Buffer.from(model).toString("base64")}\n`,
    "state/databases/temporal": "tonight's instances\n", "state/databases/temporal_visibility": "tonight's list\n",
    "state/volumes/temporal/temporal.db": "tonight's engine", "state/volumes/temporal/temporal.db-wal": "tonight's log",
    "state/volumes/postgresql/18/docker/PG_VERSION": "18\n", "data/PG_VERSION": "18\n", "data/base/1": "tonight",
    "checkout/.data/temporal.db": "tonight's engine", "checkout/.data/platform/definitions.sqlite": "tonight",
    "local-copy/.data/temporal.db": "evening's engine", "local-copy/.data/platform/definitions.sqlite": "evening",
    "backups/platform.dump": "dump of bpmn_platform\nevening\n", "backups/temporal.dump": "dump of temporal\nevening\n",
    "backups/visibility.dump": "dump of temporal_visibility\nevening\n", "bpmn-backups/evening/platform.dump": "dump of bpmn_platform\nevening\n",
    "evening/temporal.db": "evening's engine", "evening/18/docker/PG_VERSION": "18\n", "evening/18/docker/base/1": "evening",
  })) await write(name, content);
  for (const [file, name] of [["bpmn-backups/evening/temporal.tar", "temporal.db"], ["volume.tar", "18"], ["files.tar", "."]]) {
    assert.equal(spawnSync("tar", ["-C", path.join(template, "evening"), "-cf", path.join(template, file!), name!]).status, 0);
  }
});

after(async () => { await rm(folder, { recursive: true, force: true }); });

type Pasted = Readonly<{ output: string; asked: string }>;
type Scene = Readonly<{ paste: (block: string, settings?: Readonly<Record<string, string>>) => Promise<Pasted>; holds: () => Promise<string>; root: string }>;

/** The place of a restore in the night: databases, volumes and backups, untouched. */
async function scene(more: Readonly<Record<string, string>> = {}): Promise<Scene> {
  const root = path.join(folder, `scene-${String(scenes += 1)}`);
  await cp(template, root, { recursive: true, verbatimSymlinks: true });
  const asked = path.join(folder, "asked");
  const at = { BACKUPS: "backups", BACKUP: "backups/platform.dump", TEMPORAL_BACKUP: "backups/temporal.dump", VISIBILITY_BACKUP: "backups/visibility.dump", DATA_DIRECTORY: "data", COPY: "files.tar", ...more };
  const env = {
    ...Object.fromEntries(Object.entries(at).map(([name, file]) => [name, path.join(root, file)])),
    DATABASE: "bpmn_platform", BEFORE: "before_20261231_000001", CHECKSUM, MIGRATION_PASSWORD: "m", RUNTIME_PASSWORD: "r",
    TEMPORAL_DATABASE: "temporal", VISIBILITY_DATABASE: "temporal_visibility", TEMPORAL_ROLE: "temporal", TEMPORAL_PASSWORD: "t",
    STATE: path.join(root, "state"), ASKED: asked, REAL_TAR: spawnSync("which", ["tar"], { encoding: "utf8" }).stdout.trim(),
    PATH: `${bin}${path.delimiter}${process.env["PATH"] ?? ""}`,
  };
  return {
    root,
    holds: async () => await content(root),
    paste: async (block, settings = {}) => {
      await writeFile(asked, "");
      const { stdout, stderr } = spawnSync("bash", [], {
        cwd: path.join(root, "checkout"), encoding: "utf8", env: { ...env, ...settings }, input: `${block.replaceAll("/srv/", `${root}/`)}\necho "the shell goes on"\n`,
      });
      assert.match(stdout, /^the shell goes on$/mu, stderr);
      return { output: stdout + stderr, asked: await readFile(asked, "utf8") };
    },
  };
}

/** Every file, folder and link below `directory`, with what it holds. */
async function content(directory: string): Promise<string> {
  const entries = (await readdir(directory, { recursive: true, withFileTypes: true })).map(async (entry) => {
    const file = path.join(entry.parentPath, entry.name);
    const held = entry.isSymbolicLink() ? await readlink(file) : entry.isFile() ? (await readFile(file)).toString("base64") : "";
    return `${path.relative(directory, file)}=${held}`;
  });
  return (await Promise.all(entries)).toSorted().join("\n");
}

async function blockAt([heading, index]: Place): Promise<string> {
  const block = (await printedBlocks(guide, heading))[index];
  assert.ok(block !== undefined, `${heading} has no block ${String(index)}`);
  return block;
}

const says = (output: string, line: string | undefined): boolean => line !== undefined && output.split("\n").includes(line);

test("every block of the guide that changes something is in the list below", async () => {
  const seen = new Map<string, number>();
  const changing = (await everyPrintedBlock(guide)).filter(({ language }) => language === "sh").flatMap(({ heading, text }) => {
    const index = seen.get(heading) ?? 0;
    seen.set(heading, index + 1);
    return !text.split("\n").every((line) => line.startsWith("export ")) && /RENAME TO|\bCREATE\b|\bpg_dump\b|\bpg_restore\b|\b(?:mkdir|mv|cp|tar|touch|ln)\b|> ?"/u.test(text) ? [`${heading} ${String(index)}`] : [];
  });
  assert.deepEqual(changing.toSorted(), cases.map(({ place: [heading, index] }) => `${heading} ${String(index)}`).toSorted());
});

for (const { place, lastLine, after: first, settings } of cases) {
  test(`${place[0]}, block ${String(place[1] + 1)}: changes nothing without a setting, on a taken place or the second time`, async () => {
    const block = await blockAt(place);
    /** A scene in which the block succeeds. */
    const prepared = async (): Promise<Scene> => {
      const at = await scene(settings);
      if (first !== undefined) await at.paste(await blockAt(first));
      return at;
    };
    const changesNothing = async (at: Scene, missing: string | null, why: string): Promise<Pasted> => {
      const held = await at.holds();
      const told = await at.paste(block, missing === null ? {} : { [missing]: "" });
      assert.equal(await at.holds(), held, `${why}: ${told.output}`);
      assert.ok(!says(told.output, lastLine), `${why}, and it says that it worked: ${told.output}`);
      return told;
    };

    const own = new Set([...block.matchAll(/^ *export ([A-Z_]+)=/gmu)].map(([, name]) => name!));
    const needed = new Set([...block.matchAll(/\$\{?([A-Z][A-Z_]*)/gu)].map(([, name]) => name!).filter((name) => !own.has(name)));
    const at = await prepared();
    for (const name of needed) assert.equal((await changesNothing(at, name, `without ${name}`)).asked, "", `without ${name} nothing is stopped either`);

    if (first !== undefined) await changesNothing(await scene(settings), null, "on a place that is taken");

    const before = await at.holds();
    const { output } = await at.paste(block);
    assert.notEqual(await at.holds(), before, output);
    assert.ok(lastLine === undefined || says(output, lastLine), output);
    await changesNothing(at, null, "the second time");
  });
}

test("a directory of PostgreSQL that has a part elsewhere is not copied as whole", async () => {
  for (const [place, link, settings] of [
    [["Copying PostgreSQL's files", 2], "data/pg_wal", { COPY: "new.tar" }],
    [["Copying PostgreSQL's files with Compose", 0], "state/volumes/postgresql/18/docker/pg_wal", {}],
  ] as const) {
    const at = await scene(settings);
    await symlink("/another/disk", path.join(at.root, link));
    const { output } = await at.paste(await blockAt(place));
    assert.match(output, /error: a part of the files lies elsewhere: .*pg_wal/u);
    assert.ok(!says(output, "The copy is whole."), output);
  }
});

test("a database that lacks a file is told apart from one that is not there", async () => {
  for (const heading of ["Getting the file of a lost version", "Getting the file of a lost version with Compose"]) {
    const block = await blockAt([heading, 0]);
    const at = await scene();
    await at.paste(await blockAt(["Keeping the database that is there", 0]));
    const held = await at.holds();
    const lacking = await at.paste(block, { CHECKSUM: "0".repeat(64) });
    assert.match(lacking.output, /error: the database bpmn_platform_before_20261231_000001 is there and does not have this file/u);
    const elsewhere = await at.paste(block, { BEFORE: "before_20250101_000000" });
    assert.match(elsewhere.output, /database bpmn_platform_before_20250101_000000 does not exist/u);
    assert.doesNotMatch(elsewhere.output, /does not have this file/u);
    assert.equal(await at.holds(), held);
  }
});
