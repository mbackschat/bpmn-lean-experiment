import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import path from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

import { parsePushPathFilters } from "./pre-push-selection.ts";
import { workingTreeFiles } from "./test-selection-coverage.ts";

/**
 * Every workspace package must be compiled by a gate that needs no database.
 *
 * A package compiled only by a database-backed lane is never type-checked during ordinary work: the
 * local loop is deliberately database-free, so on a machine between pushes that lane simply does not
 * run. The recovery worker sat broken for four days in exactly that gap — a reviewed change removed
 * a constructor option and left its caller passing it, while the package's only compile lane was
 * the PostgreSQL one. Its tests stayed green throughout, because Node strips types without checking
 * them, so nothing anywhere reported a package that would not build.
 *
 * The oracle is the workspace dependency graph, not a list of package names: a `--filter name...`
 * builds that package and its transitive workspace dependencies, so coverage is derived and a newly
 * added package needs no edit here.
 *
 * `check:all-types` is the gate that hosted runs start first: it names every `tsconfig` of the repository, so that a
 * compile error shows in one short job before any long one. Its oracle is the files of the working tree.
 */

const projectRoot = fileURLToPath(new URL("../", import.meta.url));

type Manifest = Readonly<{
  name: string;
  directory: string;
  scripts: ReadonlyMap<string, string>;
  workspaceDependencies: ReadonlySet<string>;
}>;

const frozenLegacyPrefix = "adoption/a12/legacy/source-tree/";

function readJson(relativePath: string): Record<string, unknown> {
  const parsed: unknown = JSON.parse(readFileSync(path.join(projectRoot, relativePath), "utf8"));
  if (typeof parsed !== "object" || parsed === null) {
    throw new TypeError(`${relativePath} is not an object`);
  }
  return parsed as Record<string, unknown>;
}

function stringMap(value: unknown): ReadonlyMap<string, string> {
  if (typeof value !== "object" || value === null) return new Map();
  return new Map(
    Object.entries(value as Record<string, unknown>).flatMap(
      ([key, entry]) => typeof entry === "string" ? [[key, entry] as const] : [],
    ),
  );
}

function manifests(): ReadonlyMap<string, Manifest> {
  // The working tree, not the index: a package deleted or added before commit must count as it will after it.
  const tracked = workingTreeFiles().filter((file) =>
    path.basename(file) === "package.json" && !file.startsWith(frozenLegacyPrefix)
  );
  const byName = new Map<string, Manifest>();
  for (const file of tracked) {
    const parsed = readJson(file);
    const name = typeof parsed["name"] === "string" ? parsed["name"] : "";
    const key = path.dirname(file) === "." ? "" : name;
    const workspaceDependencies = new Set(
      ["dependencies", "devDependencies"].flatMap((field) =>
        [...stringMap(parsed[field])].flatMap(([dependency, range]) =>
          range.startsWith("workspace:") ? [dependency] : []
        )
      ),
    );
    byName.set(key, { name, directory: path.dirname(file), scripts: stringMap(parsed["scripts"]), workspaceDependencies });
  }
  return byName;
}

/** A package plus every workspace dependency `--filter name...` also builds. */
function dependencyClosure(name: string, byName: ReadonlyMap<string, Manifest>): ReadonlySet<string> {
  const reached = new Set<string>();
  const pending = [name];
  while (pending.length > 0) {
    const next = pending.pop();
    if (next === undefined || reached.has(next)) continue;
    reached.add(next);
    pending.push(...(byName.get(next)?.workspaceDependencies ?? []));
  }
  return reached;
}

/**
 * Packages a root script builds, following `pnpm <script>` edges and the shell scripts a gate runs.
 *
 * Reading the shell scripts is load-bearing: `verify.sh` is where the differential build is invoked,
 * so a walker that only follows manifest text concludes that package is built by nothing.
 */
function packagesBuiltBy(root: string, byName: ReadonlyMap<string, Manifest>): ReadonlySet<string> {
  const rootScripts = byName.get("")?.scripts ?? new Map<string, string>();
  const built = new Set<string>();
  const visited = new Set<string>();
  const pending = [root];
  while (pending.length > 0) {
    const script = pending.pop();
    if (script === undefined || visited.has(script)) continue;
    visited.add(script);
    const command = rootScripts.get(script);
    const body = command ?? readShellScript(script);
    if (body === undefined) continue;
    for (const [, next] of body.matchAll(/pnpm(?:\.sh)? (?:run )?([a-z0-9:_-]+)/gu)) {
      if (next !== undefined) pending.push(next);
    }
    for (const [, shell] of body.matchAll(/\.\/(scripts\/[\w.-]+\.sh)/gu)) {
      if (shell !== undefined) pending.push(shell);
    }
    // Every `--filter` in one command shares that command's trailing script, so the trailing token
    // decides whether these filters build. Requiring adjacency instead misses every chained filter,
    // which is how the real build commands are written.
    const trailing = /(?:run\s+)?([a-z0-9:_-]+)\s*$/u.exec(body.trim());
    if (trailing?.[1] !== "build") continue;
    for (const [, name, ellipsis] of body.matchAll(/--filter ([@\w/.-]+?)(\.\.\.)?(?=\s|$)/gu)) {
      if (name === undefined) continue;
      for (const reached of ellipsis === undefined ? [name] : dependencyClosure(name, byName)) {
        built.add(reached);
      }
    }
  }
  return built;
}

function readShellScript(candidate: string): string | undefined {
  if (!candidate.endsWith(".sh")) return undefined;
  try {
    return readFileSync(path.join(projectRoot, candidate), "utf8");
  } catch {
    return undefined;
  }
}

const databaseFreeGates = [
  "test:pre-push:verify",
  "test:pre-push:platform",
  "test:pre-push:ui",
  "test:pre-push:showcase",
];

test("every buildable package is compiled by a gate that needs no database", () => {
  const byName = manifests();
  const buildable = [...byName]
    .flatMap(([key, manifest]) => key !== "" && manifest.scripts.has("build") ? [key] : [])
    .toSorted();
  const compiled = new Set(
    databaseFreeGates.flatMap((gate) => [...packagesBuiltBy(gate, byName)]),
  );

  assert.deepEqual(buildable.filter((name) => !compiled.has(name)), []);
  // Anti-vacuity: an empty or tiny buildable set, or a closure that silently reached nothing, would
  // make the assertion above pass while measuring no package at all.
  assert.ok(buildable.length > 20, `expected the workspace, found ${buildable.length} packages`);
  assert.ok(
    compiled.has("@bpmn-lean/platform-recovery-worker"),
    "the package this guard exists for must be covered",
  );
});

/** The `tsconfig` files that `check:all-types` compiles, in its order. */
function typeCheckedProjects(byName: ReadonlyMap<string, Manifest>): ReadonlyArray<string> {
  const script = byName.get("")?.scripts.get("check:all-types") ?? "";
  const projects = [...script.matchAll(/"tsc -p ([^\s"]+)"/gu)].flatMap(([, project]) => project ?? []);
  assert.equal(
    script,
    ["node scripts/run-every.ts", ...projects.map((project) => `"tsc -p ${project}"`)].join(" "),
    "check:all-types runs one `tsc -p <project>` for each project and nothing else, so that this list is what it compiles",
  );
  return projects;
}

/** The files that a `tsconfig` names by `include` or `exclude`, as patterns from the repository's root. */
function namedBy(config: string, key: "include" | "exclude"): ReadonlyArray<string> {
  const parsed = readJson(config);
  const entries = parsed[key];
  if (entries === undefined) {
    const base = parsed["extends"];
    return typeof base === "string" ? namedBy(path.join(path.dirname(config), base), key) : [];
  }
  assert.ok(Array.isArray(entries), `${config}: ${key} is not a list`);
  return entries.map((entry: unknown) => {
    // A folder name means every file below it to `tsc` and nothing to a glob, so this reading would be wrong for it.
    assert.ok(typeof entry === "string" && /\.tsx?$/u.test(entry), `${config}: ${key} names files by their ending`);
    return path.join(path.dirname(config), entry);
  });
}

test("check:all-types compiles every TypeScript project and, by name, every TypeScript file", () => {
  const files = workingTreeFiles().filter((file) => !file.startsWith("adoption/"));
  const projects = typeCheckedProjects(manifests());
  assert.deepEqual(
    projects.toSorted(),
    files.filter((file) => /^tsconfig[^/]*\.json$/u.test(path.basename(file))).toSorted(),
    "every tsconfig of the repository is compiled, once",
  );

  const scopes = projects.map((project) => ({ include: namedBy(project, "include"), exclude: namedBy(project, "exclude") }));
  const sources = files.filter((file) => /\.tsx?$/u.test(file));
  const matches = (file: string) => (pattern: string): boolean => path.matchesGlob(file, pattern);
  // A file that a project only imports is compiled today and silently no longer once its last importer goes.
  assert.deepEqual(
    sources.filter((file) => !scopes.some(({ include, exclude }) => include.some(matches(file)) && !exclude.some(matches(file)))),
    [],
    "no project names these files",
  );
  assert.ok(sources.length > 2_000, `expected the repository's sources, found ${sources.length} files`);
});

test("check:all-types compiles what a project imports before the project", () => {
  const byName = manifests();
  const projects = typeCheckedProjects(byName);
  // What emits declarations that another project reads: a package's own `tsconfig.json` unless it sets `noEmit`.
  const builds = projects.filter((project) => {
    const options = readJson(project)["compilerOptions"] as Readonly<{ noEmit?: boolean }>;
    return path.basename(project) === "tsconfig.json" && options.noEmit !== true;
  });
  const directories = new Map([...byName].map(([key, manifest]) => [manifest.directory, { key, ...manifest }]));

  const early = projects.flatMap((project, position) => {
    const owner = directories.get(path.dirname(project));
    assert.ok(owner !== undefined, `${project} belongs to no package`);
    // A project at the root may read any build; one in a package, its package's own and those of its dependencies.
    const read = owner.key === ""
      ? builds
      : [owner.name, ...owner.workspaceDependencies].map((name) => path.join(byName.get(name)?.directory ?? name, "tsconfig.json"));
    return read
      .filter((build) => builds.includes(build) && projects.indexOf(build) > position)
      .map((build) => `${project} is compiled before ${build}`);
  });
  assert.deepEqual(early, []);
  assert.ok(builds.length > 20, `expected the workspace, found ${builds.length} builds`);
});

test("the hosted run of check:all-types starts for every file that it reads", () => {
  const workflow = readFileSync(path.join(projectRoot, ".github/workflows/showcase-quality.yml"), "utf8");
  const filters = parsePushPathFilters(workflow);
  const read = workingTreeFiles().filter((file) =>
    !file.startsWith("adoption/") && /\.tsx?$|(?:^|\/)(?:package|tsconfig[^/]*)\.json$|\/src\/.*\.json$/u.test(file)
  );
  assert.deepEqual(read.filter((file) => !filters.some((filter) => path.matchesGlob(file, filter))), []);
  assert.equal(workflow.split(filters.map((filter) => `      - "${filter}"\n`).join("")).length, 3, "a pull request is filtered as a push is");
});
