import assert from "node:assert/strict";
import { readFileSync, readdirSync } from "node:fs";
import path from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

import { readSelectionInputs, selectionViolations } from "./profile-register-selection.ts";

const projectRoot = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");

const entry = (id: string, status: string) => `### ${id} — title\n\n**Status:** ${status}\n\nBody.\n`;

test("the repository's profiles list every relationship the register calls selected", () => {
  assert.deepEqual(selectionViolations(readSelectionInputs(projectRoot)), []);
});

test("refuses a selected entry no profile lists, a named profile that omits it, and an unregistered option read", () => {
  const register = [
    entry("CIB-INT-0001", "Selected bounded interpretation"),
    entry("CIB-EXT-0002", "Recorded extension; selected through the [cumulative profile](../profiles/cib/profile.json)"),
    entry("CIB-EXT-0003", "Recorded extension; not selected by any profile"),
  ].join("\n");
  const violations = selectionViolations({
    register,
    profiles: new Map([["cib", new Set(["CIB-EXT-0003"])]]),
    optionSource: 'x: selects("CIB-EXT-0003") ? 1 : 2, y: selects("CIB-EXT-0099") ? 1 : 2',
  });
  assert.deepEqual(violations, [
    "CIB-INT-0001: status says selected, but no profile lists it",
    "CIB-EXT-0002: status says selected, but no profile lists it",
    "CIB-EXT-0002: status names profile cib, which does not list it",
    "CIB-EXT-0099: an option reads an unregistered relationship",
  ]);
});

test("accepts entries whose profiles list them", () => {
  const register = entry("CIB-INT-0001", "Selected through the [cumulative profile](../profiles/cib/profile.json)");
  assert.deepEqual(selectionViolations({
    register, profiles: new Map([["cib", new Set(["CIB-INT-0001"])]]), optionSource: 'selects("CIB-INT-0001")',
  }), []);
});

// Wave 2 recorded three statuses that claimed selection after a "Recorded" prefix (CIB-INT-0023 to -0025), which a
// prefix check missed; a status that says it is not selected, or selected by no profile, claims nothing.
test("refuses a selection claim anywhere in the status and accepts an explicit non-selection", () => {
  const register = [
    entry("CIB-INT-0023", "Recorded bounded interpretation from the pinned source; selected by every profile"),
    entry("CIB-LIM-0022", "Profile limitation selected by the cibseven profiles (`MessageNames.addresses`)"),
    entry("CIB-EXT-0037", "Optional CIB extension; selected by no profile"),
    entry("CIB-EXT-0003", "Recorded extension; not selected by any profile"),
    entry("CIB-AGR-0011", "Reviewed bounded agreement; no Multi-Instance compatibility profile selected"),
  ].join("\n");
  assert.deepEqual(selectionViolations({ register, profiles: new Map([["cib", new Set<string>()]]), optionSource: "" }), [
    "CIB-INT-0023: status says selected, but no profile lists it",
    "CIB-LIM-0022: status says selected, but no profile lists it",
  ]);
});

/**
 * An input Integer's Java class is the input's own (`carrier`), never a profile default: a default class would become
 * profile meaning and silently class every Product 2 input that names none, where REST, a script or a form hands CIB an
 * `Integer` (S1-F1 option (a), rejected 2026-12-09; CIB-CFG-0009). No profile document and no `ProfileOptions` member,
 * in either kernel, may carry one. The guard concerns input defaults only: a class the kernel writes as part of a
 * selected relation's meaning, a Multi-Instance counter's `Integer` under `cibLocals` (CIB-INT-0018), is no option.
 */
function integerClassDefaults(sources: Readonly<{
  profiles: ReadonlyMap<string, unknown>; typeScriptOptions: string; leanOptions: string;
}>): string[] {
  const classWords = /carrier|int(?:eger)?Class/iu;
  const violations: string[] = [];
  const keys = (json: unknown, at: string): void => {
    if (Array.isArray(json)) json.forEach((item, index) => keys(item, `${at}[${String(index)}]`));
    else if (json !== null && typeof json === "object") {
      for (const [key, value] of Object.entries(json)) {
        if (classWords.test(key)) violations.push(`${at}.${key}: a profile names an Integer class`);
        keys(value, `${at}.${key}`);
      }
    }
  };
  for (const [name, profile] of sources.profiles) keys(profile, name);
  const body = (source: string, start: RegExp, end: RegExp, language: string): string => {
    const opened = start.exec(source);
    if (opened === null) throw new Error(`${language} ProfileOptions not found`);
    const rest = source.slice(opened.index + opened[0].length);
    const closed = end.exec(rest);
    return closed === null ? rest : rest.slice(0, closed.index);
  };
  const members = [
    ["TypeScript", body(sources.typeScriptOptions, /export interface ProfileOptions \{/u, /^\}/mu, "TypeScript")],
    ["Lean", body(sources.leanOptions, /^structure ProfileOptions where$/mu, /^\S/mu, "Lean")],
  ] as const;
  for (const [language, text] of members) {
    const code = text.replace(/\/\*[\s\S]*?\*\/|\/-[\s\S]*?-\/|\/\/[^\n]*|--[^\n]*/gu, "");
    if (classWords.test(code) || /\b(?:Known)?IntClass\b/u.test(code)) {
      violations.push(`${language} ProfileOptions: an option carries an Integer class`);
    }
  }
  return violations;
}

const repositoryClassSources = () => {
  const profilesRoot = path.join(projectRoot, "profiles");
  const profiles = new Map(readdirSync(profilesRoot, { withFileTypes: true }).filter((entry) => entry.isDirectory())
    .map((entry) => [entry.name, JSON.parse(readFileSync(path.join(profilesRoot, entry.name, "profile.json"), "utf8")) as unknown]));
  return {
    profiles,
    typeScriptOptions: readFileSync(path.join(projectRoot, "packages/kernel/src/il/types/options.ts"), "utf8"),
    leanOptions: readFileSync(path.join(projectRoot, "Kernel/IL/Types/Options.lean"), "utf8"),
  };
};

test("no profile and no profile option supplies a default Integer class", () => {
  const sources = repositoryClassSources();
  assert.ok(sources.profiles.size > 0, "no profile found");
  assert.deepEqual(integerClassDefaults(sources), []);
});

test("the Integer class guard refuses a profile key and an option of either kernel that carries a class", () => {
  const sources = repositoryClassSources();
  const seeded = {
    profiles: new Map([["seeded", { bpmn: { relationships: [], defaults: { integerCarrier: "integer" } } }]]),
    typeScriptOptions: sources.typeScriptOptions.replace(
      "export interface ProfileOptions {", "export interface ProfileOptions {\n  readonly inputIntegers: IntClass;"),
    leanOptions: sources.leanOptions.replace(
      "structure ProfileOptions where\n", "structure ProfileOptions where\n  defaultCarrier : IntClass := .integer\n"),
  };
  assert.deepEqual(integerClassDefaults(seeded), [
    "seeded.bpmn.defaults.integerCarrier: a profile names an Integer class",
    "TypeScript ProfileOptions: an option carries an Integer class",
    "Lean ProfileOptions: an option carries an Integer class",
  ]);
});
