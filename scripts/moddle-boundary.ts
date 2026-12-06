/**
 * The moddle boundary (CLAUDE.md, track A1.4): `bpmn-moddle` and the `moddle` packages it builds on stay inside
 * `@bpmn-lean/bpmn-source`, whose reader turns a document into project-owned contracts, and the Product 2
 * definition-projection boundary (docs/ARCHITECTURE.md, "User interface"); Lean, the kernel and Temporal Workflow code
 * consume only those contracts. No other module imports them, statically, dynamically or by `require`, and no other
 * package manifest declares them.
 */
import { readFile } from "node:fs/promises";
import path from "node:path";

import { typeScriptModuleSpecifiersFromSource } from "./platform-product-boundary.ts";

/** The package roots allowed to reach moddle. */
export const moddleOwners: readonly string[] = ["packages/bpmn-source", "platform/foundation/bpmn-definition-projection"];

const moddlePackages: readonly string[] = ["bpmn-moddle", "moddle", "moddle-xml"];
const dependencyFields: readonly string[] = ["dependencies", "devDependencies", "peerDependencies", "optionalDependencies"];
const sourceExtensions: readonly string[] = [".ts", ".tsx", ".mts", ".cts", ".js", ".mjs", ".cjs"];

/** Whether `specifier` names a moddle package or a module inside one. */
export const namesModdle = (specifier: string): boolean =>
  moddlePackages.some((name) => specifier === name || specifier.startsWith(`${name}/`));

const owned = (file: string): boolean => moddleOwners.some((root) => file === root || file.startsWith(`${root}/`));

/**
 * The boundary's findings over `files`, paths relative to `repositoryRoot` such as `git ls-files` prints: each import
 * of a moddle package and each manifest declaring one outside the owners.
 */
export async function assessModdleBoundary(repositoryRoot: string, files: readonly string[]): Promise<readonly string[]> {
  const findings: string[] = [];
  for (const file of [...files].sort()) {
    if (owned(file) || file.split("/").includes("node_modules")) continue;
    if (path.basename(file) === "package.json") {
      const manifest = JSON.parse(await readFile(path.join(repositoryRoot, file), "utf8")) as Record<string, unknown>;
      for (const field of dependencyFields) {
        const declared = manifest[field];
        if (declared === null || typeof declared !== "object") continue;
        for (const name of Object.keys(declared).filter(namesModdle).sort()) findings.push(`${file}: ${field} declares ${name}`);
      }
    } else if (sourceExtensions.includes(path.extname(file))) {
      const specifiers = typeScriptModuleSpecifiersFromSource(await readFile(path.join(repositoryRoot, file), "utf8"));
      for (const specifier of [...new Set(specifiers.filter(namesModdle))].sort()) findings.push(`${file}: imports ${specifier}`);
    }
  }
  return findings;
}
