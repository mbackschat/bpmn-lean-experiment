/**
 * Rule S's condition (c) (ADMISSION-SEMANTICS-SPEC, Interpretation): a profile option that admits a form breaking a
 * structural MUST of BPMN 2.0.2 as a CIB extension is read only by admission, so the kernel runs the admitted form by
 * readings it already holds for valid models. Each option is tied to the register entry that selects it, and every
 * other kernel file naming the option is a finding.
 */
import { readdirSync, readFileSync } from "node:fs";
import path from "node:path";

/** Each extension option's field, with the register entry whose status names its selecting value. */
export const extensionOptions: ReadonlyArray<Readonly<{ field: string; entry: string; selection: string }>> = [
  { field: "soleConditionalOutflow", entry: "CIB-EXT-0053", selection: "SoleConditionalOutflow.evaluated" },
  { field: "startOutflow", entry: "CIB-EXT-0054", selection: "StartOutflow.endsPath" },
  { field: "levelEnd", entry: "CIB-EXT-0055", selection: "LevelEnd.implicit" },
  { field: "linkCatchInflow", entry: "CIB-EXT-0056", selection: "LinkCatchInflow.passesOn" },
  { field: "gatewayFlows", entry: "CIB-EXT-0057", selection: "GatewayFlows.passThrough" },
];

/** Where an option may be named: admission, the profile-option check, the option types and the codec. */
const allowed = [
  "Kernel/Admission/", "packages/kernel/src/admission/", "Kernel/IL/Types/Options.lean", "packages/kernel/src/il/types/options.ts",
  "Kernel/IL/Codec.lean", "packages/kernel/src/il/codec.ts",
];

/** The kernel's executable source files under `roots`, as repository-relative paths. */
export function kernelSources(roots: readonly string[] = ["Kernel", "packages/kernel/src"]): string[] {
  const walk = (dir: string): string[] => readdirSync(dir, { withFileTypes: true }).flatMap((entry) => {
    const full = path.join(dir, entry.name);
    if (entry.isDirectory()) return walk(full);
    return /\.(lean|ts)$/u.test(entry.name) ? [full] : [];
  });
  return roots.flatMap(walk);
}

/** Each extension option named outside the allowed files, and each option whose register entry does not select it. */
export function extensionOptionFindings(files: ReadonlyArray<Readonly<{ path: string; text: string }>>, register: string): string[] {
  const findings: string[] = [];
  for (const option of extensionOptions) {
    const heading = register.indexOf(`### ${option.entry} `);
    const status = heading < 0 ? "" : register.slice(heading, register.indexOf("\n\n", register.indexOf("**Status:**", heading)));
    if (!status.includes(`\`${option.selection}\``)) findings.push(`${option.entry} does not select \`${option.selection}\``);
    const named = new RegExp(`\\b${option.field}\\b`, "u");
    for (const file of files) {
      if (allowed.some((prefix) => file.path.startsWith(prefix))) continue;
      file.text.split("\n").forEach((line, index) => {
        if (named.test(line)) findings.push(`${file.path}:${index + 1} reads ${option.field}`);
      });
    }
  }
  return findings;
}

/** The findings over the repository's kernel sources and register. */
export function repositoryExtensionOptionFindings(): string[] {
  const files = kernelSources().map((file) => ({ path: file, text: readFileSync(file, "utf8") }));
  return extensionOptionFindings(files, readFileSync("docs/CIB-BPMN-RELATION-REGISTER.md", "utf8"));
}
