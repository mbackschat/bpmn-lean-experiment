/**
 * The boundary halves of closed dispatch and no catch-all (guards 1 and 2 of
 * docs/kernel/ARCHITECTURE-SPEC.md#guardrails-against-degradation): outside the kernel, a guarded type is matched only by
 * its package's one boundary owner, the spec's owner table names, and no switch over a kernel enum there has a catch-all.
 *
 * A boundary module reaches a kernel enum only through `@bpmn-lean/kernel` (guard 4), so a match is a use of the kernel
 * enum's own name, read here by the TypeScript scan of guard 1. The platform consumes the engine's published contract
 * and imports no kernel enum, so it has no owner yet: its presentation module, shared by the history, start and work
 * views, enters `boundaryOwners` in the change that writes it.
 */
import { emptyInputFinding, finding, isJustified, typeScriptEnums, type KernelTree, type Source } from "./kernel-guard-scan.ts";
import { guardedTypes, nonOwnerMatchFindings, ownerEqualityTestFindings, switchSites } from "./kernel-guards-dispatch.ts";

/** A boundary package's dispatch owner: the module, its role in the spec's owner table, and the Lean types it may match,
 * `null` for every guarded type. */
export type BoundaryOwner = Readonly<{ module: string; role: string; types: readonly string[] | null }>;

export const boundaryOwners: readonly BoundaryOwner[] = [
  { module: "packages/temporal-host/src/kernel-port.ts", role: "the host's input mapper", types: null },
  // owner decision O-J-5 (2026-12-09)
  { module: "packages/temporal-host/src/population-port.ts", role: "the host's population port", types: ["Command"] },
];

/** The package a boundary source belongs to: `packages/<name>` or `platform`. */
function packageOf(file: string): string {
  const [first = "", second = ""] = file.split("/");
  return first === "packages" ? `${first}/${second}` : first;
}

/**
 * Guard 1 at the boundary: each owner exists, a package names one owner of every guarded type (the population port
 * apart), and a module matches a guarded enum only as its owner. Guard 2 at the boundary: no switch over a kernel enum
 * has a `default:` or ends without `assertNever`, and an owner makes no equality test on a guarded member, a catch-all
 * over every member it leaves out.
 */
export function boundaryDispatchFindings(tree: KernelTree, owners: readonly BoundaryOwner[] = boundaryOwners): string[] {
  const { types, findings } = guardedTypes(tree);
  if (types.length === 0) return findings;
  if (tree.boundary.length === 0) return [emptyInputFinding(1, "boundary package sources")];
  const files = new Set(tree.boundary.map((source) => source.file));
  for (const owner of owners) {
    if (!files.has(owner.module)) findings.push(emptyInputFinding(1, `boundary owner ${owner.module} (${owner.role})`));
  }
  const general = owners.filter((owner) => owner.types === null);
  for (const name of new Set(general.map((owner) => packageOf(owner.module)))) {
    const named = general.filter((owner) => packageOf(owner.module) === name);
    if (named.length > 1) findings.push(`G1: ${name} names ${named.length} boundary owners (${named.map((owner) => owner.module).join(", ")}); one module per package`);
  }
  const kernelEnums = new Set(typeScriptEnums(tree.typeScript).keys());
  let sawOwnerSwitch = false;
  for (const source of tree.boundary) {
    const sites = switchSites(source, kernelEnums);
    for (const type of types) {
      if (type.enumName === null) continue;
      const owns = owners.some((owner) => owner.module === source.file && (owner.types === null || owner.types.includes(type.lean)));
      if (owns) {
        if (sites.some((site) => site.enums.has(type.enumName ?? ""))) sawOwnerSwitch = true;
        findings.push(...ownerEqualityTestFindings(source, type.enumName));
      } else {
        findings.push(...nonOwnerMatchFindings(source, type.enumName, sites));
      }
    }
    findings.push(...catchAllFindings(source, sites));
  }
  if (!sawOwnerSwitch) findings.push(emptyInputFinding(1, "switch on a guarded type in a boundary owner"));
  return findings;
}

function catchAllFindings(source: Source, sites: ReturnType<typeof switchSites>): string[] {
  return sites.flatMap((site) => {
    if (site.enums.size === 0 || isJustified(source, site.line, 2)) return [];
    const names = [...site.enums].join(", ");
    return [
      ...(site.hasDefault ? [finding(2, source, site.line, `switch over ${names} has a default arm`)] : []),
      ...(site.endsAssertNever ? [] : [finding(2, source, site.line, `switch over ${names} does not end in assertNever`)]),
    ];
  });
}

