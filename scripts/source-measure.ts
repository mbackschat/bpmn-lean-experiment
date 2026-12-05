/**
 * Module-size measurement shared by the source-hygiene gate and guard 10 of the kernel architecture.
 *
 * The ceiling is the only size rule (owner, 2026-12-02): a file that would pass it splits along an owned contract, never
 * at a line count. A split is a trade, not a free tidy-up: each Lean module is compiled in its own process that first
 * builds an environment from its whole import closure (`finalizeImport` in Lean's `Environment.lean`), paid again
 * whenever it rebuilds, against the edit locality and parallel build that two modules buy. Where the split causes
 * issues, the file grows past the ceiling instead (owner, 2026-12-04) under a `guard-exception(10): <reason>` comment
 * naming the issue and its evidence; the rule's text, with what counts as an issue, is guard 10 of the kernel
 * architecture.
 */

/** Nonblank lines no hand-written source file may exceed. */
export const hardCeiling = 1_200;

/** Files this close to the ceiling are effectively full for planning purposes. */
export const headroomWarningLines = 40;

const handWrittenSourceExtensions = new Set([
  ".cjs",
  ".cts",
  ".java",
  ".js",
  ".jsx",
  ".lean",
  ".mjs",
  ".mts",
  ".ts",
  ".tsx",
]);
const javaScriptSourceExtensions = new Set([".cjs", ".js", ".jsx", ".mjs"]);
const typeScriptSourceExtensions = new Set([".cts", ".mts", ".ts", ".tsx"]);

export type SourceMeasurement = Readonly<{
  path: string;
  lines: number;
}>;

/** True for every hand-written source language governed by the module-size boundary. */
export function isHandWrittenSourcePath(candidate: string): boolean {
  const extension = candidate.slice(candidate.lastIndexOf("."));
  return handWrittenSourceExtensions.has(extension);
}

export function isJavaScriptSourcePath(candidate: string): boolean {
  const extension = candidate.slice(candidate.lastIndexOf("."));
  return javaScriptSourceExtensions.has(extension);
}

export function isTypeScriptSourcePath(candidate: string): boolean {
  const extension = candidate.slice(candidate.lastIndexOf("."));
  return typeScriptSourceExtensions.has(extension);
}

export function nonblankLines(source: string): number {
  return source
    .split(/\r?\n/u)
    .filter((line) => line.trim().length > 0).length;
}

/** Remaining lines before the ceiling; negative once a file is already above it. */
export function headroom(lines: number): number {
  return hardCeiling - lines;
}

export function headroomDescription(lines: number): string {
  return `${lines}/${hardCeiling} nonblank, ${headroom(lines)} lines before the ceiling`;
}

/**
 * Reports which owners are nearly full instead of only naming one once it overflows.
 *
 * A passing size gate says nothing about remaining capacity, so an implementation plan can name a
 * module as a change site while that module has no room left, and the constraint surfaces only after
 * editing begins. Being near the ceiling is not a defect, so this returns lines to print and never
 * decides an outcome.
 */
export function headroomReportLines(
  measurements: ReadonlyArray<SourceMeasurement>,
): ReadonlyArray<string> {
  return measurements
    .filter(({ lines }) =>
      lines <= hardCeiling && headroom(lines) <= headroomWarningLines
    )
    .slice()
    .sort((left, right) => left.lines - right.lines)
    .map(({ path, lines }) =>
      `SOURCE_HEADROOM ${path} ${headroomDescription(lines)}`
    );
}

/**
 * The size exception's reason: a comment line `guard-exception(10): <reason>` (Lean `--` or `/-`, or a JavaScript or
 * Java `//` or `*` line), the reason at least ten characters so that a bare tag cannot pass; text inside a string
 * literal never counts.
 */
export function sizeExceptionReason(source: string): string | null {
  const marked = /^\s*(?:--|\/-|\/\/|\*)\s*guard-exception\(10\):\s*(.{10,}?)\s*(?:-\/|\*\/)?\s*$/mu.exec(source);
  return marked?.[1] ?? null;
}

/**
 * The ceiling's findings for one file: above it without a size exception, or a size exception on a file at or under it,
 * whose mark would otherwise outlive the reason it records.
 */
export function sizeFindings(path: string, source: string): string[] {
  const lines = nonblankLines(source);
  const marked = sizeExceptionReason(source) !== null;
  const ceiling = hardCeiling.toLocaleString("en-US");
  if (lines > hardCeiling && !marked) return [`${path}: ${lines} nonblank lines, above ${ceiling} without a guard-exception(10) mark`];
  if (lines <= hardCeiling && marked) return [`${path}: guard-exception(10) on ${lines} nonblank lines, at or under ${ceiling}; remove the mark`];
  return [];
}

/** The files grown past the ceiling under a size exception, with their reasons, for review at each milestone closure. */
export function sizeExceptionReportLines(sources: ReadonlyArray<Readonly<{ path: string; source: string }>>): ReadonlyArray<string> {
  return sources.flatMap(({ path, source }) => {
    const reason = sizeExceptionReason(source);
    return reason === null ? [] : [`SOURCE_EXCEPTION ${path} ${nonblankLines(source)} nonblank: ${reason}`];
  });
}
