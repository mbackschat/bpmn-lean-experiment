/**
 * Module-size measurement shared by the source-hygiene gate and guard 10 of the kernel architecture.
 *
 * The ceiling is the only size rule (owner, 2026-12-02): below it a file splits along an owned contract, never at a line
 * count. A split is a trade, not a free tidy-up: each Lean module is compiled in its own process that first builds an
 * environment from its whole import closure (`finalizeImport` in Lean's `Environment.lean`), paid again whenever it
 * rebuilds, against the edit locality and parallel build that two modules buy.
 */

/** Nonblank lines no hand-written source file may exceed. */
export const hardCeiling = 1_500;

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
