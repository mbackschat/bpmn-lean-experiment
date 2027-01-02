/** Test doubles for the platform's shared runtime types and the scan of public answers; never imported by production code. */
import type {
  InternalFailureReport,
  InternalFailureReporter,
} from "./index.js";

export { privateFactPaths } from "./private-fact-scan.js";

/** For tests that exercise no failure: a report is a test failure, and its throw surfaces at the awaited `handle`. */
export const unexpectedInternalFailure: InternalFailureReporter = (report) => {
  throw new Error(
    `unexpected internal failure report from ${report.route}: ${String(report.error)}`,
  );
};

/** For tests that exercise a 500: every report is kept, in order. */
export function recordingInternalFailures(): Readonly<{
  reporter: InternalFailureReporter;
  reports: readonly InternalFailureReport[];
}> {
  const reports: InternalFailureReport[] = [];
  return { reporter: (report) => reports.push(report), reports };
}

/** What an answer of the action history says beside its events where both records of every entry are whole. */
export const wholeHistory = {
  marks: [], completeness: { comparison: "compared", damaged: 0, missing: 0, notCopied: 0 },
} as const;
