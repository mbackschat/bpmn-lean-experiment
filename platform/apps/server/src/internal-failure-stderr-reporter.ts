import { constants } from "node:os";

import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import type {
  InternalFailureReport,
  InternalFailureReporter,
} from "@bpmn-lean/platform-contracts";

/**
 * Reports each internal failure as one JSON line on stderr, where the container runtime collects it.
 *
 * The write is best effort: a closed or failing sink must never turn a 500 answer into a hung or crashed request.
 */
export function createStderrInternalFailureReporter(
  writeLine: (line: string) => void = (line) => {
    process.stderr.write(line);
  },
): InternalFailureReporter {
  return (report) => {
    try {
      writeLine(`${JSON.stringify(logRecord(report))}\n`);
    } catch {
      // Nothing left to tell: this reporter is the last place a failure can be told.
    }
  };
}

function logRecord(report: InternalFailureReport): Readonly<Record<string, unknown>> {
  return {
    event: "internalFailure",
    route: report.route,
    method: report.method,
    path: report.path,
    error: renderError(report.error),
  };
}

/** How many `cause` links are rendered; a deeper or cyclic chain ends there. */
const causeDepth = 8;

/**
 * What the log may say of a thrown value: a list of what is safe, never of what is not.
 *
 * A message can quote stored business data, as `JSON.parse` and PostgreSQL quote the value they refuse, and a stack
 * repeats the message. So the line holds only what code decides: the error's class, its codes, where it was thrown and
 * the message of a {@link DiagnosedFailure}. The throw site names the message that is left out.
 */
function renderError(error: unknown, depth = 0): Readonly<Record<string, unknown>> {
  try {
    if (!(error instanceof Error)) return { name: typeof error };
    return {
      name: className(error),
      ...diagnosisOf(error),
      ...codesOf(error),
      stack: throwSites(error),
      ...(error.cause !== undefined && depth < causeDepth ? { cause: renderError(error.cause, depth + 1) } : {}),
    };
  } catch {
    return { name: "unreadable" };
  }
}

/** From the prototype, because `name` and an own `constructor` are values anyone can set. */
function className(error: Error): string {
  const { constructor } = Object.getPrototypeOf(error) as Readonly<{ constructor?: unknown }>;
  return typeof constructor === "function" && /^[A-Za-z_$][\w$]*$/u.test(constructor.name) ? constructor.name : "Error";
}

const diagnoses: ReadonlySet<unknown> = new Set(Object.values(FailureDiagnosis));

function diagnosisOf(error: Error): Readonly<{ message?: string; processInstanceId?: string }> {
  if (!(error instanceof DiagnosedFailure) || !diagnoses.has(error.diagnosis)) return {};
  return {
    message: error.diagnosis,
    ...(error.processInstanceId === undefined ? {} : { processInstanceId: error.processInstanceId }),
  };
}

const systemCodes: ReadonlySet<unknown> = new Set([...Object.keys(constants.errno), "EAI_AGAIN", "ENOTFOUND"]);

/** The codes of Node and its SQLite, of PostgreSQL (SQLSTATE) and of gRPC, each only in its own form. */
function codesOf(error: Error): Readonly<{ code?: string | number; errcode?: number }> {
  const { code, errcode } = error as Readonly<{ code?: unknown; errcode?: unknown }>;
  if (typeof code === "number") return Number.isInteger(code) && code >= 0 && code <= 16 ? { code } : {};
  if (typeof code !== "string") return {};
  if (code === "ERR_SQLITE_ERROR") return typeof errcode === "number" ? { code, errcode } : { code };
  return systemCodes.has(code) || /^ERR_[A-Z_]+$/u.test(code) ||
      (className(error) === "DatabaseError" && /^[0-9A-Z]{5}$/u.test(code))
    ? { code }
    : {};
}

/**
 * The code locations of the stack's frames, without the function names, which a computed key can set.
 *
 * A message may hold lines that look like frames, so the frames count only where the stack still begins with the exact
 * message; a stack whose message was changed later gives none.
 */
function throwSites({ message, stack }: Error): readonly string[] {
  if (typeof stack !== "string" || typeof message !== "string") return [];
  const header = message === "" ? "\n" : `: ${message}\n`;
  const at = stack.indexOf(header);
  if (at < 0 || stack.slice(0, at).includes("\n") || (message === "" && stack.slice(0, at).includes(":"))) return [];
  return stack.slice(at + header.length).split("\n").flatMap((line) =>
    /^ {4}at (?:async |.* \()?((?:file:\/\/\/|node:|\/)[^\s()]+:\d+:\d+)\)?$/u.exec(line)?.[1] ?? []);
}
