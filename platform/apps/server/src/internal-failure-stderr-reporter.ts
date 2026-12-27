import { constants } from "node:os";

import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import type { InternalFailureReporter } from "@bpmn-lean/platform-contracts";

/**
 * Reports each internal failure as one JSON line on stderr, where the container runtime collects it.
 *
 * The write is best effort: a closed or failing sink must never turn a 500 answer into a hung or crashed request.
 */
export function createStderrInternalFailureReporter(
  writeLine: (line: string) => void = writeToStderr,
): InternalFailureReporter {
  return ({ route, method, path, error }) => {
    writeFailureLine({ event: "internalFailure", route, method, path }, error, writeLine);
  };
}

/** Writes one failure as one JSON line: `facts`, which may quote no stored value, and what is safe to say of the error. */
export function writeFailureLine(
  facts: Readonly<Record<string, string>>,
  error: unknown,
  writeLine: (line: string) => void,
): void {
  try {
    writeLine(`${JSON.stringify({ ...facts, error: renderError(error) })}\n`);
  } catch {
    // Nothing left to tell: this is the last place a failure can be told.
  }
}

export function writeToStderr(line: string): void {
  process.stderr.write(line);
}

/** How many errors of one failure are rendered, itself included; a longer or cyclic one ends there. */
const errorBudget = 9;

/**
 * What the log may say of a thrown value: a list of what is safe, never of what is not.
 *
 * A message can quote stored business data, as `JSON.parse` and PostgreSQL quote the value they refuse, and a stack
 * repeats the message. So the line holds only what code decides: the error's class, its codes, where it was thrown and
 * the message of a {@link DiagnosedFailure}. The throw site names the message that is left out.
 */
function renderError(error: unknown, budget = errorBudget): Readonly<Record<string, unknown>> {
  try {
    if (!(error instanceof Error)) return { name: typeof error };
    return {
      name: className(error),
      ...diagnosisOf(error),
      ...codesOf(error),
      stack: throwSites(error),
      ...nestedErrors(error, budget - 1),
    };
  } catch {
    return { name: "unreadable" };
  }
}

/** The cause and the inner errors of an `AggregateError`, which share the budget equally, so that none hides another. */
function nestedErrors(error: Error, budget: number): Readonly<Record<string, unknown>> {
  const causes = error.cause === undefined ? 0 : 1;
  const inner = error instanceof AggregateError ? error.errors.slice(0, Math.max(0, budget - causes)) : [];
  const share = Math.floor(budget / Math.max(1, causes + inner.length));
  if (share === 0) return {};
  return {
    ...(error.cause === undefined ? {} : { cause: renderError(error.cause, share) }),
    ...(inner.length === 0 ? {} : { errors: inner.map((each) => renderError(each, share)) }),
  };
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
