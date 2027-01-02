import { existsSync, statSync } from "node:fs";
import { isBuiltin } from "node:module";
import { constants } from "node:os";
import { dirname, resolve, sep } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";

import { DamagedEntryKind, DiagnosedFailure, FailureDiagnosis, LocalStoreFile } from "@bpmn-lean/platform-contracts";
import type { DamagedEntry } from "@bpmn-lean/platform-contracts";

export type FailureFacts = Readonly<Record<string, string | number>>;

export type RenderedFailure = Readonly<{
  name: string;
  message?: string;
  processInstanceId?: string;
  entry?: DamagedEntry;
  file?: LocalStoreFile;
  code?: string | number;
  errcode?: number;
  exitCode?: number;
  signal?: string;
  stack?: readonly string[];
  cause?: RenderedFailure;
  errors?: readonly RenderedFailure[];
}>;

/** Writes one failure as one JSON line: `facts`, which may quote no stored value but a Process instance's id, and what is safe to say of the error. */
export function writeFailureLine(
  facts: FailureFacts,
  error: unknown,
  writeLine: (line: string) => void,
): void {
  writeRenderedFailure(facts, renderFailure(error), writeLine);
}

/** The write is best effort: a closed or failing sink must never turn an answer into a hung or crashed request. */
export function writeRenderedFailure(
  facts: FailureFacts,
  error: RenderedFailure,
  writeLine: (line: string) => void,
): void {
  try {
    writeLine(`${JSON.stringify({ ...facts, error })}\n`);
  } catch {
    // Nothing left to tell: this is the last place a failure can be told.
  }
}

/** Writes one line of `facts` about something that is no failure of the platform; they may quote no stored business value. */
export function writeFactLine(facts: Readonly<Record<string, string | number | null>>, writeLine: (line: string) => void = writeToStderr): void {
  try {
    writeLine(`${JSON.stringify(facts)}\n`);
  } catch {
    // As above: a closed sink changes no answer.
  }
}

/**
 * Writes which release a program runs, as its image was built from it; `null` where nobody said so, as in a build from source.
 * Programs of different releases must not work together, and only their logs can be compared.
 */
export function writeStartLine(program: "server" | "recoveryWorker", environment: NodeJS.ProcessEnv, writeLine?: (line: string) => void): void {
  const revision = environment.BPMN_RELEASE_REVISION ?? "";
  writeFactLine({ event: "starting", program, revision: /^[0-9a-f]{40}$/u.test(revision) ? revision : null }, writeLine);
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
 * repeats the message. So the line holds only the error's class, a code of the lists below, how a process ended, locations in
 * installed files and Node's modules, the message of a {@link DiagnosedFailure}, and of a damaged local store a text of ours and the file's name. The throw site leads to the message that is left out.
 */
export function renderFailure(error: unknown, budget = errorBudget): RenderedFailure {
  try {
    if (!(error instanceof Error)) return { name: typeof error };
    return {
      name: className(error),
      ...diagnosisOf(error),
      ...localDamageOf(error),
      ...codesOf(error),
      ...processEndOf(error),
      stack: throwSites(error),
      ...nestedErrors(error, budget - 1),
    };
  } catch {
    return { name: "unreadable" };
  }
}

/** The cause and the inner errors of an `AggregateError`, which share the budget equally, so that none hides another. */
function nestedErrors(error: Error, budget: number): Pick<RenderedFailure, "cause" | "errors"> {
  const causes = error.cause === undefined ? 0 : 1;
  const inner = error instanceof AggregateError ? error.errors.slice(0, Math.max(0, budget - causes)) : [];
  const share = Math.floor(budget / Math.max(1, causes + inner.length));
  if (share === 0) return {};
  return {
    ...(error.cause === undefined ? {} : { cause: renderFailure(error.cause, share) }),
    ...(inner.length === 0 ? {} : { errors: inner.map((each) => renderFailure(each, share)) }),
  };
}

/** From the prototype, because `name` and an own `constructor` are values anyone can set. */
function className(error: Error): string {
  const { constructor } = Object.getPrototypeOf(error) as Readonly<{ constructor?: unknown }>;
  return typeof constructor === "function" && /^[A-Za-z_$][\w$]*$/u.test(constructor.name) ? constructor.name : "Error";
}

const diagnoses: ReadonlySet<unknown> = new Set(Object.values(FailureDiagnosis));

function diagnosisOf(error: Error): Pick<RenderedFailure, "message" | "processInstanceId" | "entry" | "file"> {
  if (!(error instanceof DiagnosedFailure) || !diagnoses.has(error.diagnosis)) return {};
  return {
    message: error.diagnosis,
    ...(error.processInstanceId === undefined ? {} : { processInstanceId: error.processInstanceId }),
    ...(error.entry === undefined || !entryKinds.has(error.entry.kind) ? {} : { entry: identityOf(error.entry) }),
    ...localFileOf(error),
  };
}

/** SQLITE_CORRUPT and SQLITE_NOTADB (https://sqlite.org/rescode.html), which an extended code holds in its last eight bits. */
const damageCodes: ReadonlySet<unknown> = new Set([11, 26]);

/** Whether SQLite says that the file itself is damaged, or is no database at all. */
export function isLocalDamage(error: unknown): error is Error {
  if (!(error instanceof Error)) return false;
  const { code, errcode } = error as Readonly<{ code?: unknown; errcode?: unknown }>;
  return code === "ERR_SQLITE_ERROR" && typeof errcode === "number" && damageCodes.has(errcode & 0xff);
}

/** In place of SQLite's own message, which can quote stored names; the file is named where the server noted it on the error. */
function localDamageOf(error: Error): Pick<RenderedFailure, "message" | "file"> {
  return isLocalDamage(error) ? { message: FailureDiagnosis.LocalFileDamaged, ...localFileOf(error) } : {};
}

const localFiles: ReadonlySet<unknown> = new Set(Object.values(LocalStoreFile));

function localFileOf(error: Error): Pick<RenderedFailure, "file"> {
  const { file } = error as Readonly<{ file?: unknown }>;
  return localFiles.has(file) ? { file: file as LocalStoreFile } : {};
}

const entryKinds: ReadonlySet<unknown> = new Set(Object.values(DamagedEntryKind));

/** Its identity alone, whatever else the value carries. */
function identityOf({ kind, processId, version, scheduleId, releaseId, ordinal, sha256 }: DamagedEntry): DamagedEntry {
  return {
    kind, ...(typeof processId === "string" ? { processId } : {}), ...(Number.isSafeInteger(version) ? { version: version! } : {}),
    ...(typeof scheduleId === "string" ? { scheduleId } : {}), ...(typeof releaseId === "string" ? { releaseId } : {}),
    ...(Number.isSafeInteger(ordinal) ? { ordinal: ordinal! } : {}), ...(typeof sha256 === "string" && /^[0-9a-f]{64}$/u.test(sha256) ? { sha256 } : {}),
  };
}

/** The codes an operator can act on, whole and never by their form: a form lets any word of it through. An unlisted one is left out. */
const knownCodes: ReadonlySet<unknown> = new Set([
  ...Object.keys(constants.errno), "EAI_AGAIN", "ENOTFOUND",
  // Node (https://nodejs.org/api/errors.html#nodejs-error-codes).
  "ERR_BUFFER_OUT_OF_BOUNDS", "ERR_ENCODING_INVALID_ENCODED_DATA", "ERR_INVALID_ARG_TYPE", "ERR_INVALID_ARG_VALUE",
  "ERR_INVALID_STATE", "ERR_INVALID_URL", "ERR_OUT_OF_RANGE", "ERR_SOCKET_CLOSED", "ERR_SQLITE_ERROR", "ERR_STREAM_DESTROYED",
  "ERR_STREAM_PREMATURE_CLOSE", "ERR_STRING_TOO_LONG", "ERR_TLS_CERT_ALTNAME_INVALID",
  // PostgreSQL (https://www.postgresql.org/docs/current/errcodes-appendix.html).
  "08000", "08001", "08003", "08004", "08006", "08P01", "22001", "22003", "22021", "22P02", "22P05", "23502", "23503", "23505",
  "23514", "25006", "25P02", "25P03", "25P04", "28000", "28P01", "3D000", "40001", "40P01", "42501", "42601", "42703", "42P01",
  "53000", "53100", "53200", "53300", "54000", "55P03", "57014", "57P01", "57P02", "57P03", "57P05", "58000", "58030",
  // What a migration of ours raises when it refuses.
  "P0001",
  "XX000", "XX001", "XX002",
]);

/** A listed code, with the number SQLite adds to its own, or a gRPC status (0 to 16). */
function codesOf(error: Error): Readonly<{ code?: string | number; errcode?: number }> {
  const { code, errcode } = error as Readonly<{ code?: unknown; errcode?: unknown }>;
  if (typeof code === "number") return Number.isInteger(code) && code >= 0 && code <= 16 ? { code } : {};
  if (typeof code !== "string" || !knownCodes.has(code)) return {};
  return code === "ERR_SQLITE_ERROR" && typeof errcode === "number" ? { code, errcode } : { code };
}

/** How the process ended that `error` tells of: its exit number, which has eight bits, or the system's name of a signal. */
function processEndOf(error: Error): Readonly<{ exitCode?: number; signal?: string }> {
  const { exitCode, signal } = error as Readonly<{ exitCode?: unknown; signal?: unknown }>;
  return {
    ...(typeof exitCode === "number" && Number.isInteger(exitCode) && exitCode >= 0 && exitCode <= 255 ? { exitCode } : {}),
    ...(typeof signal === "string" && Object.hasOwn(constants.signals, signal) ? { signal } : {}),
  };
}

/**
 * What is installed: the workspace while developing, else the deployed application. This package lies below the
 * application's `node_modules` then, so its own directory would leave out the application's files.
 */
const installation = ((): string => {
  const own = dirname(import.meta.dirname);
  for (let directory = own; directory !== dirname(directory); directory = dirname(directory)) {
    if (existsSync(resolve(directory, "pnpm-workspace.yaml"))) return directory;
  }
  const modules = own.indexOf(`${sep}node_modules${sep}`);
  return modules > 0 ? own.slice(0, modules) : own;
})();

/** `module` where it is one of Node's public modules or a file of the installation, without detours in its path. */
function installedModule(module: string): string | null {
  if (module.startsWith("node:")) return isBuiltin(module) ? module : null;
  const file = module.startsWith("file:") ? decodedPath(module) : resolve(module);
  return file.startsWith(`${installation}${sep}`) && isFile(file) ? pathToFileURL(file).href : null;
}

/** False too for a path that nobody can look up, such as one with a null byte. */
function isFile(path: string): boolean {
  try {
    return statSync(path).isFile();
  } catch {
    return false;
  }
}

/** The path of a file URL, empty where it holds none. */
function decodedPath(url: string): string {
  try {
    return fileURLToPath(url);
  } catch {
    return "";
  }
}

/**
 * The code locations of the stack's frames, without the function names, which a computed key can set.
 *
 * A location is a hint, not a proof that the error was thrown there. A message may hold lines that look like frames. The
 * frames count only behind the exact message, but a message can be shortened after the stack was made, and its lost lines
 * then look like frames. So a location counts only where it names an installed file or one of Node's modules. That it
 * names one is all that is checked: its line and column are not, so such a lost line can still put two numbers here.
 */
function throwSites({ message, stack }: Error): readonly string[] {
  if (typeof stack !== "string" || typeof message !== "string") return [];
  const header = message === "" ? "\n" : `: ${message}\n`;
  const at = stack.indexOf(header);
  if (at < 0 || stack.slice(0, at).includes("\n") || (message === "" && stack.slice(0, at).includes(":"))) return [];
  return stack.slice(at + header.length).split("\n").flatMap((line) => {
    const [, module, position] = /^ {4}at (?:async |.* \()?((?:file:\/\/\/|node:|\/)[^\s()]+?)(:\d+:\d+)\)?$/u.exec(line) ?? [];
    const installed = module === undefined ? null : installedModule(module);
    return installed === null ? [] : [`${installed}${position ?? ""}`];
  });
}
