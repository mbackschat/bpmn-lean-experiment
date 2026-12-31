/**
 * What a condition may read on the stand-in for Temporal: of `workflowInfo()` what stands for the whole Run, and no clock. The rest changes
 * with each Workflow Task, and the SDK asks conditions also after the job of an Update that a validator refused. The server drops that
 * Update, so a rebuild does not ask there, and a Run that woke by such a value goes another way in it.
 */
import { types } from "node:util";

import type { Run, RunInfo } from "../temporal-stand-in.ts";

const refreshed: ReadonlySet<string | symbol> = new Set(["historyLength", "historySize", "continueAsNewSuggested"] satisfies (keyof RunInfo)[]);
const untold = (name: string): never => { throw new Error(`a condition read ${name}, which no job of the history told`); };

/** `run` as a condition finds it. */
export const lasting = (run: Run): Run => ({ ...run, get now() { return untold("the clock"); },
  info: new Proxy(run.info, { get: (of, name) => refreshed.has(name) ? untold(String(name)) : Reflect.get(of, name) as unknown }) });

/** `info` as the Workflow function gets it, a copy but for one from `lasting`. */
export const infoAsRead = (info: RunInfo): RunInfo => types.isProxy(info) ? info : { ...info };
