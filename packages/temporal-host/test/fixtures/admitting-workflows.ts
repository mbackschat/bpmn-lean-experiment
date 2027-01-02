/**
 * The host's process Workflow as a release would ship it that takes more than this one: its admission refuses nothing, and
 * its codec knows the field `later` of a program. A plain SDK Worker runs it.
 */
import { runProcess as run, type ProcessResult, type RunProcessArgs } from "@bpmn-lean/temporal-host/workflow";

import type { JsonValue } from "../../src/port.ts";

export function runProcess(args: RunProcessArgs): Promise<ProcessResult> {
  const { later: _later, ...program } = args.program as Readonly<Record<string, JsonValue>>;
  return run({ ...args, program }, { refused: null });
}
