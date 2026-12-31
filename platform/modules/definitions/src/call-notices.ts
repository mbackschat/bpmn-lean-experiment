import type { DefinitionCall, EngineNumberedProcess, RegisteredDefinition } from "@bpmn-lean/platform-engine-gateway";

import type { DefinitionNotice } from "./contracts.js";

/** How many called versions one notice names; the page of the version lists them. */
const namedCalls = 10;

/** What the sender of a file is told of the versions that its calls reach for good; the page words each `code`. */
export function callNotices(registered: RegisteredDefinition | null): readonly DefinitionNotice[] {
  const own = new Set(registered?.numbers.map(({ processId }) => processId));
  const byCaller = Map.groupBy((registered?.calls ?? []).filter(({ caller }) => own.has(caller.processId)), ({ caller }) => `${caller.processId} version ${String(caller.version)}`);
  return [...byCaller].map(([caller, calls]) => ({ code: "platform.calls", element: caller, detail: calledVersions(calls) }));
}

function calledVersions(calls: readonly DefinitionCall[]): string {
  const called = [...new Set(calls.map(({ called: one }) => numberedName(one)))];
  const more = called.length - namedCalls;
  return new Intl.ListFormat("en").format(more <= 0 ? called : [...called.slice(0, namedCalls), `${String(more)} more`]);
}

/** A process by the engine's number, with the number of the file sent to this platform where the two differ. */
export function numberedName({ processId, version, deployedAs }: EngineNumberedProcess): string {
  const upload = deployedAs === null || (deployedAs.processId === processId && deployedAs.version === version) ? ""
    : deployedAs.processId === processId ? ` (your upload ${String(deployedAs.version)})` : ` (your upload ${String(deployedAs.version)} of ${deployedAs.processId})`;
  return `${processId} version ${String(version)}${upload}`;
}
