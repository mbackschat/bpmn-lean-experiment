/** The page of a version's calls and callers: `DefinitionCallsResponse`. */
import type { EngineNumberedProcess } from "@bpmn-lean/platform-engine-gateway";
import { DefinitionEngineState, decodeDefinitionCallersCursor } from "@bpmn-lean/platform-contracts";
import type {
  DefinitionCallersResponse, DefinitionCallsResponse, HumanTaskCatalogBindingIdentityV1, PublicCallChange, PublicCalledProcess, PublicCallersInForce, PublicDeploymentSteps, PublicPart,
  PublicProcessVersion,
} from "@bpmn-lean/platform-contracts";

import { CalledWays, endOf, type CalledWay, type NumberedProcess } from "./called-ways.js";
import { versionKey } from "./contracts.js";
import type {
  CallerInForce, CallerPlace, DefinitionCallRepository, DefinitionEngineRegistrationRepository, DefinitionReference, DefinitionRepository, RegisteredFile, RegisteredProcesses, StoredCaller,
} from "./contracts.js";
import { NewestFiles, type Steps } from "./newest-files.js";
import { PendingVersions } from "./pending-versions.js";

/** How many entries each list has. The callers in force go on behind a cursor; one beyond any other list is told as `more`. */
const listed = 50;
const listedOfAnUpdate = 20;

export type DefinitionCallOwners = Pick<DefinitionRepository, "get"> & Pick<DefinitionEngineRegistrationRepository, "engineRegistration" | "pendingProcesses"> & DefinitionCallRepository;

/** Raised for a cursor that no answer gave. */
export class DefinitionCallersCursorError extends Error {}

/**
 * What one stored version calls and who calls the processes of its file, in any version of them; `null` for a version not stored. It
 * reads and computes no more than it lists: any person opens this page, and the server has one thread for all of them.
 */
export async function readDefinitionCalls(owners: DefinitionCallOwners, reference: DefinitionReference): Promise<DefinitionCallsResponse | null> {
  const { processId, version } = reference;
  if (await owners.get(reference) === null) return null;
  const registration = await owners.engineRegistration(reference);
  const pending = registration === null ? new PendingVersions(await owners.pendingProcesses()) : null;
  const waits = pending?.waitsFor(processId, version) ?? null;
  const own = await owners.registeredProcesses(reference);
  const names = pending?.declaredBy(processId, version) ?? declaredBy(processId, own);
  const newest = new NewestFiles(owners);
  const inForce = await owners.callersInForce(names, null, listed);
  const older = await owners.olderCallers(names, listed);
  const calls = own === null ? [] : callsOf(own);
  const update = own === null ? null : await updateOf(owners, newest, own);
  await newest.read([...names, ...calls.map(({ way }) => endOf(way).processId)]);

  const shownCalls = calls.slice(0, listed);
  const callers = await waysOf(owners, names, [...inForce.callers, ...older.callers]);
  const named = await naming(owners, [...shownCalls.flatMap(({ way }) => way), ...callers.flatMap(({ ways }) => ways.flat())]);
  const waiting = pending?.waitingFor(processId, version) ?? [];
  return {
    processId, version,
    state: registration === null ? DefinitionEngineState.Pending : registration.state === "registered" ? DefinitionEngineState.Registered : DefinitionEngineState.Refused,
    refusal: registration?.state === "refused" ? { code: registration.code, evidence: null } : waits === null ? pending?.refusal(processId, version) ?? null : null,
    waitsFor: waits === null ? null : { processId: waits.called, file: waits.by.processId, version: waits.by.version },
    pendingCallers: part(waiting.flatMap((one) => one.version === null ? [] : [{ processId: one.processId, version: one.version }]), listed),
    numbers: own?.numbers.map((number) => ({ ...number, newest: Math.max(number.version, newest.newest(number.processId)?.version ?? 0) })) ?? [],
    calls: own !== null && own.calls === null ? null : {
      listed: shownCalls.map(({ caller, way }) => ({ caller: { ...caller, upload: reference }, path: way.map(named), available: newest.available(endOf(way)) })),
      more: calls.length - shownCalls.length,
      changes: part(update?.changes ?? [], listedOfAnUpdate), steps: stepsPart(update ?? { steps: [], cycle: null }),
    },
    callersInForce: await callersPage(newest, inForce, callers, named),
    olderCallers: {
      listed: callers.slice(inForce.callers.length).map(({ caller, ways }) => ({ caller: callerOf(caller), called: ways.map((way) => named(endOf(way))) })),
      more: older.total - older.callers.length,
    },
  };
}

/** The callers in force after `cursor`, in the order of `readDefinitionCalls`, whose first part it goes on with; `null` for a version not stored. */
export async function readDefinitionCallers(owners: DefinitionCallOwners, reference: DefinitionReference, cursor: string | null): Promise<DefinitionCallersResponse | null> {
  if (await owners.get(reference) === null) return null;
  const { processId, version } = reference;
  const names = declaredBy(processId, await owners.registeredProcesses(reference));
  const inForce = await owners.callersInForce(names, cursor === null ? null : placeOf(cursor), listed);
  const newest = new NewestFiles(owners);
  await newest.read(names);
  const callers = await waysOf(owners, names, inForce.callers);
  const named = await naming(owners, callers.flatMap(({ ways }) => ways.flat()));
  return { processId, version, callersInForce: await callersPage(newest, inForce, callers, named) };
}

const declaredBy = (processId: string, own: RegisteredProcesses | null): readonly string[] => [...new Set([processId, ...own?.numbers.map((number) => number.processId) ?? []])];

type OwnCall = Readonly<{ caller: NumberedProcess; way: CalledWay }>;

/** Each version that a process of the file calls itself or through other files. What it reaches through a neighbour is told as the neighbour's. */
function callsOf({ numbers, calls }: RegisteredProcesses): readonly OwnCall[] {
  const ways = new CalledWays(calls ?? []);
  const isOwn = (one: NumberedProcess): boolean => numbers.some(({ processId, version }) => processId === one.processId && version === one.version);
  return numbers.flatMap((caller) => ways.from(caller).filter(([first]) => !isOwn(first)).map((way) => ({ caller, way })));
}

/** What deploying the file again as it is would change now, and what to deploy until everything that it reaches is the newest. */
async function updateOf(owners: DefinitionCallOwners, newest: NewestFiles, { reference, numbers, calls }: RegisteredProcesses): Promise<Steps & Readonly<{ changes: readonly PublicCallChange[] }>> {
  const own = new Set(numbers.map(({ processId }) => processId));
  const direct = (calls ?? []).filter(({ caller, within }) => !within && own.has(caller.processId)).map(({ called }) => called);
  const file: RegisteredFile = { reference, declared: [...own], direct };
  await newest.readCalledBy([file]);
  const names = [...new Set(direct.map(({ processId }) => processId))];
  const ways = new CalledWays(calls ?? []);
  const now = numbersOf(numbers.flatMap((number) => ways.from(number).map(endOf)));
  const then = numbersOf([...direct.map((called) => newest.newest(called.processId) ?? called), ...await owners.reachedByNewest(names)]);
  const changes = [...new Set([...now.keys(), ...then.keys()])].sort((left, right) => left < right ? -1 : 1)
    .map((processId) => ({ processId, from: now.get(processId) ?? [], to: then.get(processId) ?? [] }))
    .filter(({ from, to }) => from.length !== to.length || from.some((version, at) => version !== to[at]));
  return { ...newest.stepsOf(file, reference.processId), changes };
}

type CallerWays = Readonly<{ caller: StoredCaller; ways: readonly CalledWay[] }>;

/** The ways from each caller to the processes `names`, from the calls stored with its file. */
async function waysOf(owners: Pick<DefinitionCallRepository, "registeredProcessesOf">, names: readonly string[], callers: readonly StoredCaller[]): Promise<readonly CallerWays[]> {
  const files = new Map(callers.map(({ file }) => [versionKey(file), file]));
  const stored = new Map((await owners.registeredProcessesOf([...files.values()])).map(({ reference, calls }) => [versionKey(reference), new CalledWays(calls ?? [])]));
  return callers.map((caller) => ({ caller, ways: stored.get(versionKey(caller.file))?.from(caller).filter((way) => names.includes(endOf(way).processId)) ?? [] }));
}

async function callersPage(
  newest: NewestFiles, { callers, total, behind }: Readonly<{ callers: readonly CallerInForce[]; total: number; behind: number }>, ways: readonly CallerWays[], named: Naming,
): Promise<PublicCallersInForce> {
  await newest.read(callers.filter(({ isBehind }) => isBehind).map(({ processId }) => processId));
  await newest.readCalledBy(callers.flatMap(({ processId, isBehind }) => isBehind ? newest.newest(processId)?.file ?? [] : []));
  const last = callers.at(-1);
  return {
    listed: callers.flatMap((caller, at) => {
      const isNewest = (way: CalledWay): number => newest.available(endOf(way)) === null ? 1 : 0;
      const [oldest] = ways[at]!.ways.toSorted((left, right) => isNewest(left) - isNewest(right) || endOf(left).version - endOf(right).version);
      if (oldest === undefined) return [];
      const file = caller.isBehind ? newest.newest(caller.processId)?.file : undefined;
      return [{
        caller: callerOf(caller), path: oldest.map(named), available: newest.available(endOf(oldest)),
        steps: stepsPart(file === undefined ? { steps: [], cycle: null } : newest.stepsOf(file, caller.processId)),
      }];
    }),
    total, behind,
    nextCursor: last === undefined || callers.length < listed ? null : cursorAt(last),
  };
}

const callerOf = ({ processId, version, file }: StoredCaller): PublicProcessVersion => ({ processId, version, upload: file });

const cursorPrefix = "v1.";
const cursorAt = ({ processId, isBehind }: CallerPlace): string => cursorPrefix + Buffer.from(JSON.stringify([isBehind, processId]), "utf8").toString("base64url");

function placeOf(cursor: string): CallerPlace {
  let read: unknown = null;
  try {
    read = JSON.parse(Buffer.from(decodeDefinitionCallersCursor(cursor).slice(cursorPrefix.length), "base64url").toString("utf8"));
  } catch {
    // Whatever cannot be read is judged below with what can.
  }
  if (!Array.isArray(read) || read.length !== 2 || typeof read[0] !== "boolean" || typeof read[1] !== "string" || read[1].length === 0 || !read[1].isWellFormed()) throw new DefinitionCallersCursorError();
  return { isBehind: read[0], processId: read[1] };
}

/** The numbers of each process in ascending order, each once. */
function numbersOf(versions: readonly NumberedProcess[]): ReadonlyMap<string, readonly number[]> {
  return new Map([...Map.groupBy(versions, ({ processId }) => processId)]
    .map(([processId, held]) => [processId, [...new Set(held.map(({ version }) => version))].sort((left, right) => left - right)]));
}

/**
 * The stored version whose file brought `called`, which the engine names with an open task, into the program of `hosting`; `null` where
 * the platform does not have that file. The calls stored with `hosting` name each file by its checksum, so two files under one number, as
 * after a store was put back to an older state, are never taken for each other. The process can be another one of the called file.
 */
export async function readCalledDefinition(
  owners: Pick<DefinitionRepository, "get"> & Pick<DefinitionCallRepository, "registeredProcesses">,
  hosting: DefinitionReference, called: PublicCalledProcess,
): Promise<HumanTaskCatalogBindingIdentityV1 | null> {
  const files = ((await owners.registeredProcesses(hosting))?.calls ?? []).flatMap(({ called: { processId, version, deployedAs } }) =>
    deployedAs?.sourceSha256 === called.sourceSha256 ? [{ deployedAs, isNamed: processId === called.processId && version === called.version }] : []);
  const file = (files.find(({ isNamed }) => isNamed) ?? files[0])?.deployedAs;
  const stored = file === undefined ? null : await owners.get({ processId: file.processId, version: file.version });
  return stored?.source.sha256 !== called.sourceSha256 ? null
    : { processId: stored.processId, version: stored.version, sourceSha256: stored.source.sha256, semanticProfile: stored.semanticProfile };
}

const stepsPart = ({ steps, cycle }: Steps): PublicDeploymentSteps => ({ ...part(steps, listedOfAnUpdate), cycle });

const part = <Entry>(entries: readonly Entry[], count: number): PublicPart<Entry> => ({ listed: entries.slice(0, count), more: Math.max(0, entries.length - count) });

type Naming = (process: EngineNumberedProcess) => PublicProcessVersion;

/** Names each process by the version of this platform that it came with, where this platform has that very file. */
async function naming(owners: Pick<DefinitionCallRepository, "storedSources">, processes: readonly EngineNumberedProcess[]): Promise<Naming> {
  const asked = new Map(processes.flatMap(({ deployedAs }) => deployedAs === null ? [] : [[versionKey(deployedAs), { processId: deployedAs.processId, version: deployedAs.version }] as const]));
  const stored = await owners.storedSources([...asked.values()]);
  return ({ processId, version, deployedAs }) => {
    const sha256 = deployedAs === null ? undefined : stored.get(versionKey(deployedAs));
    const isStored = deployedAs !== null && sha256 !== undefined && deployedAs.sourceSha256 === sha256;
    return { processId, version, upload: isStored ? { processId: deployedAs.processId, version: deployedAs.version } : null };
  };
}
