/** The page of a version's calls and callers: `DefinitionCallsResponse`. */
import type { EngineNumberedProcess } from "@bpmn-lean/platform-engine-gateway";
import { DamagedEntryKind, DefinitionEngineState, FailureDiagnosis, decodeDefinitionCallersCursor } from "@bpmn-lean/platform-contracts";
import type {
  DefinitionCallersResponse, DefinitionCallsResponse, HumanTaskCatalogBindingIdentityV1, PublicCalledProcess, PublicCallersInForce, PublicCallUpdate, PublicPart,
  PublicProcessVersion,
} from "@bpmn-lean/platform-contracts";

import { CalledWays, endOf, type CalledWay, type NumberedProcess } from "./called-ways.js";
import { versionKey } from "./contracts.js";
import type {
  CallerPlace, DefinitionCallRepository, DefinitionEngineRegistration, DefinitionEngineRegistrationRepository, DefinitionReference, DefinitionRepository, RegisteredFile, RegisteredProcesses, StoredCaller,
} from "./contracts.js";
import { damagedEntry, type PassOver } from "./damaged-entries.js";
import { NewestFiles } from "./newest-files.js";
import { PendingVersions } from "./pending-versions.js";

/** How many entries each list has. The callers in force go on behind a cursor; one beyond any other list is told as `more`. */
const listed = 50;
const listedOfAnUpdate = 20;

export type DefinitionCallOwners = Pick<DefinitionRepository, "get" | "listVersions"> & Pick<DefinitionEngineRegistrationRepository, "engineRegistration" | "pendingProcesses"> & DefinitionCallRepository;

/** Raised for a cursor that no answer gave. */
export class DefinitionCallersCursorError extends Error {}

/** The processes of a stored version's file, read from the file itself; `null` where it cannot be read as the platform is set up now. */
export type ReadDeclared = (reference: DefinitionReference) => Promise<readonly string[] | null>;

/**
 * What one stored version calls and who calls the processes of its file, in any version of them; `null` for a version not stored. It
 * reads and computes no more than it lists: any person opens this page, and the server has one thread for all of them. Only of a version
 * from before the store kept the processes of a file does it read the file: who calls a second one of them is known, but not its name.
 * A caller whose record is damaged is told to `passOver` and counted, since nobody may take the others for all.
 */
export async function readDefinitionCalls(owners: DefinitionCallOwners, reference: DefinitionReference, readDeclared: ReadDeclared, passOver: PassOver): Promise<DefinitionCallsResponse | null> {
  const { processId, version } = reference;
  if (await owners.get(reference) === null) return null;
  const registration = await owners.engineRegistration(reference);
  let hidesProcess = false;
  const pending = registration !== null ? null : new PendingVersions(await owners.pendingProcesses((damaged) => {
    hidesProcess ||= damaged.diagnosis === FailureDiagnosis.WaitingVersionNameless;
    passOver(damaged);
  }));
  const waits = pending?.waitsFor(processId, version) ?? null;
  const own = await owners.registeredProcesses(reference);
  const declared = pending !== null ? pending.unreadable(processId, version) === null ? pending.declaredBy(processId, version) : null : await declaredIn(reference, own, registration, readDeclared);
  const names = declared ?? declaredBy(processId, own);
  const newest = new NewestFiles(owners, passOver);
  const inForce = await readInForce(owners, names, null);
  const older = await owners.olderCallers(names, listed, passOver);
  const calls = own === null ? [] : callsOf(own);
  const file = own === null ? null : fileOf(own);
  if (file !== null) await newest.readCalledBy([file]);
  await newest.read([...names, ...calls.map(({ way }) => endOf(way).processId)]);

  const shownCalls = calls.slice(0, listed);
  const [callers, olderOnes] = [await waysOf(owners, names, inForce.callers, passOver), await waysOf(owners, names, older.callers, passOver)] as const;
  const named = await naming(owners, [...shownCalls.flatMap(({ way }) => way), ...[...callers, ...olderOnes].flatMap(({ ways }) => ways.flat())]);
  const waiting = pending?.waitingFor(processId, version) ?? [];
  return {
    processId, version,
    state: registration === null ? DefinitionEngineState.Pending : registration.state === "registered" ? DefinitionEngineState.Registered : DefinitionEngineState.Refused,
    refusal: registration?.state === "refused" ? { code: registration.code, evidence: registration.evidence ?? null } : waits === null ? pending?.refusal(processId, version) ?? null : null,
    waitsFor: waits === null ? null : { processId: waits.called, file: waits.by.processId, version: waits.by.version },
    ...pending !== null && (hidesProcess || await isHeldByDamage(owners, pending, reference, passOver)) ? { needsOperator: true } as const : {},
    pendingCallers: part(waiting.flatMap((one) => one.version === null ? [] : [{ processId: one.processId, version: one.version }]), listed),
    areProcessesKnown: declared !== null,
    numbers: own?.numbers.map((number) => ({ ...number, newest: Math.max(number.version, newest.newest(number.processId)?.version ?? 0) })) ?? [],
    calls: own !== null && own.calls === null ? null : {
      listed: shownCalls.map(({ caller, way }) => ({ caller: { ...caller, upload: reference }, path: way.map(named), available: newest.available(endOf(way)) })),
      more: calls.length - shownCalls.length,
      ...own === null || file === null ? noUpdate : updateOf(newest, file, opened(own), processId),
    },
    callersInForce: await callersPage(newest, inForce, callers, named),
    olderCallers: {
      listed: olderOnes.map(({ caller, ways }) => ({ caller: callerOf(caller), called: ways.map((way) => named(endOf(way))) })),
      more: Math.max(0, older.total - listed), ...lacks(Math.min(older.total, listed) - olderOnes.length),
    },
  };
}

/** Whether a version waits behind one that cannot be read, of its own process or of one that it waits for. The list of the waiting ones tells nothing of a version's own row. */
async function isHeldByDamage(owners: DefinitionCallOwners, pending: PendingVersions, reference: DefinitionReference, passOver: PassOver): Promise<boolean> {
  const way = pending.wayOf(reference);
  let isHeld = way.some((one) => pending.isBehindUnreadable(one));
  for (const { processId, version } of isHeld ? [] : way) {
    await owners.listVersions(processId, (damaged) => {
      const unreadable = damaged.entry?.version;
      isHeld ||= unreadable !== undefined && unreadable <= (version ?? Infinity) && pending.has(processId, unreadable);
      passOver(damaged);
    });
  }
  return isHeld;
}

/** The callers in force after `cursor`, in the order of `readDefinitionCalls`, whose first part it goes on with; `null` for a version not stored. */
export async function readDefinitionCallers(owners: DefinitionCallOwners, reference: DefinitionReference, cursor: string | null, readDeclared: ReadDeclared, passOver: PassOver): Promise<DefinitionCallersResponse | null> {
  if (await owners.get(reference) === null) return null;
  const { processId, version } = reference;
  const own = await owners.registeredProcesses(reference);
  const names = await declaredIn(reference, own, await owners.engineRegistration(reference), readDeclared) ?? declaredBy(processId, own);
  const inForce = await readInForce(owners, names, cursor === null ? null : placeOf(cursor));
  const newest = new NewestFiles(owners, passOver);
  await newest.read(names);
  const callers = await waysOf(owners, names, inForce.callers, passOver);
  const named = await naming(owners, callers.flatMap(({ ways }) => ways.flat()));
  return { processId, version, callersInForce: await callersPage(newest, inForce, callers, named) };
}

const declaredBy = (processId: string, own: RegisteredProcesses | null): readonly string[] => [...new Set([processId, ...own?.numbers.map((number) => number.processId) ?? []])];

/** The processes of the file of an answered version: what the store kept with it, or what the file tells of an earlier one that the engine took. */
async function declaredIn(
  reference: DefinitionReference, own: RegisteredProcesses | null, registration: DefinitionEngineRegistration | null, readDeclared: ReadDeclared,
): Promise<readonly string[] | null> {
  return own?.isWhole === true || registration?.state !== "registered" ? declaredBy(reference.processId, own) : await readDeclared(reference);
}

type OwnCall = Readonly<{ caller: NumberedProcess; way: CalledWay }>;

/** Each version that a process of the file calls itself or through other files. What it reaches through a neighbour is told as the neighbour's. */
function callsOf({ numbers, calls }: RegisteredProcesses): readonly OwnCall[] {
  const ways = new CalledWays(calls ?? []);
  const isOwn = (one: NumberedProcess): boolean => numbers.some(({ processId, version }) => processId === one.processId && version === one.version);
  return numbers.flatMap((caller) => ways.from(caller).filter(([first]) => !isOwn(first)).map((way) => ({ caller, way })));
}

/** A registered file with the ways of its calls. */
type OpenedFile = Readonly<{ numbers: readonly NumberedProcess[]; ways: CalledWays }>;
const opened = ({ numbers, calls }: RegisteredProcesses): OpenedFile => ({ numbers, ways: new CalledWays(calls ?? []) });

/** What deploying the file again as it is would change now, and what to deploy until everything that it reaches is the newest. */
function updateOf(newest: NewestFiles, file: RegisteredFile, { numbers, ways }: OpenedFile, processId: string): PublicCallUpdate {
  const { steps, cycle, isUnknown } = newest.stepsOf(file, processId);
  if (isUnknown) return unknownUpdate;
  return {
    changes: part(newest.changesOf(file, numbers.flatMap((number) => ways.from(number).map(endOf))), listedOfAnUpdate),
    steps: { ...part(steps, listedOfAnUpdate), cycle },
  };
}

function fileOf({ reference, numbers, calls }: RegisteredProcesses): RegisteredFile {
  const own = new Set(numbers.map(({ processId }) => processId));
  return { reference, declared: [...own], direct: (calls ?? []).filter(({ caller, within }) => !within && own.has(caller.processId)).map(({ called }) => called) };
}

type CallerWays = Readonly<{ caller: StoredCaller; file: OpenedFile; ways: readonly CalledWay[] }>;

/**
 * The ways from each caller to the processes `names`, from the calls stored with its file. The index that names the callers was made from
 * these calls, so a file that is missing or tells no such way is damaged like one that cannot be read. `passOver` is told of each one
 * that the answer lacks, of an unreadable one first by the store with its cause.
 */
async function waysOf(
  owners: Pick<DefinitionCallRepository, "registeredProcessesOf">, names: readonly string[], callers: readonly StoredCaller[], passOver: PassOver,
): Promise<readonly CallerWays[]> {
  const files = new Map(callers.map(({ file }) => [versionKey(file), file]));
  const stored = new Map((await owners.registeredProcessesOf([...files.values()], passOver)).map((registered) => [versionKey(registered.reference), opened(registered)]));
  return callers.flatMap((caller) => {
    const file = stored.get(versionKey(caller.file));
    const ways = file?.ways.from(caller).filter((way) => names.includes(endOf(way).processId)) ?? [];
    if (file !== undefined && ways.length > 0) return [{ caller, file, ways }];
    passOver(damagedEntry(DamagedEntryKind.CallsOfVersion, { process_id: caller.file.processId, version: caller.file.version }, new TypeError("the stored calls of a caller lack its call")));
    return [];
  });
}

const lacks = (count: number): Readonly<{ unnamed?: number }> => count > 0 ? { unnamed: count } : {};

/** One entry more than an answer lists tells whether there is a next part. */
async function readInForce(owners: DefinitionCallOwners, names: readonly string[], after: CallerPlace | null) {
  const { callers, total, behind } = await owners.callersInForce(names, after, listed + 1);
  const shown = callers.slice(0, listed);
  const last = shown.at(-1);
  return { callers: shown, total, behind, nextCursor: last === undefined || callers.length <= listed ? null : cursorAt(last) };
}

async function callersPage(
  newest: NewestFiles, { callers, ...counts }: Awaited<ReturnType<typeof readInForce>>, opened: readonly CallerWays[], named: Naming,
): Promise<PublicCallersInForce> {
  const behind = new Set(callers.filter(({ isBehind }) => isBehind).map(({ processId }) => processId));
  await newest.read(behind);
  await newest.readCalledBy([...behind].flatMap((processId) => newest.newest(processId)?.file ?? []));
  const isNewest = (way: CalledWay): number => newest.available(endOf(way)) === null ? 1 : 0;
  return {
    ...counts, ...lacks(callers.length - opened.length),
    listed: opened.flatMap(({ caller, file, ways }) => {
      const [oldest] = ways.toSorted((left, right) => isNewest(left) - isNewest(right) || endOf(left).version - endOf(right).version);
      if (oldest === undefined) return [];
      const inForce = behind.has(caller.processId) ? newest.newest(caller.processId)?.file : undefined;
      const update = inForce === undefined ? noUpdate : inForce === null ? unknownUpdate : updateOf(newest, inForce, file, caller.processId);
      return [{
        caller: callerOf(caller), path: oldest.map(named), available: newest.available(endOf(oldest)),
        ...update,
      }];
    }),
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

/**
 * The stored version whose file brought `called`, which the engine names with an open task, into the program of `hosting`; `null` where
 * the platform does not have that file. The calls stored with `hosting` name each file by its checksum, so two files under one number, as
 * after a store was put back to an older state, are never taken for each other, and a lost file is found under the number it has since
 * it was sent again. The process can be another one of the called file.
 */
export async function readCalledDefinition(
  owners: Pick<DefinitionRepository, "get"> & Pick<DefinitionCallRepository, "registeredProcesses" | "versionOfSource">,
  hosting: DefinitionReference, called: PublicCalledProcess,
): Promise<HumanTaskCatalogBindingIdentityV1 | null> {
  const files = ((await owners.registeredProcesses(hosting))?.calls ?? []).flatMap(({ called: { processId, version, deployedAs } }) =>
    deployedAs?.sourceSha256 === called.sourceSha256 ? [{ deployedAs, isNamed: processId === called.processId && version === called.version }] : []);
  const file = (files.find(({ isNamed }) => isNamed) ?? files[0])?.deployedAs;
  if (file === undefined) return null;
  const named = await owners.get({ processId: file.processId, version: file.version });
  const other = named?.source.sha256 === called.sourceSha256 ? null : await owners.versionOfSource(file.processId, called.sourceSha256);
  const stored = other === null ? named : await owners.get(other);
  return stored?.source.sha256 !== called.sourceSha256 ? null
    : { processId: stored.processId, version: stored.version, sourceSha256: stored.source.sha256, semanticProfile: stored.semanticProfile };
}

/**
 * As `readCalledDefinition`, for whoever keeps the answer: it throws while the platform has not stored yet what the engine told of
 * `hosting`. The engine has that version before, so an instance of it can run already.
 */
export async function readCalledDefinitionToKeep(
  owners: Parameters<typeof readCalledDefinition>[0] & Pick<DefinitionEngineRegistrationRepository, "listPendingEngineRegistrations">,
  hosting: DefinitionReference, called: PublicCalledProcess,
): Promise<HumanTaskCatalogBindingIdentityV1 | null> {
  const file = await readCalledDefinition(owners, hosting, called);
  if (file !== null) return file;
  if ((await owners.listPendingEngineRegistrations(hosting.processId)).some(({ version }) => version === hosting.version)) {
    throw new Error(`what version ${String(hosting.version)} of ${hosting.processId} calls is not stored yet`);
  }
  // It may have been stored between the two questions.
  return await readCalledDefinition(owners, hosting, called);
}

const noUpdate: PublicCallUpdate = { changes: { listed: [], more: 0 }, steps: { listed: [], more: 0, cycle: null } };
const unknownUpdate: PublicCallUpdate = { ...noUpdate, steps: { ...noUpdate.steps, isUnknown: true } };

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
