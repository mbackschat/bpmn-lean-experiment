import { setImmediate } from "node:timers/promises";

import { readStepsOfFile } from "@bpmn-lean/platform-bpmn-definition-projection";
import type { StepsOfFile } from "@bpmn-lean/platform-bpmn-definition-projection";
import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import { instanceCallsWithin } from "@bpmn-lean/platform-engine-gateway";

import type { NumberedProcess } from "./called-ways.js";
import { DefinitionArtifactIntegrityError, versionKey } from "./contracts.js";
import type { DefinitionCallRepository, DefinitionReference, DefinitionRepository, ExactArtifactStore } from "./contracts.js";
import { readRetainedDefinitionSource } from "./definition-artifacts.js";
import { readCalledDefinition } from "./definition-calls.js";

/** A version with its file, since another file can stand under the number after the store was put back to an older state. */
type ExactDefinition = DefinitionReference & Readonly<{ sourceSha256: string }>;

/** One step of an instance that `definition` started, in that instance or in one that it called. */
export type StepOfInstance = Readonly<{
  definition: DefinitionReference & Readonly<{ source: Readonly<{ sha256: string }> }>;
  hostingProcessInstanceId: string;
  processInstanceId: string;
  elementId: string;
}>;

/** The name of a step, `null` for one that has none, or why nobody can tell it: its file is not read yet, or it is lost. */
export type StepName = Readonly<{ name: string | null }> | Readonly<{ unknown: "notYet" | "lost" }>;

/** How many characters of identifiers and names are held, so that the next reading of a list parses no file. */
const heldCharacters = 20_000_000;
/** What an entry of a map takes besides its texts, as characters. */
const entryCharacters = 50;
const heldCalledProcesses = 10_000;

/** How long an answer waits for the names, however often it asks. What is not read by then is read on, for a later look. */
const waitMs = 2_000;

/** How long no look waits, and none asks the store, after it failed or did not answer in time. */
const pauseMs = 10_000;

/** How long a file whose steps nobody can tell is not tried again. */
const unknownHeldMs = 10 * 60_000;

/** The names of steps, from the files that the processes of their instances came with. */
export class DefinitionStepNameService {
  readonly #files: Kept<StepsOfFile>;
  /** Which stored version a called process came with, by the hosting version and the Calls that lead to it. */
  readonly #called: Kept<ExactDefinition>;
  readonly #toldDamaged = new Set<string>();
  #isAwayTold = false;
  #pausedUntilMs = -Infinity;
  readonly #nowMs: () => number;

  constructor(private readonly dependencies: Readonly<{
    repository: Pick<DefinitionRepository, "get"> & Pick<DefinitionCallRepository, "registeredProcesses" | "versionOfSource">;
    artifacts: ExactArtifactStore;
    reportFailure(failure: DiagnosedFailure): void;
    waitMs?: number;
    nowMs?: () => number;
  }>) {
    this.#nowMs = dependencies.nowMs ?? Date.now;
    this.#files = new Kept(heldCharacters, charactersOf, this.#nowMs);
    this.#called = new Kept(heldCalledProcesses, () => 1, this.#nowMs);
  }

  /** Reads the names for one answer, whose questions together wait no longer than one. */
  forAnswer(): Readonly<{ stepNames(steps: readonly StepOfInstance[]): Promise<readonly StepName[]> }> {
    const wait = new OneWait(this.dependencies.waitMs ?? waitMs);
    return { stepNames: async (steps) => await this.#stepNames(steps, wait) };
  }

  async #stepNames(steps: readonly StepOfInstance[], wait: OneWait): Promise<readonly StepName[]> {
    const names: StepName[] = steps.map(() => ({ unknown: "notYet" }));
    const entries = steps.map(({ definition: { processId, version, source }, hostingProcessInstanceId, processInstanceId, elementId }, index) => ({
      index, elementId, definition: { processId, version, sourceSha256: source.sha256 }, calls: instanceCallsWithin(hostingProcessInstanceId, processInstanceId),
    }));
    const places = Map.groupBy(entries, ({ definition, calls }) => JSON.stringify([keyOf(definition), calls]));
    const tell = (place: string, file: StepsOfFile | null): void => {
      for (const { index, elementId } of places.get(place) ?? []) names[index] = file === null ? { unknown: "lost" } : { name: file.names.get(elementId) ?? null };
    };
    const unread: Place[] = [];
    for (const [key, [entry]] of places) {
      const place = { key, definition: entry!.definition, calls: entry!.calls };
      const file = this.#heldFileOf(place);
      if (file === undefined) unread.push(place);
      else tell(key, file);
    }
    if (unread.length > 0 && this.#nowMs() >= this.#pausedUntilMs && !await wait.for(this.#read(unread, tell))) this.#pause();
    return [...names];
  }

  /** The file of the process at the place if it was read before, `null` where nobody can tell it. */
  #heldFileOf({ key, definition, calls }: Place): StepsOfFile | null | undefined {
    if (calls === null) return null;
    const version = calls.length === 0 ? definition : this.#called.held(key);
    return version === null || version === undefined ? version : this.#files.held(keyOf(version));
  }

  async #read(places: readonly Place[], tell: (place: string, file: StepsOfFile | null) => void): Promise<void> {
    let isAway = false;
    for (const { key, definition, calls } of places) {
      if (calls === null) continue;
      try {
        const version = calls.length === 0 ? definition : await this.#called.get(key, async () => await this.#versionBehind(definition, calls));
        tell(key, version === null ? null : await this.#stepsOf(version));
      } catch (cause: unknown) {
        isAway = true;
        this.#pause();
        this.#tellAway(cause);
      }
    }
    if (isAway) return;
    this.#isAwayTold = false;
    this.#pausedUntilMs = -Infinity;
  }

  #pause(): void {
    this.#pausedUntilMs = this.#nowMs() + pauseMs;
  }

  /** The version whose file has the process behind `calls`, the first of which is in the file of `hosting`, whose stored calls say which version each one runs. */
  async #versionBehind(hosting: ExactDefinition, calls: readonly string[]): Promise<ExactDefinition | null> {
    const { repository } = this.dependencies;
    if ((await repository.get(hosting))?.source.sha256 !== hosting.sourceSha256) return null;
    const registered = await repository.registeredProcesses(hosting);
    let version: ExactDefinition = hosting;
    let process: NumberedProcess | undefined = registered?.numbers.find(({ processId }) => processId === hosting.processId);
    for (const call of calls) {
      const caller = process;
      const bound = registered?.calls?.find((each) => each.element === call && each.caller.processId === caller?.processId && each.caller.version === caller.version);
      process = bound?.called;
      if (bound === undefined) {
        // Of a version from before the store kept the calls only the file tells one, and only one that stays within it.
        const file = await this.#stepsOf(version);
        if (file?.processes.has(file.calls.get(call) ?? "") !== true) return null;
      } else if (!bound.within) {
        const { processId, version: number, deployedAs } = bound.called;
        const stored = deployedAs === null ? null : await readCalledDefinition(repository, hosting, { processId, version: number, sourceSha256: deployedAs.sourceSha256 });
        if (stored === null) return null;
        version = stored;
      }
    }
    return version;
  }

  #stepsOf(reference: ExactDefinition): Promise<StepsOfFile | null> {
    return this.#files.get(keyOf(reference), async () => await this.#readFile(reference));
  }

  async #readFile(reference: ExactDefinition): Promise<StepsOfFile | null> {
    const { repository, artifacts } = this.dependencies;
    const named = await repository.get(reference);
    const other = named?.source.sha256 === reference.sourceSha256 ? null : await repository.versionOfSource(reference.processId, reference.sourceSha256);
    const definition = other === null ? named : await repository.get(other);
    if (definition?.source.sha256 !== reference.sourceSha256) return this.#tellDamaged(reference, new Error("the file of an open instance is not stored"));
    try {
      const { bytes } = await readRetainedDefinitionSource(artifacts, definition);
      // Parsing keeps the server's one thread, so whoever waits for something else gets a turn before each file.
      await setImmediate();
      return await stepsIn(bytes);
    } catch (error: unknown) {
      if (error instanceof DefinitionArtifactIntegrityError || error instanceof UnreadableFileError) return this.#tellDamaged(reference, error);
      throw error;
    }
  }

  /** Told once for a file, since a list is read every few seconds. */
  #tellDamaged(reference: ExactDefinition, cause: unknown): null {
    const file = keyOf(reference);
    if (!this.#toldDamaged.has(file)) {
      this.#toldDamaged.add(file);
      this.dependencies.reportFailure(new DiagnosedFailure(FailureDiagnosis.StepNamesUnreadable, { cause }));
    }
    return null;
  }

  /** Told once for each time that the store is away. */
  #tellAway(cause: unknown): void {
    if (this.#isAwayTold) return;
    this.#isAwayTold = true;
    this.dependencies.reportFailure(new DiagnosedFailure(FailureDiagnosis.StepNamesUnreadable, { cause }));
  }
}

/** A process of an instance, under the key of the Calls that lead to it, which are `null` where its identity does not tell them. */
type Place = Readonly<{ key: string; definition: ExactDefinition; calls: readonly string[] | null }>;

class UnreadableFileError extends Error {}

/** One time to wait, which begins with the first question and is shared by all later ones. */
class OneWait {
  #end: Readonly<{ timer: NodeJS.Timeout; over: Promise<false> }> | undefined;

  constructor(private readonly ms: number) {}

  /** Whether `reading` ended before the time was over. */
  async for(reading: Promise<void>): Promise<boolean> {
    this.#end ??= this.#begin();
    const { timer, over } = this.#end;
    timer.ref();
    const isRead = await Promise.race([reading.then(() => true), over]);
    // It must not keep a server from ending that has answered.
    timer.unref();
    return isRead;
  }

  #begin(): Readonly<{ timer: NodeJS.Timeout; over: Promise<false> }> {
    const { promise: over, resolve } = Promise.withResolvers<false>();
    return { timer: setTimeout(() => { resolve(false); }, this.ms), over };
  }
}

const keyOf = (definition: ExactDefinition): string => JSON.stringify([versionKey(definition), definition.sourceSha256]);

async function stepsIn(bytes: Uint8Array): Promise<StepsOfFile> {
  try {
    return await readStepsOfFile(new TextDecoder("utf-8", { fatal: true }).decode(bytes));
  } catch (cause: unknown) {
    throw new UnreadableFileError("a stored BPMN file cannot be read", { cause });
  }
}

function charactersOf({ names, calls }: StepsOfFile): number {
  return [...names, ...calls].reduce((sum, [id, text]) => sum + entryCharacters + id.length + text.length, entryCharacters);
}

type KeptEntry<Value> = { readonly value: Promise<Value | null>; read?: Value | null; until: number; size: number };

/** What was read, up to `maximum` by `sizeOf`, after which what nobody asked for the longest goes. What failed is not kept, and what nobody can tell for a while. */
class Kept<Value> {
  readonly #entries = new Map<string, KeptEntry<Value>>();
  #size = 0;

  constructor(private readonly maximum: number, private readonly sizeOf: (value: Value) => number, private readonly now: () => number) {}

  /** What was read, `undefined` for what was not or is still being read. */
  held(key: string): Value | null | undefined {
    return this.#kept(key)?.read;
  }

  #kept(key: string): KeptEntry<Value> | undefined {
    const kept = this.#entries.get(key);
    if (kept === undefined || this.now() >= kept.until) return undefined;
    this.#entries.delete(key);
    this.#entries.set(key, kept);
    return kept;
  }

  get(key: string, read: () => Promise<Value | null>): Promise<Value | null> {
    const kept = this.#kept(key);
    if (kept !== undefined) return kept.value;
    const entry: KeptEntry<Value> = { value: read(), until: Infinity, size: 0 };
    this.#entries.set(key, entry);
    entry.value.then((value) => {
      entry.read = value;
      if (value === null) entry.until = this.now() + unknownHeldMs;
      else this.#grow(entry, this.sizeOf(value));
    }, () => { if (this.#entries.get(key) === entry) this.#entries.delete(key); });
    return entry.value;
  }

  #grow(entry: { size: number }, size: number): void {
    entry.size = size;
    this.#size += size;
    for (const [key, oldest] of this.#entries) {
      if (this.#size <= this.maximum) return;
      // One that is still being read has no size yet and would grow outside.
      if (oldest === entry || oldest.size === 0) continue;
      this.#entries.delete(key);
      this.#size -= oldest.size;
    }
  }
}
