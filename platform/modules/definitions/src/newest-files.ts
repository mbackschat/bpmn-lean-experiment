/** The files that calls reach now, what deploying one again would change, and which of them to deploy before a caller uses the newest version of everything. */
import type { PublicCallChange, PublicDeploymentStep, PublicFileCycle } from "@bpmn-lean/platform-contracts";

import type { NumberedProcess } from "./called-ways.js";
import { versionKey } from "./contracts.js";
import type { DefinitionCallRepository, NewestProcess, RegisteredFile } from "./contracts.js";
import type { PassOver } from "./damaged-entries.js";

/** `isUnknown` where the record of a file on the way is damaged, so that nobody can tell the steps. */
export type Steps = Readonly<{ steps: readonly PublicDeploymentStep[]; cycle: PublicFileCycle | null; isUnknown: boolean }>;

/**
 * Whether a file, or one that it leads to, calls something older than the newest, what keeps deployments from ending that, and the files
 * behind that it calls, each with the process that it is called for. `seenBy` is the last search that passed it.
 */
type Standing = { readonly file: RegisteredFile; readonly isUnknown: boolean; readonly isBehind: boolean; readonly cycle: PublicFileCycle | null; readonly behind: readonly (readonly [Standing, string])[]; seenBy: number };

export class NewestFiles {
  readonly #owners: Pick<DefinitionCallRepository, "newestProcesses" | "reachedByNewest">;
  readonly #newest = new Map<string, NewestProcess | null>();
  /** What the newest version of a process that a file calls reaches. */
  readonly #reached = new Map<string, readonly NumberedProcess[]>();
  readonly #standing = new Map<string, Standing>();
  /** The files on the way to the one being judged, by each process they declare: they are deployed after it. */
  readonly #later = new Map<string, RegisteredFile>();
  /** The calls from file to file on that way. */
  readonly #way: Readonly<{ processId: string; from: RegisteredFile; to: RegisteredFile }>[] = [];
  readonly #passOver: PassOver;
  #searches = 0;

  constructor(owners: Pick<DefinitionCallRepository, "newestProcesses" | "reachedByNewest">, passOver: PassOver) {
    this.#owners = owners;
    this.#passOver = passOver;
  }

  /** Reads the newest versions of `processIds`. */
  async read(processIds: Iterable<string>): Promise<void> {
    const asked = [...new Set(processIds)].filter((processId) => !this.#newest.has(processId));
    if (asked.length === 0) return;
    for (const processId of asked) this.#newest.set(processId, null);
    for (const newest of await this.#owners.newestProcesses(asked, this.#passOver)) this.#newest.set(newest.processId, newest);
  }

  /** Reads what `changesOf` and `stepsOf` need of these files: the newest versions of all that they call, themselves and through others, one question for each step of the way. */
  async readCalledBy(files: readonly RegisteredFile[]): Promise<void> {
    const direct = [...new Set(files.flatMap((file) => (file.direct ?? []).map(({ processId }) => processId)))];
    if (direct.length > 0) {
      for (const [by, ways] of Map.groupBy(await this.#owners.reachedByNewest(direct), (one) => one.by)) this.#reached.set(by, ways.map(({ reached }) => reached));
    }
    const read = new Set<string>();
    for (let next = files; next.length > 0;) {
      const called = new Set(next.flatMap(({ direct }) => (direct ?? []).map(({ processId }) => processId)).filter((processId) => !read.has(processId)));
      for (const processId of called) read.add(processId);
      await this.read(called);
      next = [...called].flatMap((processId) => this.newest(processId)?.file ?? []);
    }
  }

  newest(processId: string): NewestProcess | null {
    return this.#newest.get(processId) ?? null;
  }

  /** The newest number of a called process where that is later than the called one. */
  available({ processId, version }: NumberedProcess): number | null {
    const newest = this.newest(processId)?.version ?? 0;
    return newest > version ? newest : null;
  }

  /** What `file`, which reaches `now`, would call instead if it were deployed again as it is, and nothing else before it. */
  changesOf({ direct }: RegisteredFile, now: readonly NumberedProcess[]): readonly PublicCallChange[] {
    const from = numbersOf(now);
    const to = numbersOf((direct ?? []).flatMap((called) => [this.newest(called.processId) ?? called, ...this.#reached.get(called.processId) ?? []]));
    return [...new Set([...from.keys(), ...to.keys()])].sort((left, right) => left < right ? -1 : 1)
      .map((processId) => ({ processId, from: from.get(processId) ?? [], to: to.get(processId) ?? [] }))
      .filter((change) => change.from.length !== change.to.length || change.from.some((version, at) => version !== change.to[at]));
  }

  /**
   * The files to deploy in this order until `file`, meant for its process `processId`, reaches the newest of everything: a called file
   * goes before its caller, since a version calls for good what was the newest when it was deployed. No order does that where one of
   * them calls a process that comes with a file deployed after it.
   */
  stepsOf(file: RegisteredFile, processId: string): Steps {
    const standing = this.#standingOf(file);
    if (standing.isBehind && standing.cycle !== null) return { steps: [], cycle: standing.cycle, isUnknown: false };
    if (standing.isUnknown || !standing.isBehind) return { steps: [], cycle: null, isUnknown: standing.isUnknown };
    const steps: PublicDeploymentStep[] = [];
    const search = this.#searches += 1;
    const visit = (each: Standing, meant: string): void => {
      if (each.seenBy === search) return;
      each.seenBy = search;
      for (const [called, name] of each.behind) visit(called, name);
      steps.push({ processId: meant, file: each.file.reference.processId });
    };
    visit(standing, processId);
    return { steps, cycle: null, isUnknown: false };
  }

  #standingOf(file: RegisteredFile): Standing {
    const key = versionKey(file.reference);
    const known = this.#standing.get(key);
    if (known !== undefined) return known;
    const own = file.declared.filter((processId) => !this.#later.has(processId));
    for (const processId of own) this.#later.set(processId, file);
    let [isBehind, isUnknown] = [false, false];
    let cycle: PublicFileCycle | null = null;
    const behind = new Map<Standing, string>();
    for (const called of file.direct ?? []) {
      isBehind ||= this.available(called) !== null;
      const later = this.#later.get(called.processId);
      if (later !== undefined) {
        const closing = { processId: called.processId, from: file, to: later };
        const round = [...this.#way.slice(this.#way.findIndex(({ from }) => from === later)), closing];
        // The engine takes no process that is called again by one it calls, so some file of the round has more than one.
        const { processId, from, to } = round.find((each) => each.to.declared.length > 1) ?? closing;
        cycle ??= { processId, file: to.reference.processId, calledFrom: from.reference.processId };
        continue;
      }
      const newest = this.newest(called.processId);
      if (newest === null) continue;
      if (newest.file === null) {
        isUnknown = true;
        continue;
      }
      this.#way.push({ processId: called.processId, from: file, to: newest.file });
      const beyond = this.#standingOf(newest.file);
      this.#way.pop();
      cycle ??= beyond.cycle;
      isUnknown ||= beyond.isUnknown;
      if (!beyond.isBehind) continue;
      isBehind = true;
      if (!behind.has(beyond)) behind.set(beyond, called.processId);
    }
    for (const processId of own) this.#later.delete(processId);
    const standing: Standing = { file, isUnknown, isBehind, cycle, behind: [...behind], seenBy: 0 };
    this.#standing.set(key, standing);
    return standing;
  }
}

/** The numbers of each process in ascending order, each once. */
function numbersOf(versions: readonly NumberedProcess[]): ReadonlyMap<string, readonly number[]> {
  return new Map([...Map.groupBy(versions, ({ processId }) => processId)]
    .map(([processId, held]) => [processId, [...new Set(held.map(({ version }) => version))].sort((left, right) => left - right)]));
}
