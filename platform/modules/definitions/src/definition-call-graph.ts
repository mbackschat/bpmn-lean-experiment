/** What versions call, who calls them and what deploying them again would change, from the registered versions alone. */
import type { DefinitionCall, EngineNumberedProcess } from "@bpmn-lean/platform-engine-gateway";
import type { PublicCallChange, PublicDeploymentStep } from "@bpmn-lean/platform-contracts";

import type { RegisteredProcesses } from "./contracts.js";

export type CallWay = Readonly<{ path: readonly EngineNumberedProcess[]; available: number | null }>;
export type CallUpdate = Readonly<{ changes: readonly PublicCallChange[]; steps: readonly PublicDeploymentStep[] }>;
export type CallerInForce = CallWay & CallUpdate & Readonly<{ caller: EngineNumberedProcess }>;
export type OlderCaller = Readonly<{ caller: EngineNumberedProcess; called: readonly EngineNumberedProcess[] }>;

type Newest = Readonly<{ version: number; holder: RegisteredProcesses }>;

const identity = ({ processId, version }: Pick<EngineNumberedProcess, "processId" | "version">): string => JSON.stringify([processId, version]);
const byText = (left: string, right: string): number => left < right ? -1 : left > right ? 1 : 0;

/** `newest` holds every version that has the engine's highest number of a process of its file (`newestProcesses`). */
export class CallGraph {
  readonly #newest = new Map<string, Newest>();

  constructor(newest: readonly RegisteredProcesses[]) {
    for (const holder of newest) {
      for (const { processId, version } of holder.numbers) {
        if (version >= (this.#newest.get(processId)?.version ?? 0)) this.#newest.set(processId, { version, holder });
      }
    }
  }

  newestNumber(processId: string): number | null {
    return this.#newest.get(processId)?.version ?? null;
  }

  /** Each called version once, with the first way to it: what the file itself calls comes first, and what each of those calls after them. */
  calledBy({ numbers, calls }: RegisteredProcesses): readonly CallWay[] {
    const ways = new Map<string, readonly EngineNumberedProcess[]>();
    for (const own of numbers) this.#waysFrom(own, calls ?? [], ways);
    return [...ways.values()].map((path) => this.#way(path));
  }

  /**
   * What deploying the file of `version` again as it is would change now, and which files to deploy in which order until everything it
   * reaches is the newest. A called process goes before its caller, since a version calls for good what was the newest when it was deployed.
   */
  update({ reference, numbers, calls }: RegisteredProcesses): CallUpdate {
    const own = new Set(numbers.map(({ processId }) => processId));
    const direct = [...new Set((calls ?? []).filter(({ caller }) => own.has(caller.processId)).map(({ called }) => called.processId))];
    const now = numbersOf((calls ?? []).map(({ called }) => called));
    const then = numbersOf(direct.flatMap((processId) => {
      const newest = this.#newest.get(processId);
      if (newest === undefined) return (calls ?? []).filter(({ called }) => called.processId === processId).map(({ called }) => called);
      const ways = new Map<string, readonly EngineNumberedProcess[]>();
      this.#waysFrom({ processId, version: newest.version }, newest.holder.calls ?? [], ways);
      return [{ processId, version: newest.version }, ...[...ways.values()].map((path) => path.at(-1)!)];
    }));
    const changes = [...new Set([...now.keys(), ...then.keys()])].sort(byText)
      .map((processId) => ({ processId, from: now.get(processId) ?? [], to: then.get(processId) ?? [] }))
      .filter(({ from, to }) => from.length !== to.length || from.some((version, at) => version !== to[at]));
    const steps = this.#steps(direct);
    return { changes, steps: steps.length === 0 && changes.length === 0 ? [] : [...steps, { processId: reference.processId, file: reference.processId }] };
  }

  /** The versions that starts and calls use which call one of `called`; those with something newer to call come first. */
  callersInForce(called: ReadonlySet<string>): readonly CallerInForce[] {
    const callers = [...new Set([...this.#newest.values()].map(({ holder }) => holder))].flatMap((holder) => holder.numbers
      .filter(({ processId, version }) => this.#newest.get(processId)?.version === version)
      .flatMap((own) => {
        const reached = this.#reached(own, holder, called);
        const isNewest = ({ available }: CallWay): number => available === null ? 1 : 0;
        const oldest = reached.toSorted((left, right) => isNewest(left) - isNewest(right) || left.path.at(-1)!.version - right.path.at(-1)!.version)[0];
        return oldest === undefined ? [] : [{ caller: callerOf(own, holder), ...oldest, ...this.update(holder) }];
      }));
    const isBehind = ({ available, steps }: CallerInForce): number => available === null && steps.length === 0 ? 1 : 0;
    return callers.sort((left, right) => isBehind(left) - isBehind(right) || byText(left.caller.processId, right.caller.processId));
  }

  /** How many versions that starts and calls use call an older one of `called`. */
  callersBehind(called: ReadonlySet<string>): number {
    return [...this.#newest].filter(([processId, { version, holder }]) =>
      this.#reached({ processId, version }, holder, called).some(({ available }) => available !== null)).length;
  }

  /** What `holder` calls of `called` from each process of its file that `isAsked`. */
  olderCallers(holder: RegisteredProcesses, called: ReadonlySet<string>, isAsked = (_own: Pick<EngineNumberedProcess, "processId" | "version">): boolean => true): readonly OlderCaller[] {
    return holder.numbers.filter(isAsked).flatMap((own) => {
      const reached = this.#reached(own, holder, called);
      return reached.length === 0 ? [] : [{ caller: callerOf(own, holder), called: reached.map(({ path }) => path.at(-1)!) }];
    });
  }

  /** The versions of files newest for one process and older for another, as those of the other. */
  olderInNewestFiles(called: ReadonlySet<string>): readonly OlderCaller[] {
    return [...new Set([...this.#newest.values()].map(({ holder }) => holder))]
      .flatMap((holder) => this.olderCallers(holder, called, ({ processId, version }) => this.#newest.get(processId)?.version !== version));
  }

  #reached(own: Pick<EngineNumberedProcess, "processId" | "version">, holder: RegisteredProcesses, called: ReadonlySet<string>): readonly CallWay[] {
    const ways = new Map<string, readonly EngineNumberedProcess[]>();
    this.#waysFrom(own, holder.calls ?? [], ways);
    return [...ways.values()].filter((path) => called.has(path.at(-1)!.processId)).map((path) => this.#way(path));
  }

  #way(path: readonly EngineNumberedProcess[]): CallWay {
    const { processId, version } = path.at(-1)!;
    const newest = this.newestNumber(processId);
    return { path, available: newest !== null && newest > version ? newest : null };
  }

  /** Adds the shortest way from `start` to each version that it reaches and `ways` does not have. */
  #waysFrom(start: Pick<EngineNumberedProcess, "processId" | "version">, calls: readonly DefinitionCall[], ways: Map<string, readonly EngineNumberedProcess[]>): void {
    const from = Map.groupBy(calls, ({ caller }) => identity(caller));
    const open: (readonly [string, readonly EngineNumberedProcess[]])[] = [[identity(start), []]];
    for (const [at, path] of open) {
      for (const { called } of from.get(at) ?? []) {
        const reached = identity(called);
        if (ways.has(reached)) continue;
        ways.set(reached, [...path, called]);
        open.push([reached, [...path, called]]);
      }
    }
  }

  /** The files to deploy before a caller of `direct`, each called process before its callers. */
  #steps(direct: readonly string[]): readonly PublicDeploymentStep[] {
    const steps: PublicDeploymentStep[] = [];
    const behind = new Map<string, boolean>();
    const visit = (processId: string): boolean => {
      const known = behind.get(processId);
      if (known !== undefined) return known;
      // Two processes that call each other end here; the engine takes no such pair.
      behind.set(processId, false);
      const newest = this.#newest.get(processId);
      if (newest === undefined) return false;
      const called = (newest.holder.calls ?? []).filter(({ caller }) => caller.processId === processId && caller.version === newest.version).map((call) => call.called);
      const isBehind = called.map((each) => visit(each.processId) || (this.newestNumber(each.processId) ?? 0) > each.version).includes(true);
      behind.set(processId, isBehind);
      if (isBehind) steps.push({ processId, file: newest.holder.reference.processId });
      return isBehind;
    };
    for (const processId of direct) visit(processId);
    return steps;
  }
}

function callerOf({ processId, version }: Pick<EngineNumberedProcess, "processId" | "version">, { reference, calls }: RegisteredProcesses): EngineNumberedProcess {
  const told = calls?.find(({ caller }) => caller.processId === processId && caller.version === version)?.caller;
  return { processId, version, deployedAs: told?.deployedAs ?? { ...reference, sourceSha256: "" } };
}

/** The numbers of each process in ascending order, each once. */
function numbersOf(versions: readonly Pick<EngineNumberedProcess, "processId" | "version">[]): ReadonlyMap<string, readonly number[]> {
  return new Map([...Map.groupBy(versions, ({ processId }) => processId)]
    .map(([processId, held]) => [processId, [...new Set(held.map(({ version }) => version))].sort((left, right) => left - right)]));
}
