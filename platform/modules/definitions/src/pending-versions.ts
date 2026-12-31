/** The versions that the engine has not taken: which of them waits for which, and which it refused for what they call. */
import type { DiagnosedFailure } from "@bpmn-lean/platform-contracts";

import type { CallRefusal, DefinitionReference, PendingDefinitionReference, PendingProcesses, UnfitCall } from "./contracts.js";

type Wait = Extract<UnfitCall, { kind: "pending" }>;

export class PendingVersions {
  readonly #versions: readonly PendingProcesses[];
  readonly #waits = new Map<PendingProcesses, Wait | null>();

  constructor(versions: readonly PendingProcesses[]) {
    this.#versions = versions;
  }

  /** The earlier sent version that a pending one waits for, `null` where nothing it calls is on its way. Two that call each other wait for neither. */
  waitsFor(processId: string, version: number): Wait | null {
    const own = this.#find(processId, version);
    return own === undefined ? null : this.#waitOf(own);
  }

  has(processId: string, version: number): boolean {
    return this.#find(processId, version) !== undefined;
  }

  /** Whether a version of one of `processIds` is no longer pending in `now`. */
  hasEnded(processIds: readonly string[], now: PendingVersions): boolean {
    return this.#versions.some(({ processId, version }) => version !== null && processIds.includes(processId) && !now.has(processId, version));
  }

  /** Why the engine did not take a pending version when it was last asked. */
  refusal(processId: string, version: number): CallRefusal | null {
    return this.#find(processId, version)?.refusal ?? null;
  }

  /** Why the record of a pending version cannot be read, `null` where it can. */
  unreadable(processId: string, version: number): DiagnosedFailure | null {
    return this.#find(processId, version)?.unreadable ?? null;
  }

  /** Whether a pending version stays so because a record cannot be read: its own, that of an earlier one, or such a one of a version that it waits for. */
  isBehindUnreadable(reference: PendingDefinitionReference): boolean {
    const passed = new Set<string>();
    for (let one: PendingDefinitionReference | undefined = reference; one !== undefined && !passed.has(one.processId);) {
      const { processId, version } = one;
      if (this.#versions.some((each) => each.processId === processId && (each.version === null || (each.unreadable !== undefined && each.version <= (version ?? Infinity))))) return true;
      passed.add(processId);
      one = version === null ? undefined : this.waitsFor(processId, version)?.by;
    }
    return false;
  }

  /** The processes of the file of a pending version. */
  declaredBy(processId: string, version: number): readonly string[] {
    return this.#find(processId, version)?.declared ?? [processId];
  }

  /** The pending versions that wait for this one. */
  waitingFor(processId: string, version: number): readonly PendingDefinitionReference[] {
    return this.#versions.filter((one) => {
      const by = this.#waitOf(one)?.by;
      return by?.processId === processId && by.version === version;
    }).map(referenceOf);
  }

  /** Whether a version that declares `called` is on its way, so that a caller from the file of `processId` can wait for it. */
  isAwaited(processId: string, called: string): boolean {
    return this.#declaring(processId, called).some((one) => !this.#isHeldBack(one));
  }

  /** The latest version that declares `called` and that the engine refused for what it calls: no caller waits for it. */
  heldBack(processId: string, called: string): PendingDefinitionReference | null {
    const one = this.#declaring(processId, called).filter((each) => this.#isHeldBack(each)).at(-1);
    return one === undefined ? null : referenceOf(one);
  }

  /**
   * The pending versions that a file of `processId` with calls to `called` leads to, by their process with the latest one, each after
   * those that it calls itself. Of versions that call each other one goes first.
   */
  behind(processId: string, called: readonly string[]): readonly DefinitionReference[] {
    const latest = new Map<string, number>();
    const seen = new Set<PendingProcesses>();
    const visit = (from: string, names: readonly string[]): void => {
      for (const one of names.flatMap((name) => this.#declaring(from, name))) {
        if (seen.has(one) || one.processId === processId) continue;
        seen.add(one);
        visit(one.processId, one.called);
        if (one.version !== null) latest.set(one.processId, Math.max(one.version, latest.get(one.processId) ?? 0));
      }
    };
    visit(processId, called);
    return [...latest].map(([each, version]) => ({ processId: each, version }));
  }

  /** The pending version at the end of the way on which `by` waits, `by` itself where it waits for none. */
  lastWaitedFor(by: PendingDefinitionReference): PendingDefinitionReference {
    const passed = new Set<string>();
    for (let last = by; ;) {
      const next = last.version === null || passed.has(last.processId) ? null : this.waitsFor(last.processId, last.version);
      if (next === null) return last;
      passed.add(last.processId);
      last = next.by;
    }
  }

  #find(processId: string, version: number): PendingProcesses | undefined {
    return this.#versions.find((one) => one.processId === processId && one.version === version);
  }

  #declaring(processId: string, called: string): readonly PendingProcesses[] {
    return this.#versions.filter((one) => one.processId !== processId && one.declared.includes(called));
  }

  /** A refused version stands where it is until a deployment ends the reason. That one can be pending itself, and then this one waits for it. */
  #isHeldBack(one: PendingProcesses): boolean {
    return one.refusal !== null && this.#waitOf(one) === null;
  }

  #waitOf(own: PendingProcesses): Wait | null {
    const known = this.#waits.get(own);
    if (known !== undefined) return known;
    const found = own.called.flatMap((called): Wait[] => {
      const by = this.#declaring(own.processId, called).find((one) => !this.#leadsBack(one, own.declared) && !this.#isHeldBack(one));
      return by === undefined ? [] : [{ kind: "pending", called, by: referenceOf(by) }];
    })[0] ?? null;
    this.#waits.set(own, found);
    return found;
  }

  /** Whether `from` calls one of `declared`, itself or through other pending versions. */
  #leadsBack(from: PendingProcesses, declared: readonly string[]): boolean {
    const seen = new Set([from]);
    for (const one of seen) {
      if (one.called.some((called) => declared.includes(called))) return true;
      for (const next of this.#versions) if (next.declared.some((name) => one.called.includes(name))) seen.add(next);
    }
    return false;
  }
}

const referenceOf = ({ processId, version }: PendingDefinitionReference): PendingDefinitionReference => ({ processId, version });
