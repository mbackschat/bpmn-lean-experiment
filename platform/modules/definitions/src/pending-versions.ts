/** The versions that the engine has not taken: which of them waits for which, and which it refused for what they call. */
import type { CallRefusal, PendingDefinitionReference, PendingProcesses, UnfitCall } from "./contracts.js";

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

  /** Why the engine did not take a pending version when it was last asked. */
  refusal(processId: string, version: number): CallRefusal | null {
    return this.#find(processId, version)?.refusal ?? null;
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
