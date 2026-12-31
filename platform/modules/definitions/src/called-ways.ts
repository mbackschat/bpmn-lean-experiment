/** The ways from a process to the versions that it reaches in other files. */
import type { DefinitionCall, EngineNumberedProcess } from "@bpmn-lean/platform-engine-gateway";

/** A process by the engine's number. */
export type NumberedProcess = Pick<EngineNumberedProcess, "processId" | "version">;
export type CalledWay = readonly [EngineNumberedProcess, ...EngineNumberedProcess[]];

const identity = ({ processId, version }: NumberedProcess): string => `${String(version)} ${processId}`;

export class CalledWays {
  readonly #byCaller: ReadonlyMap<string, readonly DefinitionCall[]>;

  constructor(calls: readonly DefinitionCall[]) {
    this.#byCaller = Map.groupBy(calls, ({ caller }) => identity(caller));
  }

  /**
   * The shortest way from `start` to each version that a call out of a file reaches, with what `start` itself calls first. A process
   * that only its own file calls is a step on a way and the end of none: nobody deploys it apart from its caller.
   */
  from(start: NumberedProcess): readonly CalledWay[] {
    const ways = new Map<string, CalledWay>();
    const seen = new Set([identity(start)]);
    const open: (readonly [string, readonly EngineNumberedProcess[]])[] = [[identity(start), []]];
    for (const [at, path] of open) {
      for (const { called, within } of this.#byCaller.get(at) ?? []) {
        const reached = identity(called);
        const way = [...path, called] as unknown as CalledWay;
        if (!within && !ways.has(reached)) ways.set(reached, way);
        if (seen.has(reached)) continue;
        seen.add(reached);
        open.push([reached, way]);
      }
    }
    return [...ways.values()];
  }
}

export const endOf = (way: CalledWay): EngineNumberedProcess => way.at(-1)!;
