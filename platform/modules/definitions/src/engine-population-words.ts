import { EnginePopulationTrouble, populationTrouble } from "@bpmn-lean/platform-engine-gateway";

/** What a person is told who asked for something that `error` kept the engine from, where only whoever runs the platform ends that; `null` for any other failure. */
export function populationWords(error: unknown): string | null {
  switch (populationTrouble(error)) {
    case EnginePopulationTrouble.Gone:
      return "The engine has no population: it was never created, or it has ended. Waiting does not change that, so tell whoever runs the platform.";
    case EnginePopulationTrouble.Stands:
      return "The engine stands still. Waiting alone may not change that, so tell whoever runs the platform.";
    case null:
      return null;
  }
}

/** `failed`, with what the engine lacks where `error` tells that. */
export function withPopulationWords(failed: string, error: unknown): string {
  const words = populationWords(error);
  return words === null ? failed : `${failed} ${words}`;
}
