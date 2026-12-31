import { EnginePopulationTrouble, populationTrouble } from "@bpmn-lean/platform-engine-gateway";

import { StartKeptBackError } from "./contracts.js";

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

/** What the engine answers when `asked` for a start that `isStored`, or of which nothing is stored yet. */
export async function unlessKeptBack<Answer>(isStored: boolean, asked: Promise<Answer>): Promise<Answer> {
  try {
    return await asked;
  } catch (error: unknown) {
    throw populationTrouble(error) === null ? error : new StartKeptBackError(isStored, error);
  }
}

/** What the sender of a start with `error` is told, beside the code `operatorNeeded`. */
export function keptBackWords({ isStored, cause }: StartKeptBackError): string {
  const why = populationWords(cause) ??
    "The settings of the platform or what the engine has registered keep it back. Waiting alone may not change that, so tell whoever runs the platform.";
  return isStored
    ? `The start is stored and was not sent to the engine. ${why} The platform sends it once the engine takes it, so do not start it anew: that would give a second instance.`
    : `Nothing was stored or started. ${why}`;
}
