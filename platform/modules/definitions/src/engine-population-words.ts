import { EnginePopulationTrouble, populationTrouble } from "@bpmn-lean/platform-engine-gateway";

import { KeptBackStart, StartKeptBackError } from "./contracts.js";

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

/** What the engine answers when `asked` for `start`. */
export async function unlessKeptBack<Answer>(start: KeptBackStart, asked: Promise<Answer>): Promise<Answer> {
  try {
    return await asked;
  } catch (error: unknown) {
    throw populationTrouble(error) === null ? error : new StartKeptBackError(start, error);
  }
}

/** What the sender of a start with `error` is told, beside the code `operatorNeeded`: of the past only what was looked up for it. */
export function keptBackWords({ start, cause }: StartKeptBackError): string {
  const why = populationWords(cause) ??
    "The settings of the platform or what the engine has registered keep it back. Waiting alone may not change that, so tell whoever runs the platform.";
  switch (start) {
    case KeptBackStart.Unsent:
      // An ended population never comes back, so what is stored for it is sent only where it was the platform that asked in the wrong place.
      return `The start is stored and was not sent to the engine. ${why} ${populationTrouble(cause) === EnginePopulationTrouble.Gone
        ? "If the engine has its population back, the platform sends the start by itself; if the population has ended, it never does. Ask which of the two it is before you start it anew: otherwise there can be a second instance."
        : "The platform sends it by itself once the engine takes it, so do not start it anew: that would give a second instance."}`;
    case KeptBackStart.None:
      return `This request stored and started nothing, and neither the platform nor the engine knows a start with this ID. Use the same ID for any repeat. ${why}`;
    case KeptBackStart.Unknown:
      return `This request stored and started nothing. An earlier one with the same ID may have, so do not use another ID for it: that can give a second instance. ${why}`;
  }
}
