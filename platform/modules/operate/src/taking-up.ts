import type { ConfirmedProcessOperationsPublication } from "./incident-contracts.js";
import type { ProcessInstanceRepository } from "./contracts.js";
import type { InstanceToTakeUp } from "./instance-search.js";

type TakingUpOptions = Readonly<{
  operate: Pick<ProcessInstanceRepository, "takeUp">;
  work: Readonly<{
    recordConfirmedProcessInstance(publication: ConfirmedProcessOperationsPublication): Promise<void>;
    recordObservation(processInstanceId: string, observation: "closed"): Promise<void>;
  }>;
  starts: Readonly<{ takeUp(publication: ConfirmedProcessOperationsPublication, intent: InstanceToTakeUp["directIntent"], startedByNobody: boolean): Promise<boolean> }>;
  locators: Readonly<{ canonicalLocator(processInstanceId: string): string }>;
}>;

/**
 * How the instance search takes up one instance. The start's record comes last, because it alone tells the search that the instance
 * is recorded: after a crash before it everything is done again. One whose chain has ended is closed in both lists at once, or each
 * would lack it as not read yet until the engine was asked for it.
 */
export function takingUp({ operate, work, starts, locators }: TakingUpOptions): (found: InstanceToTakeUp) => Promise<boolean> {
  return async ({ instance, directIntent, ended, startedByEngine }) => {
    const { processInstanceId } = instance;
    const publication = { instance, locator: locators.canonicalLocator(processInstanceId) };
    await operate.takeUp(publication, ended, !startedByEngine);
    await work.recordConfirmedProcessInstance(publication);
    if (ended) await work.recordObservation(processInstanceId, "closed");
    // Somebody asked for each direct start, whoever it was.
    return await starts.takeUp(publication, directIntent, startedByEngine && directIntent === null);
  };
}
