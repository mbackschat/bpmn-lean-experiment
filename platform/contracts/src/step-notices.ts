import type { UntakenStepsReading } from "./untaken-steps.js";

/**
 * Why the steps that wait, for a Worker or for other steps of their instance, could not be read. Nothing can be done from what tells
 * of them, so what is wrong with it costs nothing else of the instance.
 */
export type StepNoticeFailure = Readonly<{ cause: unknown }>;

/** What stands for the untaken steps of an instance of which they cannot be told. */
export const unknownUntakenSteps: UntakenStepsReading = { known: false, untaken: [] };

/** Reads what only tells of steps by itself: where that fails, `instead` stands for it and `failed` learns why. */
export function readAlone<Told>(read: () => Told, instead: Told, failed: (failure: StepNoticeFailure) => void): Told {
  try {
    return read();
  } catch (cause: unknown) {
    failed({ cause });
    return instead;
  }
}
