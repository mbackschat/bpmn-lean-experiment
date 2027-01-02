/**
 * PROBE, never merged: the entry of the intake's own Workflow bundle. The SDK loads every module of its bundle anew for each open Workflow: with the kernel in
 * it each open Message, room or line of a key took 630 KiB, and one full collection of 1,000 of them 1 s of processor time, in which the whole Worker stands
 * still; alone they take 54 KiB and 0.1 s (2 January 2027). So nothing that holds the kernel may be reached from here.
 */
export { runTrialFeeds, runTrialFills, runTrialLives, runTrialReceiver, runTrialSender, runTrialTells, runTrialThrows, runTrialUntrue } from "./intake-trial-workflows.js";
export { runIntakeCommand, runIntakeKey, runIntakePart, runIntakeRoom } from "./intake-workflows.js";
