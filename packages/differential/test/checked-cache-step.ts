/**
 * The checked-cache build's step: `step` and `stepUnder`, observed at each input's start and commit. The other value
 * exports of the kernel's `step.js` are re-exported by name, so a new one fails the load instead of going missing.
 */
import type * as Step from "../../kernel/src/step.ts";
import { enter, leave } from "./checked-cache-observe.ts";

const real = await import(new URL("./step.js", import.meta.resolve("@bpmn-lean/kernel")).href) as typeof Step;

export const { admittedStartsFired, closureBound, closureWorkBound, context, signalName } = real;

export const stepUnder: typeof real.stepUnder = (hooks, program, before, input, choice) => {
  enter(before);
  let outcome: ReturnType<typeof real.stepUnder> | null = null;
  try {
    outcome = real.stepUnder(hooks, program, before, input, choice);
    return outcome;
  } finally {
    leave(outcome?.ok === true ? outcome.value : null);
  }
};

export const step: typeof real.step = (hooks, program, before, input) => {
  enter(before);
  let outcome: ReturnType<typeof real.step> | null = null;
  try {
    outcome = real.step(hooks, program, before, input);
    return outcome;
  } finally {
    leave(outcome?.ok === true ? outcome.value : null);
  }
};
