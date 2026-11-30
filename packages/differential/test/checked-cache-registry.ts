/** The checked-cache build's registry: the registered hooks, with `written` observing each micro-step. */
import type { Hooks } from "../../kernel/src/hooks.ts";
import type * as Registry from "../../kernel/src/registry.ts";
import { microStep } from "./checked-cache-observe.ts";

const registered = (await import(new URL("./registry.js", import.meta.resolve("@bpmn-lean/kernel")).href) as typeof Registry).hooks;

export const hooks: Hooks = {
  ...registered,
  written: (ctx, writes, state) => { microStep(state); return registered.written(ctx, writes, state); },
};
