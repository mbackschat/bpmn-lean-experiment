/**
 * The built kernel's state module, which the checked-cache build reads. The harness type gate resolves no build output,
 * so the module is imported beside the kernel's entry point and typed by the kernel's sources.
 */
import type * as State from "../../kernel/src/state.ts";

export const state = await import(new URL("./state.js", import.meta.resolve("@bpmn-lean/kernel")).href) as typeof State;
