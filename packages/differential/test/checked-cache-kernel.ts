/**
 * The built kernel's state module, which the checked-cache build reads, the two modules whose key orders it does not
 * re-export (`compareRunKey`, `compareStrings`), the renaming module, which lists the entries the busy and reach
 * indexes count, and the busy module, which counts the called instances. The harness type gate resolves no build output, so each module is imported beside the kernel's entry
 * point and typed by the kernel's sources.
 */
import type * as Types from "../../kernel/src/il/types.ts";
import type * as Busy from "../../kernel/src/state/busy.ts";
import type * as Rename from "../../kernel/src/state/rename.ts";
import type * as Slots from "../../kernel/src/state/slots.ts";
import type * as State from "../../kernel/src/state.ts";

const built = (module: string): string => new URL(module, import.meta.resolve("@bpmn-lean/kernel")).href;

export const state = await import(built("./state.js")) as typeof State;
export const slots = await import(built("./state/slots.js")) as typeof Slots;
export const rename = await import(built("./state/rename.js")) as typeof Rename;
export const busy = await import(built("./state/busy.js")) as typeof Busy;
export const types = await import(built("./il/types.js")) as typeof Types;
