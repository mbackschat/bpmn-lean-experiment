/**
 * The kernel port of what runs programs in its caller's own process to test the host's clients: the memory host and the
 * scenario tools. They admit as the kernel's own runner does, at once and for however long it takes; whatever serves
 * callers asks the admission's process instead (`admission-service.ts`, guard 4's admission clause).
 */
import { type Program, type State } from "@bpmn-lean/kernel";
import { admit } from "@bpmn-lean/kernel/admission";

import { kernelPort, type HostInput } from "./kernel-port.js";
import type { KernelPort } from "./port.js";

export interface AdmittingPort<P, S, I> extends KernelPort<P, S, I> {
  /** The admission registry's refusal code, `null` when admitted. */
  readonly admit: (program: P) => string | null;
}

export const admittingPort: AdmittingPort<Program, State, HostInput> = { ...kernelPort, admit };
