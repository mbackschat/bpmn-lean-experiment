/**
 * What fires a subscription, transcribed from `Kernel/State/Fired.lean`: the variable write a Conditional item is
 * offered, and what a firing carries to the one owner of `Trigger`. Part of `state.ts`, which re-exports it.
 */
import type { VariableEvent } from "../il/types.js";
import type { DeliveryInput, ScopeOccurrenceId, SignalFiring } from "./input.js";

/** Every write logs, same-value updates and entry writes included (PC-CONDITION-01, PC-CONDITION-04). */
export interface WriteEvent { readonly scope: ScopeOccurrenceId; readonly name: string; readonly kind: VariableEvent; }

// guard-exception(3): what a firing carried, handed to the one owner of `Trigger`; it adds no dispatch of its own.
export enum FiredTag { Timer = "timer", Message = "message", Signal = "signal", Condition = "condition" }

/** What fired a subscription. */
export type Fired =
  | { readonly tag: FiredTag.Timer; readonly logicalTimeMs: number }
  | { readonly tag: FiredTag.Message; readonly delivery: DeliveryInput }
  | { readonly tag: FiredTag.Signal; readonly firing: SignalFiring }
  | { readonly tag: FiredTag.Condition; readonly write: WriteEvent | null };
