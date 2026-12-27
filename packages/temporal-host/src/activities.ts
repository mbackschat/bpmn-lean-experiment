/**
 * The host's Activities. An effect handler returns what the effect observed, its business result; it throws only for
 * a transport failure, which Temporal retries and the kernel never sees. A Script is evaluated in the Worker, and its
 * result is recorded like any effect result.
 *
 * The population Activities (`population-activities.ts`) reach other Workflows through the Worker's own client.
 */
import { ApplicationFailure } from "@temporalio/activity";

import { canonicalJson } from "./canonical-json.js";
import { CapacityBound, canonicalBytes, capacityCode, chainCapacity } from "./capacity.js";
import type { EffectRequest } from "./host-machine.js";
import { effectResultRefusal } from "./kernel-port.js";
import type { EffectResult } from "./port.js";
import type { HostActivities } from "./protocol.js";
import { createPopulationActivities } from "./population-activities.js";
import { UnsupportedScriptFormat, evaluateScript } from "./script-handler.js";

export interface EffectContext {
  /** Stable across transport retries and Workflow Runs for one effect attempt; a handler with external writes honours it. */
  readonly idempotencyKey: string;
}

/** Answers one run of an effect; the outputs of its answer stand in name order, each name once. */
export type EffectHandler = (request: EffectRequest, context: EffectContext) => Promise<EffectResult>;

export interface HostActivityOptions {
  readonly effects: EffectHandler;
  readonly scriptTimeoutMs: number;
}

const malformedEffectResult = "malformed-effect-result";

/** The bytes of `result` and why the kernel cannot read it, both as Temporal's JSON carries it to the Workflow. */
function measured(result: EffectResult): { readonly bytes: number; readonly refusal: string | null } {
  try {
    const bytes = canonicalBytes(result);
    return { bytes, refusal: bytes > chainCapacity.effectResultBytes ? null : effectResultRefusal(JSON.parse(canonicalJson(result))) };
  } catch {
    return { bytes: 0, refusal: "it is no JSON value" };
  }
}

/**
 * `result` once checked before the Activity returns it. One beyond the effect-result bound fails the Activity for good, and
 * the chain halts with the bound's code, rather than Temporal refusing an oversized payload after the fact; so does one the
 * kernel cannot read, whose halt states the reason: the handler acted already, so a retry would only act again.
 */
function accepted(result: EffectResult): EffectResult {
  const { bytes, refusal } = measured(result);
  if (bytes > chainCapacity.effectResultBytes) {
    const code = capacityCode(CapacityBound.EffectResult);
    throw ApplicationFailure.nonRetryable(code, code);
  }
  if (refusal !== null) throw ApplicationFailure.nonRetryable(`${malformedEffectResult}: ${refusal}`, malformedEffectResult);
  return result;
}

export function createHostActivities(options: HostActivityOptions): HostActivities {
  return {
    ...createPopulationActivities(),
    executeEffect: async (request) => accepted(await options.effects(request, { idempotencyKey: request.key })),
    evaluateScript: async (request) => {
      try {
        return accepted(evaluateScript(request, { timeoutMs: options.scriptTimeoutMs }));
      } catch (error) {
        // A retry cannot help a language the host does not run; the Workflow halts on it.
        if (error instanceof UnsupportedScriptFormat) throw ApplicationFailure.nonRetryable(error.message, error.name);
        throw error;
      }
    },
  };
}
