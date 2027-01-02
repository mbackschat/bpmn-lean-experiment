/**
 * Caller-supplied invoice handlers for the business-invoice journeys, moved from the old adapter's runner
 * (`packages/temporal-adapter/runner/src/invoice-effect-activities.ts`) onto the host's effect handlers.
 *
 * These pure business rules have no external effects, so retries need no deduplication store; an integration that
 * writes externally must honour the context's idempotency key at that boundary. A thrown error is a transport failure
 * the host retries; business outcomes are returned, never thrown.
 */
import { EffectResultKind } from "@bpmn-lean/temporal-host/worker";
import type { HandlerRequest, EffectResult } from "@bpmn-lean/temporal-host/worker";

import type { EffectRegistration } from "./host-worker.ts";

/** The neutral effect protocol the kernel reader gives a configured Service Task (`kernel-reader/work.ts`). */
const activityProtocol = "urn:bpmn-lean:effect-protocol:activity-v1";

/** The serial invoice journey: validation, then classification of a validated invoice. */
export const invoiceEffects: readonly EffectRegistration[] = [
  answering("invoiceValidator", (payload) => success(/^INV-[0-9]+$/u.test(payload) ? "valid" : "rework")),
  answering("invoiceClassifier", (payload) => {
    if (payload !== "valid") throw new TypeError("Classification requires a validated invoice");
    return success("standard");
  }),
];

/**
 * The mixed-task business Error journey's two independent review stages. The request's payload selects
 * REVIEW_REQUIRED; Activity attempts and Workflow identity never select a business outcome.
 */
export const invoiceRecoveryEffects: readonly EffectRegistration[] = [
  answering("invoiceValidator", (payload) => reviewed(payload === "missing-reference")),
  answering("policyChecker", (payload) => reviewed(payload === "policy-review")),
];

function reviewed(requiresReview: boolean): EffectResult {
  if (!requiresReview) return success("valid");
  return {
    kind: EffectResultKind.BusinessFailure,
    code: "REVIEW_REQUIRED",
    message: "Invoice requires correction",
    outputs: [{ name: "result", value: { kind: "string", value: "correct" } }],
  };
}

/** The handler of `operation`, whose answer the request's payload alone decides. */
function answering(operation: string, answer: (payload: string) => EffectResult): EffectRegistration {
  return { protocol: activityProtocol, operation, handler: async (request) => answer(invoicePayload(request)) };
}

function success(value: string): EffectResult {
  return { kind: EffectResultKind.Success, outputs: [{ name: "result", value: { kind: "string", value } }] };
}

function invoicePayload(request: HandlerRequest): string {
  const payloads = request.arguments.filter((binding) => binding.name === "payload");
  const value = payloads[0]?.value;
  if (
    payloads.length !== 1 || value === null || typeof value !== "object" || Array.isArray(value) ||
    (value as { readonly kind?: unknown }).kind !== "string" ||
    typeof (value as { readonly value?: unknown }).value !== "string"
  ) {
    throw new TypeError("Invoice handler requires one string payload");
  }
  return (value as { readonly value: string }).value;
}
