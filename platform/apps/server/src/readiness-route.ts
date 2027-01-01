import { reportInternalFailure } from "@bpmn-lean/platform-contracts";
import type { InternalFailureReporter } from "@bpmn-lean/platform-contracts";

import type { PlatformHttpRoute } from "./http-adapter.js";

const readinessPath = "/readyz";

/**
 * Tells whoever watches this server whether its database answers `ask`, by the status alone, so that the address may stay open to
 * everybody. The reason of a 503 is in the log. The engine is not asked: without it the pages still work and say so.
 */
export function createReadinessRoute(ask: () => Promise<unknown>, report: InternalFailureReporter): PlatformHttpRoute {
  return async (request) => {
    if (new URL(request.url).pathname !== readinessPath || (request.method !== "GET" && request.method !== "HEAD")) return null;
    try {
      await ask();
      return new Response(null, { status: 200 });
    } catch (error: unknown) {
      reportInternalFailure(report, "readiness", request, error);
      return new Response(null, { status: 503 });
    }
  };
}
