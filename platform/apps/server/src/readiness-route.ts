import type { PlatformHttpRoute } from "./http-adapter.js";

const readinessPath = "/readyz";

/**
 * Tells whoever watches this server whether its database answers `ask`, by the status alone, so that the address may stay open to
 * everybody. The reason of a 503 goes to `reportFailure`, which must not write a line for each, as probes ask every few seconds. The engine is not asked: without it the pages still work and say so.
 */
export function createReadinessRoute(ask: () => Promise<unknown>, reportFailure: (error: unknown) => void): PlatformHttpRoute {
  return async (request) => {
    if (new URL(request.url).pathname !== readinessPath || (request.method !== "GET" && request.method !== "HEAD")) return null;
    try {
      await ask();
      return new Response(null, { status: 200 });
    } catch (error: unknown) {
      reportFailure(error);
      return new Response(null, { status: 503 });
    }
  };
}
