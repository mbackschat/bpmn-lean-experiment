import assert from "node:assert/strict";

type Routes = { handle(request: Request): Promise<Response | null> };

/**
 * `routes`, of which every error is read as the page reads it: `decoderOf` gives the page's decoder for the request. An error whose code is
 * not in the list of its route would reach nobody, because the page takes the whole answer for a broken one.
 */
export function withTakenErrors<Checked extends Routes>(routes: Checked, decoderOf: (request: Request) => (body: unknown) => unknown): Checked {
  const handle = routes.handle.bind(routes);
  routes.handle = async (request) => {
    // The body of a request can be read only once.
    const { method, url } = request;
    const response = await handle(request);
    if (response !== null && response.status >= 400) {
      const body: unknown = await response.clone().json();
      // A 422 also carries the result of a refusal, which has a decoder of its own.
      if (typeof body === "object" && body !== null && "error" in body) assert.deepEqual(decoderOf(new Request(url, { method }))(body), body);
    }
    return response;
  };
  return routes;
}
