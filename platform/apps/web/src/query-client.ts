import { QueryClient } from "@tanstack/react-query";

/**
 * The page's one query client. It always sends: by default the library holds requests back, without an error and without an end,
 * while the browser takes itself for offline, which a browser beside its own server also does, and a claim held back so would be
 * sent much later. Now such a request fails and the page says so.
 */
export function createQueryClient(): QueryClient {
  return new QueryClient({
    defaultOptions: {
      // `always` alone would also switch off the reading that follows a return of the connection.
      queries: { networkMode: "always", refetchOnReconnect: true },
      mutations: { networkMode: "always" },
    },
  });
}
