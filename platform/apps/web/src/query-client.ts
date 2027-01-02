import { QueryClient } from "@tanstack/react-query";

/**
 * The page's one query client. It always sends: by default the library holds requests back, without an error and without an end,
 * while the browser takes itself for offline, which a browser beside its own server also does, and a claim held back so would be
 * sent much later. Now such a request fails and the page says so.
 *
 * A reading asks once. In a browser the library would ask three times more before it says anything, and the server takes up to 24
 * seconds to say that the engine does not answer. What is read again by itself, each page decides after it has said so.
 */
export function createQueryClient(): QueryClient {
  return new QueryClient({
    defaultOptions: {
      // `always` alone would also switch off the reading that follows a return of the connection.
      queries: { networkMode: "always", refetchOnReconnect: true, retry: false },
      mutations: { networkMode: "always" },
    },
  });
}
