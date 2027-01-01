import { StrictMode } from "react";
import { createRoot } from "react-dom/client";

import { QueryClientProvider } from "@tanstack/react-query";
import { RouterProvider } from "@tanstack/react-router";
import { createAppRouter } from "./navigation/router.tsx";
import { createQueryClient } from "./query-client.ts";
import { loadAnewWhenShownAgain } from "./signed-in-person.ts";
import { typedEntries } from "./typed-entries.ts";
import "@bpmn-lean/platform-ui-kit/style.css";

const container = document.getElementById("root");
if (container === null) {
  throw new Error("web application root is missing");
}

typedEntries.listen(document);
loadAnewWhenShownAgain(window);

const queryClient = createQueryClient();
const router = createAppRouter({ origin: window.location.origin, productVersion: __BPMN_LEAN_PRODUCT_VERSION__, queryClient });

createRoot(container).render(
  <StrictMode>
    <QueryClientProvider client={queryClient}>
      <RouterProvider router={router} />
    </QueryClientProvider>
  </StrictMode>,
);
