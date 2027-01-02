import { createRootRouteWithContext, createRoute, createRouter, redirect } from "@tanstack/react-router";
import type { RouterHistory } from "@tanstack/react-router";
import type { QueryClient } from "@tanstack/react-query";

import { App } from "../app.tsx";
import { createAddressHistory } from "./address-history.ts";
import { parseAddressSearch, stringifyAddressSearch, validateDefinitionSearch, validateOperationsSearch, validateWorkSearch } from "./route-search.ts";

export type AppContext = Readonly<{ origin: string; productVersion: string; queryClient: QueryClient }>;

const rootRoute = createRootRouteWithContext<AppContext>()({ component: RoutedApp });
const indexRoute = createRoute({ getParentRoute: () => rootRoute, path: "/", beforeLoad: () => { throw redirect({ to: "/work", replace: true }); } });
const workRoute = createRoute({ getParentRoute: () => rootRoute, path: "/work", validateSearch: validateWorkSearch });
const definitionsRoute = createRoute({
  getParentRoute: () => rootRoute,
  path: "/definitions",
  validateSearch: validateDefinitionSearch,
  beforeLoad: ({ search }) => {
    if (search.tab === "metrics") throw redirect({ to: "/operations", replace: true, search: {
      tab: "metrics",
      ...(search.process === undefined ? {} : { process: search.process }),
      ...(search.version === undefined ? {} : { version: search.version }),
    } });
  },
});
const operationsRoute = createRoute({ getParentRoute: () => rootRoute, path: "/operations", validateSearch: validateOperationsSearch });
const aboutRoute = createRoute({ getParentRoute: () => rootRoute, path: "/about" });

function RoutedApp() {
  const context = rootRoute.useRouteContext();
  return <App origin={context.origin} productVersion={context.productVersion} />;
}

export function createAppRouter(context: AppContext, history: RouterHistory = createAddressHistory()) {
  return createRouter({
    routeTree: rootRoute.addChildren([indexRoute, workRoute, definitionsRoute, operationsRoute, aboutRoute]),
    context,
    history,
    parseSearch: parseAddressSearch,
    stringifySearch: stringifyAddressSearch,
    defaultPreload: false,
    defaultNotFoundComponent: () => <p role="alert">This page is unavailable. Choose a workspace from the navigation.</p>,
  });
}

declare module "@tanstack/react-router" {
  interface Register { router: ReturnType<typeof createAppRouter> }
}
