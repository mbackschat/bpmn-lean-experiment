import { useMemo } from "react";

import type { DefinitionApiClient } from "./definitions-api.ts";
import { laterFile } from "./later-part.ts";
import { WorkInboxPanel } from "./work-inbox-panel.tsx";
import { WorkApiClient } from "./work-tasks-api.ts";
import type { WorkSearch, WorkspaceNavigation } from "./navigation/route-search.ts";

const definitionCalls = laterFile(() => import("./definitions-api.ts"));

export type WorkWorkspaceProps = Readonly<{
  origin: string;
  navigation?: WorkspaceNavigation<WorkSearch>;
}>;

export function WorkWorkspace({ origin, navigation }: WorkWorkspaceProps) {
  // Work asks for a definition only to draw a task's diagram, so the client comes with the first one.
  const definitionApi = useMemo<Pick<DefinitionApiClient, "getPresentation">>(() => ({
    getPresentation: async (definition) => {
      const { DefinitionApiClient } = await definitionCalls();
      return await new DefinitionApiClient(origin).getPresentation(definition);
    },
  }), [origin]);
  const workApi = useMemo(() => new WorkApiClient(origin), [origin]);
  return (
    <WorkInboxPanel api={workApi} definitionApi={definitionApi}
      {...(navigation === undefined ? {} : { navigation })} />
  );
}
