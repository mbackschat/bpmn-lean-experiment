import { FlowNodeMetricsApiClient } from "./flow-node-metrics-api.ts";
import { useMemo, useState } from "react";
import { WorkApiClient } from "./work-tasks-api.ts";

import { DefinitionApiClient } from "./definitions-api.ts";
import { IncidentOperationsApiClient } from "./incident-operations-api.ts";
import { OpenRequests, openRequestsKey, tabStorage } from "./open-requests.ts";
import { OperatorAuditApiClient } from "./operator-audit-api.ts";
import {
  OperationsWorkspace,
} from "./operations-workspace.tsx";
import type { OperationsWorkspaceProps } from "./operations-workspace.tsx";
import { ProcessExecutionApiClient } from "./process-execution-api.ts";
import { ProcessInstanceSearchApiClient } from "./process-instance-search-api.ts";
import { SentMessagesApiClient } from "./sent-messages-api.ts";
import { SentSignalsApiClient } from "./sent-signals-api.ts";
import { TimerStartsApiClient } from "./timer-starts-api.ts";

export type DeferredOperationsWorkspaceProps = Readonly<
  Omit<
    OperationsWorkspaceProps,
    "definitionApi" | "metricsApi" | "workApi" | "incidentApi" | "operatorAuditApi" | "processExecutionApi" | "processInstanceSearchApi" | "timerStartsApi" | "sentMessagesApi" | "sentSignalsApi" | "openMessages"
  > & { origin: string }
>;

export function DeferredOperationsWorkspace({
  origin,
  ...props
}: DeferredOperationsWorkspaceProps) {
  const workApi = useMemo(() => new WorkApiClient(origin), [origin]);
  const metricsApi = useMemo(() => new FlowNodeMetricsApiClient(origin), [origin]);
  const definitionApi = useMemo(() => new DefinitionApiClient(origin), [origin]);
  const incidentApi = useMemo(() => new IncidentOperationsApiClient(origin), [origin]);
  const operatorAuditApi = useMemo(() => new OperatorAuditApiClient(origin), [origin]);
  const processExecutionApi = useMemo(() => new ProcessExecutionApiClient(origin), [origin]);
  const processInstanceSearchApi = useMemo(
    () => new ProcessInstanceSearchApiClient(origin),
    [origin],
  );
  const timerStartsApi = useMemo(() => new TimerStartsApiClient(origin), [origin]);
  const sentMessagesApi = useMemo(() => new SentMessagesApiClient(origin), [origin]);
  const sentSignalsApi = useMemo(() => new SentSignalsApiClient(origin), [origin]);
  const [openMessages] = useState(() => new OpenRequests(tabStorage(), undefined, undefined, openRequestsKey.messages));
  return (
    <OperationsWorkspace
      {...props}
      definitionApi={definitionApi}
      metricsApi={metricsApi}
      incidentApi={incidentApi}
      workApi={workApi}
      operatorAuditApi={operatorAuditApi}
      processExecutionApi={processExecutionApi}
      processInstanceSearchApi={processInstanceSearchApi}
      timerStartsApi={timerStartsApi}
      sentMessagesApi={sentMessagesApi}
      sentSignalsApi={sentSignalsApi}
      openMessages={openMessages}
    />
  );
}
