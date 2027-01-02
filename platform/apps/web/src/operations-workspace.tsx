import { ProcessMetricsWorkspace } from "./process-metrics-workspace.tsx";
import type { FlowNodeMetricsApi } from "./flow-node-metrics-api.ts";
import { useEffect, useState } from "react";
import type { PublicProcessInstanceIdentity } from "@bpmn-lean/platform-contracts";

import { WorkspaceTabs } from "@bpmn-lean/platform-ui-kit";

import { ActionHistoryPanel } from "./action-history-panel.tsx";
import { ClaimedTasksPanel } from "./claimed-tasks-panel.tsx";
import type { WorkApiClient } from "./work-tasks-api.ts";
import type { IncidentOperationsApi } from "./incident-operations-api.ts";
import { IncidentsPanel } from "./incidents-panel.tsx";
import type { DefinitionApiClient } from "./definitions-api.ts";
import type { ProcessInstanceSearchApi } from "./process-instance-search-api.ts";
import type { ProcessExecutionApi } from "./process-execution-api.ts";
import type { OperatorAuditApi } from "./operator-audit-api.ts";
import type { OpenRequests } from "./open-requests.ts";
import { ProcessInstanceSearchPanel } from "./process-instance-search-panel.tsx";
import { TimerStartsPanel } from "./timer-starts-panel.tsx";
import type { TimerStartsApi } from "./timer-starts-api.ts";
import { SendingWorkspace } from "./sending-workspace.tsx";
import type { SentMessagesApi } from "./sent-messages-api.ts";
import type { SentSignalsApi } from "./sent-signals-api.ts";
import type { OperatorRight } from "./signed-in-person.ts";
import { isOperationsTab, type OperationsSearch, type WorkspaceNavigation } from "./navigation/route-search.ts";
import styles from "./operations-workspace.module.css";

export type OperationsWorkspaceProps = Readonly<{
  definitionApi: Pick<DefinitionApiClient, "getCalledDefinition" | "getPresentation" | "listDefinitions" | "listVersions">;
  metricsApi: FlowNodeMetricsApi;
  incidentApi: IncidentOperationsApi;
  workApi: Pick<WorkApiClient, "freeTask" | "listClaimedTasks" | "readAudit">;
  operatorAuditApi: OperatorAuditApi;
  processExecutionApi: ProcessExecutionApi;
  processInstanceSearchApi: ProcessInstanceSearchApi;
  timerStartsApi: TimerStartsApi;
  sentMessagesApi: SentMessagesApi;
  sentSignalsApi: SentSignalsApi;
  /** The Messages and Signals that this tab sent and has no answer for. */
  openMessages: OpenRequests;
  operator: OperatorRight;
  initialInstance?: PublicProcessInstanceIdentity;
  initialFound?: boolean;
  navigation?: WorkspaceNavigation<OperationsSearch>;
}>;

/** Full-width operational workspace grouped by instances, current incidents, and action audit. */
export function OperationsWorkspace({
  definitionApi,
  metricsApi,
  incidentApi,
  workApi,
  operatorAuditApi,
  processExecutionApi,
  processInstanceSearchApi,
  timerStartsApi,
  sentMessagesApi,
  sentSignalsApi,
  openMessages,
  operator,
  initialInstance,
  initialFound = false,
  navigation,
}: OperationsWorkspaceProps) {
  const [localTab, setTab] = useState("process-instances");
  const [localFindClaimed, setFindClaimed] = useState<string>();
  const [localAfterClaimed, setAfterClaimed] = useState<string>();
  const tab = navigation?.search.tab ?? (navigation === undefined ? localTab : "process-instances");
  useEffect(() => {
    if (initialInstance !== undefined) setTab("process-instances");
  }, [initialInstance]);
  return (
    <div className={styles.workspace} data-ui="operations-workspace">
      <WorkspaceTabs
        aria-label="Operations"
        selectedKey={tab}
        onSelectionChange={(next) => {
          if (navigation === undefined) setTab(next);
          else if (isOperationsTab(next)) {
            navigation.navigate({ ...navigation.search, tab: next });
          }
        }}
        tabs={[{
          id: "process-instances",
          label: "Process instances",
          keepMounted: true,
          content: (
            <ProcessInstanceSearchPanel
              api={processInstanceSearchApi}
              definitionApi={definitionApi}
              executionApi={processExecutionApi}
              incidentApi={incidentApi}
              operatorAuditApi={operatorAuditApi}
              isActive={tab === "process-instances"}
              {...(navigation === undefined || operator.isOperator !== true ? {}
                : { onSendMessage: (instance: string) => { navigation.navigate({ ...navigation.search, tab: "messages", sendTo: instance }); } })}
              {...(navigation === undefined ? {} : { navigation })}
              {...(initialInstance === undefined ? {} : { initialInstance, initialFound })}
            />
          ),
        }, {
          id: "incidents",
          label: "Incidents",
          keepMounted: true,
          content: (
            <IncidentsPanel
              api={incidentApi}
              definitionApi={definitionApi}
              isActive={tab === "incidents"}
              {...(navigation === undefined ? {} : { navigation })}
            />
          ),
        }, {
          id: "timers",
          label: "Timers",
          content: (
            <TimerStartsPanel
              api={timerStartsApi}
              {...(navigation === undefined ? {} : { openInstance: (instance: string) => { navigation.navigate({ instance }); } })}
            />
          ),
        }, {
          id: "messages",
          label: "Messages and Signals",
          keepMounted: true,
          content: (
            <SendingWorkspace
              messagesApi={sentMessagesApi}
              signalsApi={sentSignalsApi}
              requests={openMessages}
              operator={operator}
              isActive={tab === "messages"}
              {...(navigation === undefined ? {} : {
                sendTo: tab === "messages" ? navigation.search.sendTo : undefined,
                onSendToTaken: () => {
                  const { sendTo, ...search } = navigation.search;
                  navigation.navigate(search, true);
                },
                onOpenInstance: (instance: string) => { navigation.navigate({ instance }); },
              })}
            />
          ),
        }, {
          id: "claimed-tasks",
          label: "Claimed tasks",
          content: (
            <ClaimedTasksPanel
              api={workApi}
              find={navigation === undefined ? localFindClaimed : navigation.search.findClaimed}
              onFind={(find) => {
                if (navigation === undefined) { setFindClaimed(find); setAfterClaimed(undefined); }
                else navigation.navigate({ tab: "claimed-tasks", ...(find === undefined ? {} : { findClaimed: find }) });
              }}
              after={navigation === undefined ? localAfterClaimed : navigation.search.afterClaimed}
              onPage={(after) => {
                if (navigation === undefined) { setAfterClaimed(after); return; }
                const { findClaimed } = navigation.search;
                navigation.navigate({ tab: "claimed-tasks", ...(findClaimed === undefined ? {} : { findClaimed }), ...(after === undefined ? {} : { afterClaimed: after }) });
              }}
            />
          ),
        }, {
          id: "metrics",
          label: "Process metrics",
          content: <ProcessMetricsWorkspace definitionApi={definitionApi} metricsApi={metricsApi} {...(navigation === undefined ? {} : { navigation })} />,
        }, {
          id: "audit",
          label: "Action history",
          content: <ActionHistoryPanel workApi={workApi} incidentApi={incidentApi} {...(navigation === undefined ? {} : { navigation })} />,
        }]}
      />
    </div>
  );
}
