/** Product 2's representation-free gateway for one whole reading of a process instance (`readEngineProcess`), from which every copy of it is kept. */
import { readEngineProcess, type EngineHost, type EngineProcessReading } from "@bpmn-lean/engine-api";

import { processIncidents, type ProcessIncidentObservationResult } from "./process-operations-gateway.js";
import {
  engineRequest, processExecution, processOccurrences,
  type ProcessExecutionPublicationObservationResult, type ProcessFlowNodeOccurrenceObservationResult, type ProcessPublicationObservationRequest,
} from "./process-publication-gateway.js";
import { processOpenWork, type ProcessWorkObservationResult } from "./process-work-gateway.js";

export type ProcessReading = Pick<EngineProcessReading, "mark" | "running" | "revision" | "activities" | "lookAgainAtMs"> & Readonly<{
  work: ProcessWorkObservationResult;
  incidents: ProcessIncidentObservationResult;
  execution: ProcessExecutionPublicationObservationResult;
  occurrences: ProcessFlowNodeOccurrenceObservationResult;
}>;

export class BpmnProcessReadingGateway {
  readonly #host: EngineHost;

  constructor(host: EngineHost) {
    this.#host = host;
  }

  async read(request: ProcessPublicationObservationRequest): Promise<ProcessReading> {
    const { mark, running, revision, activities, lookAgainAtMs, work, incidents, execution, occurrences } = await readEngineProcess(engineRequest(this.#host, request));
    return {
      mark, running, revision, activities, lookAgainAtMs, work: processOpenWork(work), incidents: processIncidents(incidents, request.processInstanceId),
      execution: processExecution(execution, request), occurrences: processOccurrences(occurrences, request),
    };
  }
}
