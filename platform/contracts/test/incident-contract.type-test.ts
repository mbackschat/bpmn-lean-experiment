import type {
  IncidentAuditPage,
  IncidentAuditRequest,
} from "../src/incident-audit.js";
import type {
  IncidentActionRequest,
  IncidentActionResult,
  PublicIncident,
  PublicIncidentSnapshot,
} from "../src/incidents.js";

declare const incident: PublicIncident;
declare const snapshot: PublicIncidentSnapshot;
declare const action: IncidentActionRequest;
declare const result: IncidentActionResult;
declare const auditRequest: IncidentAuditRequest;
declare const auditPage: IncidentAuditPage;

// @ts-expect-error nested effect occurrence identity is immutable
incident.incident.effect.id.activation = 2;
// @ts-expect-error complete hosting definition identity is deeply immutable
incident.hostingInstance.definition.source.sha256 = "0".repeat(64);
// @ts-expect-error available interactions are immutable tuples
incident.availableInteractions.push(action);
// @ts-expect-error aggregate incident order is immutable
snapshot.incidents.push(incident);
// A reader has to expect an incomplete list, whose instances it may not be told.
// @ts-expect-error the note is present only in an incomplete list
snapshot.unread.causes;
// @ts-expect-error the instances are named only where the reader may see every instance
snapshot.unread?.instances.length;
// @ts-expect-error the note is immutable
snapshot.unread?.causes.push({ cause: "unknown", processInstances: 1, sinceEpochMs: 1 });
// @ts-expect-error action incident identity is immutable
action.incidentId.generation = 2;
// The generation is the engine's failure count for the effect, not a closed literal.
action.incidentId.generation satisfies number;
// @ts-expect-error action results are deeply immutable
result.interaction.incidentId.effectId.elementId = "changed";
// @ts-expect-error audit filters are immutable
auditRequest.actorId = "changed";
// @ts-expect-error audit pages are deeply immutable
auditPage.events[0].outcome = "committed";
