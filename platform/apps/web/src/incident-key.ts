import type { PublicIncident } from "@bpmn-lean/platform-contracts";

/** What names an incident in a row or a link. */
export type NamedIncident = Readonly<{
  hostingInstance: Pick<PublicIncident["hostingInstance"], "processInstanceId">;
  incident: Pick<PublicIncident["incident"], "id">;
}>;

/** The incident that a link names, or `null` where the text names none. */
export function namedIncidentOf(key: string): NamedIncident | null {
  let parts: unknown;
  try {
    parts = JSON.parse(key);
  } catch {
    return null;
  }
  if (!Array.isArray(parts) || parts.length !== 5) return null;
  const [host, processInstanceId, elementId, activation, generation] = parts as readonly unknown[];
  if (typeof host !== "string" || typeof processInstanceId !== "string" || typeof elementId !== "string" ||
      !Number.isSafeInteger(activation) || !Number.isSafeInteger(generation)) return null;
  return {
    hostingInstance: { processInstanceId: host },
    incident: { id: { effectId: { processInstanceId, elementId, activation: activation as number }, generation: generation as number } },
  };
}

export function incidentKey(incident: NamedIncident): string {
  const { effectId } = incident.incident.id;
  return JSON.stringify([
    incident.hostingInstance.processInstanceId,
    effectId.processInstanceId,
    effectId.elementId,
    effectId.activation,
    incident.incident.id.generation,
  ]);
}
