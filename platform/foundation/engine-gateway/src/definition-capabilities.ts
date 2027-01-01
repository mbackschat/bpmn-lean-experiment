/**
 * Product 2's view of a definition's starts: Message starts with the channel that a publication addresses, and Timer
 * starts with the delay the engine resolves for them. A Message start that names no Message has no such channel, so a
 * definition with one would be refused here with a stable code; today the engine refuses it before.
 */
import type { EngineAcceptedDefinitionCompilation, EngineDefinitionCapabilities, EngineDefinitionNotice, EngineTimerSchedule } from "@bpmn-lean/engine-api";
import type {
  PublicDefinitionStartCapabilities,
  PublicMessageName,
  PublicMessageStartCapability,
  PublicOperationMessageChannel,
  PublicTimerStartCapability,
} from "@bpmn-lean/platform-contracts";

export type DefinitionOperationMessageChannel = PublicOperationMessageChannel;
export type DefinitionMessageStartCapability = PublicMessageStartCapability;
export type DefinitionTimerStartCapability = PublicTimerStartCapability;
export type DefinitionStartCapabilities = PublicDefinitionStartCapabilities;

/** The refusal of a definition whose start Product 2 cannot address. */
export const unaddressableMessageStartCode = "platform.messageStartChannel";

export type StartCapabilityMapping =
  | Readonly<{ kind: "mapped"; capabilities: DefinitionStartCapabilities }>
  | Readonly<{ kind: "refused"; code: string; element: string; evidence: string }>;

export function mapDefinitionStartCapabilities(capabilities: EngineDefinitionCapabilities): StartCapabilityMapping {
  const messageStarts: DefinitionMessageStartCapability[] = [];
  const timerStarts: DefinitionTimerStartCapability[] = [];
  for (const start of capabilities.starts) {
    if (start.trigger.kind === "message") {
      const channel = start.trigger.channel;
      if (channel.kind === "unspecifiedMessage") {
        return {
          kind: "refused",
          code: unaddressableMessageStartCode,
          element: start.startEventId,
          evidence: "This Start Event names no Message, so nobody could start the process by one. Choose a Message for it in the modeler, or create one and give it a name.",
        };
      }
      messageStarts.push({ startEventId: start.startEventId, channel: { ...channel } });
    }
    // A one-shot Schedule realizes a delay; a date, a cycle and a Cron expression have none.
    if (start.schedule !== null) {
      timerStarts.push({ startEventId: start.startEventId, durationMs: "durationMs" in start.schedule ? start.schedule.durationMs : null });
    }
  }
  return { kind: "mapped", capabilities: { messageStarts, timerStarts } };
}

/** The names of the Messages that start a process, by the identifier their channel has; one that has no literal name is left out. */
export function startMessageNames(capabilities: EngineDefinitionCapabilities): readonly PublicMessageName[] {
  const names = new Map<string, string>();
  for (const { trigger } of capabilities.starts) {
    if (trigger.kind === "message" && trigger.channel.kind !== "unspecifiedMessage" && trigger.messageName !== null) names.set(trigger.channel.messageId, trigger.messageName);
  }
  return [...names].map(([messageId, name]) => ({ messageId, name }));
}

/** The Message starts that no publication of Product 2 begins, since none carries what the start stores. The version is taken all the same, for its other starts. */
export function contentNotices({ startsNeedingPayload, capabilities: { starts } }: Pick<EngineAcceptedDefinitionCompilation, "startsNeedingPayload" | "capabilities">):
  readonly EngineDefinitionNotice[] {
  const others = starts.some(({ startEventId }) => !startsNeedingPayload.includes(startEventId));
  return startsNeedingPayload.map((element) => ({ code: "platform.messageStartNeedsContent", element,
    detail: "it stores what its Message brings, and a Message sent through the platform cannot bring anything yet. So its Message is refused and starts nothing. " +
      `${others ? "The other Start Events of the process work. For this Message" : startsNeedingPayload.length > 1 ? "No other Start Event of the process works either. For this Message" : "The process has no other Start Event. For the Message"} ` +
      "to start it now, take the data output out of this Start Event and deploy the file again." }));
}

/** The resolved schedule of the Timer start `startEventId`, `null` when the definition publishes no such start. */
export function engineTimerSchedule(capabilities: EngineDefinitionCapabilities, startEventId: string): EngineTimerSchedule | null {
  const selected = capabilities.starts.filter((start) => start.startEventId === startEventId && start.schedule !== null);
  return selected.length === 1 ? selected[0]!.schedule : null;
}

/** The value with every object's keys sorted, so stored and recompiled capabilities compare by content. */
function sortedKeys(value: unknown): unknown {
  if (Array.isArray(value)) return value.map(sortedKeys);
  if (value !== null && typeof value === "object") {
    return Object.fromEntries(Object.keys(value).sort()
      .map((key) => [key, sortedKeys((value as Record<string, unknown>)[key])]));
  }
  return value;
}

function canonical(value: unknown): string {
  return JSON.stringify(sortedKeys(value));
}

/** Whether the stored capabilities are what the definition compiles to now. */
export function sameStartCapabilities(left: DefinitionStartCapabilities, right: DefinitionStartCapabilities): boolean {
  return canonical(left) === canonical(right);
}
