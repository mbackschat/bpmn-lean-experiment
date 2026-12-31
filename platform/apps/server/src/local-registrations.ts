import { GrowingPauses } from "@bpmn-lean/platform-definitions";
import type { DefinitionDeploymentService, DefinitionStartService, MessageStartPublicationService, UnsentStarts } from "@bpmn-lean/platform-definitions";

import type { CloseableResource } from "./runtime.js";

/** The pause between two looks for what the engine has not taken; a recovery of versions itself asks for up to 7.75 s. */
export const engineRoundEveryMs = 10_000;

type RegistrationRoundsOptions = Readonly<{
  service: Pick<DefinitionDeploymentService, "reconcileAll">;
  direct: Readonly<{ unsent: Pick<UnsentStarts, "sendAll">; service: Pick<DefinitionStartService, "sendReserved"> }>;
  message: Readonly<{ unsent: Pick<UnsentStarts, "sendAll">; service: Pick<MessageStartPublicationService, "sendReserved"> }>;
  reportFailure: (error: unknown) => void;
  pauseMs?: number;
  /** In milliseconds of a clock that never goes back. */
  now?: () => number;
  wait?: (run: () => void, ms: number) => ReturnType<typeof setTimeout>;
}>;

/**
 * Local mode's repeated registrations of the versions that the engine has not taken, and then the stored starts that could not be sent,
 * beside the server from its start on; in shared mode the recovery Workers do both. So a version told as saved is taken and a start told
 * as stored is sent by itself, once what holds it up is gone. What stays held up is asked for ever more rarely, down to every five minutes:
 * a version kept back by what it calls can wait for months. Closing it begins no further round and waits for the running one.
 */
export function startRegistrationRounds({ service, direct, message, reportFailure, pauseMs = engineRoundEveryMs, now, wait = setTimeout }: RegistrationRoundsOptions): CloseableResource {
  let closed = false;
  let timer: ReturnType<typeof setTimeout> | undefined;
  let running: Promise<void> = Promise.resolve();
  const [versions, directStarts, messageStarts] = [new GrowingPauses(pauseMs, now), new GrowingPauses(pauseMs, now), new GrowingPauses(pauseMs, now)];
  const round = async (): Promise<void> => {
    await service.reconcileAll({ reportFailure, pauses: versions });
    await direct.unsent.sendAll((processInstanceId) => direct.service.sendReserved(processInstanceId), { reportFailure, pauses: directStarts });
    await message.unsent.sendAll((publicationId) => message.service.sendReserved(publicationId), { reportFailure, pauses: messageStarts });
    next();
  };
  const next = (): void => {
    if (!closed) timer = wait(() => { running = round(); }, pauseMs);
  };
  next();
  return { close: async () => {
    closed = true;
    clearTimeout(timer);
    await running;
  } };
}
