import type { DefinitionDeploymentService } from "@bpmn-lean/platform-definitions";

import type { CloseableResource } from "./runtime.js";

/** The pause between two looks for versions that the engine has not taken; a recovery itself asks for up to 7.75 s. */
const pauseMs = 10_000;

type RegistrationRoundsOptions = Readonly<{
  service: Pick<DefinitionDeploymentService, "reconcileAll">;
  reportFailure: (error: unknown) => void;
  wait?: (run: () => void, ms: number) => ReturnType<typeof setTimeout>;
}>;

/**
 * Local mode's repeated registrations of the versions that the engine has not taken, beside the server from its start on; in shared mode
 * the recovery Workers make them. So a version told as saved is taken by itself, once what holds it up is gone. Closing it begins no
 * further round and waits for the running one.
 */
export function startRegistrationRounds({ service, reportFailure, wait = setTimeout }: RegistrationRoundsOptions): CloseableResource {
  let closed = false;
  let timer: ReturnType<typeof setTimeout> | undefined;
  let running: Promise<void> = Promise.resolve();
  const round = async (): Promise<void> => {
    await service.reconcileAll({ reportFailure });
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
