import { AsyncLocalStorage } from "node:async_hooks";

import { snapshotActorContext } from "./actor-context.js";
import type { ActorContext } from "./actor-context.js";
import type { ActorResolver } from "./fake-actor-resolver.js";

/** Somebody asked who acts where no request of a person is at work. */
export class NoActorError extends Error {
  override readonly name = "NoActorError";

  constructor() {
    super("no person is known here: this work belongs to no request, or to one whose work has ended");
  }
}

/**
 * Resolves the person of the request at work, so that two requests at once never see each other's.
 *
 * The person ends with the work given to `within`. What that work left running and asks later gets an error and not the
 * person, who by then may have signed out or lost a group.
 */
export class RequestActors implements ActorResolver {
  readonly #requests = new AsyncLocalStorage<{ actor: ActorContext | null }>();

  resolveActor(): ActorContext {
    const actor = this.#requests.getStore()?.actor ?? null;
    if (actor === null) throw new NoActorError();
    return actor;
  }

  /** Does `work` as `actor`, to the end of the promise that it returns. */
  async within<T>(actor: ActorContext, work: () => Promise<T>): Promise<T> {
    const request: { actor: ActorContext | null } = { actor: snapshotActorContext(actor) };
    return await this.#requests.run(request, async () => {
      try {
        return await work();
      } finally {
        request.actor = null;
      }
    });
  }
}
