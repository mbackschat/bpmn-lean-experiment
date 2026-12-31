import { recoverAtStart } from "@bpmn-lean/platform-recovery-runtime";
import type { StartRecoveryOptions } from "@bpmn-lean/platform-recovery-runtime";

/**
 * The stored starts of one kind that this server could not send, by their IDs. A shared platform's recovery Workers read its rows and try
 * those again; a local platform has none, so its rounds try these. After a restart the recovery at the start fills it anew.
 */
export class UnsentStarts {
  readonly #ids = new Set<string>();

  /** Called by the service that could not send the start, as often as that is so. */
  add(id: string): void {
    this.#ids.add(id);
  }

  /** Tries each once more. One that still cannot be sent stays for the next time and was told when that was first so; any other failure is reported. */
  async sendAll(send: (id: string) => Promise<void>, options: StartRecoveryOptions): Promise<void> {
    const ids = [...this.#ids];
    this.#ids.clear();
    await recoverAtStart(ids, async (id) => {
      try {
        await send(id);
      } catch (error: unknown) {
        if (!this.#ids.has(id)) throw error;
      }
    }, options);
  }
}
