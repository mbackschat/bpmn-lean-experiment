import { recoverAtStart } from "@bpmn-lean/platform-recovery-runtime";
import type { StartRecoveryOptions } from "@bpmn-lean/platform-recovery-runtime";

/**
 * The stored starts of one kind that this server could not send, by their IDs. A shared platform's recovery Workers read its rows and try
 * those again; a local platform has none, so its rounds try these. After a restart the recovery at the start fills it anew.
 */
export class UnsentStarts {
  readonly #ids = new Set<string>();
  /** The last failure that was reported of a start, so that a lasting one is not told in every round. */
  readonly #reported = new Map<string, string>();

  /** Called by the service that could not send the start, as often as that is so. */
  add(id: string): void {
    this.#ids.add(id);
  }

  /**
   * Tries each once more, which `send` does only while the start is `reserved`, so a start that failed for whatever reason stays for the
   * next time. That it still cannot be sent was told when that was first so; any other failure is reported once.
   */
  async sendAll(send: (id: string) => Promise<void>, options: StartRecoveryOptions): Promise<void> {
    const ids = [...this.#ids];
    this.#ids.clear();
    await recoverAtStart(ids, async (id) => {
      try {
        await send(id);
        this.#reported.delete(id);
      } catch (error: unknown) {
        if (this.#ids.has(id)) return;
        this.#ids.add(id);
        if (this.#reported.get(id) === String(error)) return;
        this.#reported.set(id, String(error));
        throw error;
      }
    }, options);
  }
}
