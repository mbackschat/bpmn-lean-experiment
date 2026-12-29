import { silenceLimitMs } from "@bpmn-lean/platform-recovery-runtime";

/**
 * For how long the engine can still tell the steps of an instance that ended. The client sets no deadline of its own, and what is
 * read from the store waits for this answer: where none comes within `silenceLimitMs` the period told last is taken, and `null`
 * where none was told since this process began.
 */
export class EngineRetention {
  #lastMs: number | null = null;

  constructor(private readonly engine: Readonly<{ historyRetentionMs(): Promise<number | null> }>) {}

  async read(): Promise<Readonly<{ retentionMs: number | null; failure: Readonly<{ error: unknown }> | null }>> {
    let timer: ReturnType<typeof setTimeout> | undefined;
    const silence = new Promise<never>((_resolve, reject) => {
      timer = setTimeout(() => { reject(new Error("the engine did not tell in time for how long Temporal keeps an ended Run")); }, silenceLimitMs);
    });
    try {
      const asked = this.engine.historyRetentionMs().then((retentionMs) => { this.#lastMs = retentionMs ?? this.#lastMs; });
      await Promise.race([asked, silence]);
      return { retentionMs: this.#lastMs, failure: null };
    } catch (error: unknown) {
      return { retentionMs: this.#lastMs, failure: { error } };
    } finally {
      clearTimeout(timer);
    }
  }
}
