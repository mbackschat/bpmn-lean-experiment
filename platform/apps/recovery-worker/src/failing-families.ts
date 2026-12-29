import { rmSync, writeFileSync } from "node:fs";

import type { RecoveryWorkerFamily } from "./family-loops.js";

/**
 * Keeps in a file which families cannot list or claim their items, and since when, for the health check of a deployment: the
 * worker lives on while other families work, so that nothing else shows it outside the log. The file is there once the worker's
 * start has succeeded, and it is empty while every family works. No file at all counts as a failure, so that of an earlier run goes first.
 */
export class FailingFamilies {
  readonly #path: string;
  readonly #since = new Map<RecoveryWorkerFamily, string>();
  #written: string | null = null;

  constructor(path: string) {
    this.#path = path;
    rmSync(path, { force: true });
  }

  started(): void {
    writeFileSync(this.#path, "");
    this.#written = "";
  }

  /** What a family's last batch showed. */
  note(family: RecoveryWorkerFamily, isFailing: boolean): void {
    if (!isFailing) this.#since.delete(family);
    else if (!this.#since.has(family)) this.#since.set(family, new Date().toISOString());
    let text = "";
    for (const [failing, since] of this.#since) text += `${failing} cannot list or claim its items since ${since}\n`;
    if (text === this.#written) return;
    try {
      writeFileSync(this.#path, text);
      this.#written = text;
    } catch {
      // A full disk is no reason to end the families that work. It may have left the file empty, which would say that all is
      // well; to take it away needs no space. The next batch writes it anew.
      this.#written = null;
      try {
        rmSync(this.#path, { force: true });
      } catch {
        // Nothing more can be told in the file.
      }
    }
  }
}
