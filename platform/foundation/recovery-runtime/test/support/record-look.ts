import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { PostgresqlInstanceLookRepository } from "@bpmn-lean/platform-recovery-runtime";
import type { WholeLook } from "@bpmn-lean/platform-recovery-runtime";

/** Stores a whole look to its end and says whether it counts. */
export async function recordLook(runtime: Pick<PostgresqlRuntime, "query" | "transaction">, after: number | null, look: WholeLook, sinceMs = (): number => 0): Promise<boolean> {
  const stored = new PostgresqlInstanceLookRepository(runtime).store(after, look, sinceMs);
  while (!await stored.next());
  return stored.isStored;
}
