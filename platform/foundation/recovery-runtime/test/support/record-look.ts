import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { PostgresqlInstanceLookRepository } from "@bpmn-lean/platform-recovery-runtime";
import type { ListedInstance, WholeLook } from "@bpmn-lean/platform-recovery-runtime";

type ToldLook = Omit<WholeLook, "listed"> & Readonly<{ listed: readonly ListedInstance[] }>;

/** Stores a whole look to its end and says whether it counts. */
export async function recordLook(runtime: Pick<PostgresqlRuntime, "query" | "transaction">, after: number | null, look: ToldLook, sinceMs = (): number => 0): Promise<boolean> {
  const stored = new PostgresqlInstanceLookRepository(runtime).store(after, { ...look, listed: new Map(look.listed.map((instance) => [instance.processInstanceId, instance])) }, sinceMs);
  while (!await stored.next());
  return stored.isStored;
}
