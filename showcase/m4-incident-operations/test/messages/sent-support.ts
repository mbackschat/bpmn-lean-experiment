import assert from "node:assert/strict";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { after, before } from "node:test";

import { decodeDefinitionDeployResult, decodeProcessInstanceStartResult, definitionVersionStartPath, executionPublicationPath } from "@bpmn-lean/platform-contracts";

import { migrate, startTemporal, withDatabase } from "../restore/restore-support.ts";
import type { Platform, Temporal } from "../restore/restore-support.ts";

/** A Temporal and a PostgreSQL database for the tests of one file, `what` naming both, from before its first test until after its last one. */
export function sentCommandsHost(what: string): Readonly<{ database: string; temporal: () => Temporal }> {
  const base = process.env.BPMN_TEST_POSTGRES_URL;
  if (base === undefined) throw new TypeError("BPMN_TEST_POSTGRES_URL is required");
  const databaseName = `bpmn_sent_${what}_${String(process.pid)}`;
  const databaseUrl = new URL(base);
  databaseUrl.pathname = `/${databaseName}`;
  const database = databaseUrl.toString();
  let directory: string | null = null;
  let temporal: Temporal | null = null;
  before(async () => {
    directory = await mkdtemp(join(tmpdir(), `bpmn-lean-sent-${what}-`));
    await withDatabase(base, async (sql) => await sql(`CREATE DATABASE ${databaseName}`));
    await migrate(database);
    temporal = await startTemporal(join(directory, "temporal.db"));
    await temporal.serve();
  });
  after(async () => {
    try {
      await temporal?.stop();
    } finally {
      await withDatabase(base, async (sql) => await sql(`DROP DATABASE IF EXISTS ${databaseName} WITH (FORCE)`));
      if (directory !== null) await rm(directory, { recursive: true, force: true });
    }
  });
  return {
    database,
    temporal: () => {
      if (temporal === null) throw new Error("Temporal is there from the first test on.");
      return temporal;
    },
  };
}

export const definitions = (what: string): string =>
  `<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="Definitions" targetNamespace="urn:${what}">`;

export async function untilStatus(platform: Platform, processInstanceId: string, wanted: string): Promise<void> {
  await platform.until(executionPublicationPath({ processInstanceId, afterRevision: 0 }), `the instance as ${wanted}`, (body) =>
    (body as Readonly<{ current?: Readonly<{ state?: Readonly<{ status?: string }> }> }>).current?.state?.status === wanted);
}

export async function deploy(platform: Platform, sourceId: string, content: string, semanticProfile = "cibseven-2.2.0"): Promise<void> {
  const { status, body } = await platform.ask("POST", `/api/v1/definitions?sourceId=${sourceId}&semanticProfile=${semanticProfile}`, { type: "application/bpmn+xml", content });
  assert.equal(status, 201, JSON.stringify(body));
  assert.equal(decodeDefinitionDeployResult(body).status, "deployed");
}

/** Starts the first version of a process by hand and returns the instance. */
export async function startInstance(platform: Platform, processId: string, businessKey: string): Promise<string> {
  const content = JSON.stringify({ initialVariables: [], businessKey });
  const { status, body } = await platform.ask("PUT", definitionVersionStartPath(processId, 1, `${processId} ${businessKey}`), { type: "application/json", content });
  assert.equal(status, 201, JSON.stringify(body));
  const result = decodeProcessInstanceStartResult(body);
  if (result.status !== "started") throw new Error(JSON.stringify(result));
  return result.instance.processInstanceId;
}

/** The first answer to that Message or Signal is refused when it is written down, after so many seconds, as where the server ends before. The count outlives what is rolled back. */
export async function loseTheFirstAnswer(database: string, commandId: string, seconds = 0): Promise<void> {
  await withDatabase(database, async (sql) => {
    await sql(`CREATE SEQUENCE public.answers_to_${commandId}`);
    await sql(`CREATE FUNCTION public.lose_answer_to_${commandId}() RETURNS trigger LANGUAGE plpgsql AS $$
      BEGIN
        IF nextval('public.answers_to_${commandId}') = 1 THEN
          PERFORM pg_sleep(${String(seconds)});
          RAISE EXCEPTION 'the answer is lost';
        END IF;
        RETURN NEW;
      END $$`);
    await sql(`CREATE TRIGGER lose_answer_to_${commandId} BEFORE UPDATE ON bpmn_platform.operate_sent_commands
      FOR EACH ROW WHEN (NEW.answered_at_epoch_ms IS NOT NULL AND NEW.command_id = '${commandId}'::bytea) EXECUTE FUNCTION public.lose_answer_to_${commandId}()`);
  });
}

/** Whether a server waits in `loseTheFirstAnswer` just now, so that the engine is through with the command. */
export async function isWritingAnAnswer(database: string): Promise<boolean> {
  return await withDatabase(database, async (sql) => (await sql("SELECT 1 FROM pg_stat_activity WHERE datname = current_database() AND wait_event = 'PgSleep'")).length > 0);
}
