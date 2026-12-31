/**
 * A step that failed in a called process of another file, repeated and cancelled over a real Temporal and a real PostgreSQL in shared mode,
 * where the recovery Worker alone brings an action to the engine. The answer of the engine to the first request of each action is lost.
 *
 * It takes about half a minute. Each wait ends by itself after 30 seconds, and each of the two tests after the 90 seconds of its script.
 */
import assert from "node:assert/strict";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { after, before, test } from "node:test";
import type { TestContext } from "node:test";

import {
  decodeDefinitionDeployResult, decodeIncidentActionResult, decodeIncidentAuditPage, decodeProcessInstanceStartResult, decodePublicIncidentSnapshot, definitionVersionStartPath,
  executionPublicationPath, incidentActionPath, incidentAuditPath, incidentsPath,
} from "@bpmn-lean/platform-contracts";
import type { PublicIncident } from "@bpmn-lean/platform-contracts";
import { EffectResultKind } from "@bpmn-lean/temporal-host/worker";

import type { EffectRegistration } from "../../src/host-worker.ts";
import { migrate, startTemporal, withDatabase, withPlatform } from "../restore/restore-support.ts";
import type { Platform, Temporal } from "../restore/restore-support.ts";

const base = process.env.BPMN_TEST_POSTGRES_URL;
if (base === undefined) throw new TypeError("BPMN_TEST_POSTGRES_URL is required");
const databaseName = `bpmn_called_incident_${String(process.pid)}`;
const databaseUrl = new URL(base);
databaseUrl.pathname = `/${databaseName}`;
const database = databaseUrl.toString();

/** A file of one process that takes one step. */
const file = (processId: string, stepId: string, step: string) => `<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL"
  xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="Definitions" targetNamespace="urn:incident-in-called-process">
  <bpmn:process id="${processId}" isExecutable="true"><bpmn:startEvent id="Start"/>${step}<bpmn:endEvent id="End"/>
  <bpmn:sequenceFlow id="In" sourceRef="Start" targetRef="${stepId}"/><bpmn:sequenceFlow id="Out" sourceRef="${stepId}" targetRef="End"/></bpmn:process></bpmn:definitions>`;
const payment = file("Payment", "Send", '<bpmn:serviceTask id="Send" name="Send the bill" camunda:type="external" camunda:topic="mail"/>');
const order = file("Order", "Pay", '<bpmn:callActivity id="Pay" name="Collect the money" calledElement="Payment"/>');

/** The instances whose mail was asked for, one entry for each call of the handler. */
const asked: string[] = [];
let isMailServerDown = true;
const mail: EffectRegistration = {
  protocol: "urn:bpmn-lean:effect-protocol:camunda-external-task-v1", operation: "mail",
  handler: async ({ occurrence }) => {
    asked.push(occurrence.processInstanceId);
    return isMailServerDown ? { kind: EffectResultKind.TechnicalFailure } : { kind: EffectResultKind.Success, outputs: [] };
  },
};
const callsFor = (called: string) => asked.filter((instance) => instance === called).length;

const directory = await mkdtemp(join(tmpdir(), "bpmn-lean-called-incident-"));
let temporal: Temporal | null = null;

before(async () => {
  await withDatabase(base, async (sql) => await sql(`CREATE DATABASE ${databaseName}`));
  await migrate(database);
  await loseEveryFirstAnswer();
  temporal = await startTemporal(join(directory, "temporal.db"));
  await temporal.serve([mail]);
});

after(async () => {
  try {
    await temporal?.stop();
  } finally {
    await withDatabase(base, async (sql) => await sql(`DROP DATABASE IF EXISTS ${databaseName} WITH (FORCE)`));
    await rm(directory, { recursive: true, force: true });
  }
});

test("a step that failed in a called process of another file is found and repeated once, although the answer was lost, and the order ends", async (context) => {
  await withPlatform(database, temporal!, async (platform) => {
    const checksum = await deploy(platform, "payment.bpmn", payment);
    await deploy(platform, "order.bpmn", order);
    const found = await failedMail(platform, context, "repeated", checksum);
    const called = found.incident.id.effectId.processInstanceId;
    for (const text of ["the BILL", "ORDER-repeated"]) {
      await platform.until(incidentsPath(text), `the incident by "${text}"`, (body) => decodePublicIncidentSnapshot(body).incidents.some(({ incident }) => incident.id.effectId.processInstanceId === called));
    }

    isMailServerDown = false;
    const [retry] = found.availableInteractions;
    await act(platform, context, "repeat-1", retry, 1);
    await untilStatus(platform, found, "completed");
    await untilNoIncident(platform);
    assert.equal((await send(platform, "repeat-1", retry)).status, 200, "the action is known after the order ended");
    assert.equal(callsFor(called), 4, "three calls until the incident, and one for the Retry however often it was sent");
  });
});

test("Cancel at such a step ends the order with the instance it called, although the answer was lost, and calls no handler", async (context) => {
  await withPlatform(database, temporal!, async (platform) => {
    isMailServerDown = true;
    const found = await failedMail(platform, context, "cancelled");
    const called = found.incident.id.effectId.processInstanceId;
    const [, cancel] = found.availableInteractions;
    assert.equal(cancel?.processInstanceId, found.hostingInstance.processInstanceId);
    await act(platform, context, "cancel-1", cancel, 2);
    await untilStatus(platform, found, "cancelled");
    await untilNoIncident(platform);
    assert.equal(callsFor(called), 3);
  });
});

/** Starts an order and waits for the incident of its mail, whose called process the platform names. */
async function failedMail(platform: Platform, context: TestContext, startId: string, checksum?: string): Promise<PublicIncident> {
  const startedAt = Date.now();
  const content = JSON.stringify({ initialVariables: [], businessKey: `ORDER-${startId}` });
  const { status, body } = await platform.ask("PUT", definitionVersionStartPath("Order", 1, startId), { type: "application/json", content });
  assert.equal(status, 201, JSON.stringify(body));
  const result = decodeProcessInstanceStartResult(body);
  if (result.status !== "started") throw new Error(JSON.stringify(result));
  const hosting = result.instance.processInstanceId;
  const ofOrder = (snapshot: unknown) => decodePublicIncidentSnapshot(snapshot).incidents.find(({ hostingInstance }) => hostingInstance.processInstanceId === hosting);
  const found = ofOrder(await platform.until(incidentsPath(), "the incident of the mail", (snapshot) => ofOrder(snapshot) !== undefined));
  context.diagnostic(`the incident was listed ${String(Date.now() - startedAt)} ms after the start`);
  assert.ok(found !== undefined);
  const { incident: { id, calledProcess }, stepName } = found;
  assert.notEqual(id.effectId.processInstanceId, hosting);
  assert.deepEqual([id.effectId.elementId, id.generation, stepName], ["Send", 1, "Send the bill"]);
  assert.deepEqual([calledProcess?.processId, calledProcess?.version], ["Payment", 1]);
  if (checksum !== undefined) assert.equal(calledProcess?.sourceSha256, checksum);
  return found;
}

const send = async (platform: Platform, actionId: string, interaction: unknown) =>
  await platform.ask("PUT", incidentActionPath(actionId), { type: "application/json", content: JSON.stringify(interaction) });

/** Sends the action and sends it again while nobody knows its outcome, until the recovery Worker has it from the engine; `earlier` counts the actions with this one. */
async function act(platform: Platform, context: TestContext, actionId: string, interaction: unknown, earlier: number): Promise<void> {
  const sentAt = Date.now();
  for (const time of ["first", "second"]) {
    const { status, body } = await send(platform, actionId, interaction);
    assert.ok(status === 202 || (status === 200 && time === "second"), JSON.stringify(body));
  }
  const events = (body: unknown) => decodeIncidentAuditPage(body).events.filter((event) => event.actionId === actionId).map(({ outcome }) => outcome);
  const audit = await platform.until(incidentAuditPath({}), `the end of ${actionId}`, (body) => events(body).includes("committed"));
  context.diagnostic(`${actionId} was committed ${String(Date.now() - sentAt)} ms after it was sent`);
  assert.deepEqual(events(audit), ["reserved", "committed"]);
  const { status, body } = await send(platform, actionId, interaction);
  assert.deepEqual([status, decodeIncidentActionResult(body).state], [200, "committed"]);
  const [answers] = await withDatabase(database, async (sql) => await sql("SELECT last_value::int AS count FROM public.engine_answers"));
  assert.ok(Number(answers?.["count"]) >= 2 * earlier, "the engine answered each action twice, and its first answer was lost");
}

async function untilStatus(platform: Platform, { hostingInstance: { processInstanceId } }: PublicIncident, wanted: string): Promise<void> {
  await platform.until(executionPublicationPath({ processInstanceId, afterRevision: 0 }), `the order as ${wanted}`, (body) =>
    (body as Readonly<{ current?: Readonly<{ state?: Readonly<{ status?: string }> }> }>).current?.state?.status === wanted);
}

async function untilNoIncident(platform: Platform): Promise<void> {
  await platform.until(incidentsPath(), "a whole list without an incident", (body) => {
    const { incidents, unsupportedIncidents, unread } = decodePublicIncidentSnapshot(body);
    return incidents.length === 0 && unsupportedIncidents === undefined && unread === undefined;
  });
}

async function deploy(platform: Platform, sourceId: string, content: string): Promise<string> {
  const { status, body } = await platform.ask("POST", `/api/v1/definitions?sourceId=${sourceId}&semanticProfile=cibseven-2.2.0`, { type: "application/bpmn+xml", content });
  assert.equal(status, 201, JSON.stringify(body));
  const result = decodeDefinitionDeployResult(body);
  if (result.status !== "deployed") throw new Error(JSON.stringify(result));
  return result.definition.source.sha256;
}

/** From now on every other answer of the engine is refused when it is written down, as if the Worker had stopped before. The count outlives what is rolled back. */
async function loseEveryFirstAnswer(): Promise<void> {
  await withDatabase(database, async (sql) => {
    await sql("CREATE SEQUENCE public.engine_answers");
    await sql(`CREATE FUNCTION public.lose_every_first_answer() RETURNS trigger LANGUAGE plpgsql AS $$
      BEGIN
        IF nextval('public.engine_answers') % 2 = 1 THEN RAISE EXCEPTION 'the answer of the engine is lost'; END IF;
        RETURN NEW;
      END $$`);
    await sql(`CREATE TRIGGER lose_every_first_answer BEFORE UPDATE ON bpmn_platform.operate_incident_actions
      FOR EACH ROW WHEN (NEW.state = 'committed') EXECUTE FUNCTION public.lose_every_first_answer()`);
  });
}
