/**
 * Messages that a program sends by their names, over a real Temporal and a real PostgreSQL in shared mode: to an order that waits, and to a
 * process that begins with one, both as models made for CIB Seven have them. It takes about three minutes, most of them for the last
 * two tests, where the server cannot store an answer, or ends before it does, and the recovery Worker brings it after half a minute.
 */
import assert from "node:assert/strict";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { after, before, test } from "node:test";
import { setTimeout as delay } from "node:timers/promises";

import {
  decodeDefinitionDeployResult, decodeProcessInstanceStartResult, decodeSentMessage, decodeWorkTaskSnapshot, definitionVersionStartPath, executionPublicationPath, sentMessagePath, workTasksPath,
} from "@bpmn-lean/platform-contracts";
import type { MessageResult, SendMessageRequest } from "@bpmn-lean/platform-contracts";

import { migrate, startTemporal, withDatabase, withPlatform } from "../restore/restore-support.ts";
import type { Platform, Temporal } from "../restore/restore-support.ts";

const base = process.env.BPMN_TEST_POSTGRES_URL;
if (base === undefined) throw new TypeError("BPMN_TEST_POSTGRES_URL is required");
const databaseName = `bpmn_sent_messages_${String(process.pid)}`;
const databaseUrl = new URL(base);
databaseUrl.pathname = `/${databaseName}`;
const database = databaseUrl.toString();

const head = `<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="Definitions" targetNamespace="urn:sent-messages">`;
/** An order that is paid in two parts, each by the same Message, so that one that arrives twice would end it. */
const order = `${head}<bpmn:message id="Paid" name="payment received"/><bpmn:process id="Order" isExecutable="true">
  <bpmn:startEvent id="Start"/><bpmn:receiveTask id="First" messageRef="Paid"/><bpmn:receiveTask id="Second" messageRef="Paid"/><bpmn:endEvent id="End"/>
  <bpmn:sequenceFlow id="A" sourceRef="Start" targetRef="First"/><bpmn:sequenceFlow id="B" sourceRef="First" targetRef="Second"/><bpmn:sequenceFlow id="C" sourceRef="Second" targetRef="End"/>
</bpmn:process></bpmn:definitions>`;
const complaint = `${head}<bpmn:message id="Complained" name="complaint received"/><bpmn:process id="Complaint" isExecutable="true">
  <bpmn:startEvent id="Start"><bpmn:messageEventDefinition id="Trigger" messageRef="Complained"/></bpmn:startEvent><bpmn:userTask id="Answer" name="Answer the complaint" camunda:candidateGroups="reviewers"/><bpmn:endEvent id="End"/>
  <bpmn:sequenceFlow id="A" sourceRef="Start" targetRef="Answer"/><bpmn:sequenceFlow id="B" sourceRef="Answer" targetRef="End"/>
</bpmn:process></bpmn:definitions>`;

const directory = await mkdtemp(join(tmpdir(), "bpmn-lean-sent-messages-"));
let temporal: Temporal | null = null;

before(async () => {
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
    await rm(directory, { recursive: true, force: true });
  }
});

const payment = (businessKey: string): SendMessageRequest => ({ name: "payment received", receivers: "waiting", businessKey, variables: [{ name: "amount", value: { kind: "integer", value: 50 } }] });

test("a Message reaches the order that waits for it once, however often it is sent, and begins a process whose task is listed", async (context) => {
  await withPlatform(database, temporal!, async (platform) => {
    await deploy(platform, "order.bpmn", order);
    await deploy(platform, "complaint.bpmn", complaint);
    const [paid, other] = [await startOrder(platform, "4711"), await startOrder(platform, "4712")];
    const delivered = { kind: "delivered", instance: { processInstanceId: paid, hostingProcessInstanceId: paid } };

    const sentAt = Date.now();
    assert.deepEqual(await sent(platform, "payment 1", payment("4711")), [200, delivered]);
    context.diagnostic(`a Message to a waiting order was answered after ${String(Date.now() - sentAt)} ms`);
    for (let time = 0; time < 3; time += 1) assert.deepEqual(await sent(platform, "payment 1", payment("4711")), [200, delivered]);
    assert.equal((await put(platform, "payment 1", payment("4712"))).status, 409);
    await untilStatus(platform, paid, "running");
    assert.deepEqual(await sent(platform, "payment 2", payment("4711")), [200, delivered]);
    await untilStatus(platform, paid, "completed");
    assert.deepEqual(await sent(platform, "payment 3", payment("4711")), [409, { kind: "noReceiver" }]);
    await untilStatus(platform, other, "running");

    const [status, begun] = await sent(platform, "complaint", { name: "complaint received", receivers: "waitingOrStart", businessKey: "4711", variables: [{ name: "text", value: { kind: "string", value: "broken" } }] });
    assert.ok(status === 200 && begun.kind === "started", JSON.stringify(begun));
    assert.deepEqual(await sent(platform, "complaint", { name: "complaint received", receivers: "waitingOrStart", businessKey: "4711", variables: [{ name: "text", value: { kind: "string", value: "broken" } }] }), [200, begun]);
    const isListed = async () => decodeWorkTaskSnapshot((await platform.ask("GET", workTasksPath())).body).tasks.filter(({ task }) => task.id.processInstanceId === begun.instance.processInstanceId).length;
    const startedAt = Date.now();
    while (await isListed() === 0 && Date.now() - startedAt < 90_000) await delay(500);
    context.diagnostic(`the task of the process that the Message began was listed after ${String(Date.now() - startedAt)} ms`);
    assert.equal(await isListed(), 1);
  });
});

test("an answer that the server could not store is told all the same, and the recovery Worker stores it", async (context) => {
  await withPlatform(database, temporal!, async (platform) => {
    const paid = await startOrder(platform, "4713");
    const delivered = { kind: "delivered", instance: { processInstanceId: paid, hostingProcessInstanceId: paid } };
    await loseTheFirstAnswer("lost");
    assert.deepEqual(await sent(platform, "lost", payment("4713")), [200, delivered]);
    const asked = async () => { const { status, body } = await platform.ask("GET", sentMessagePath("lost")); return [status, decodeSentMessage(body).result] as const; };
    assert.deepEqual(await asked(), [503, { kind: "undecided" }]);
    const from = Date.now();
    while ((await asked())[0] !== 200 && Date.now() - from < 60_000) await delay(500);
    context.diagnostic(`the recovery Worker stored the answer after ${String(Date.now() - from)} ms`);
    assert.deepEqual(await asked(), [200, delivered]);
    await untilStatus(platform, paid, "running");
  });
});

test("a server that is killed in the middle of a sending loses nothing, and the same Message sent to the next one is not delivered twice", async (context) => {
  const message = payment("4714");
  const paid = await withPlatform(database, temporal!, async (platform) => {
    const waiting = await startOrder(platform, "4714");
    await loseTheFirstAnswer("killed", 20);
    const unanswered = put(platform, "killed", message).then(() => "answered", () => "broken off");
    // The engine has delivered it once the server writes the answer down, which takes longer than the server lives.
    for (const endsAt = Date.now() + 20_000; !await isWritingAnAnswer(); await delay(100)) {
      if (Date.now() > endsAt) throw new Error("the server never wrote the answer");
    }
    await platform.killServer();
    assert.equal(await unanswered, "broken off");
    return waiting;
  });
  await withPlatform(database, temporal!, async (platform) => {
    const delivered = { kind: "delivered", instance: { processInstanceId: paid, hostingProcessInstanceId: paid } };
    const from = Date.now();
    assert.deepEqual(await sent(platform, "killed", message), [200, delivered]);
    context.diagnostic(`the next server told the answer after ${String(Date.now() - from)} ms`);
    await untilStatus(platform, paid, "running");
    assert.deepEqual(await sent(platform, "second part", message), [200, delivered], "the order still waits for its second part");
    await untilStatus(platform, paid, "completed");
  });
});

const put = async (platform: Platform, commandId: string, request: SendMessageRequest) =>
  await platform.ask("PUT", sentMessagePath(commandId), { type: "application/json", content: JSON.stringify(request) });

/** Sends the Message, and sends it again where the answer asks for that, as a program does. */
async function sent(platform: Platform, commandId: string, request: SendMessageRequest): Promise<readonly [number, MessageResult]> {
  for (let attempt = 1; ; attempt += 1) {
    const { status, body, headers } = await put(platform, commandId, request);
    if (status !== 503 || headers.get("retry-after") === null || attempt === 5) return [status, decodeSentMessage(body).result];
    await delay(1_000);
  }
}

async function startOrder(platform: Platform, businessKey: string): Promise<string> {
  const content = JSON.stringify({ initialVariables: [], businessKey });
  const { status, body } = await platform.ask("PUT", definitionVersionStartPath("Order", 1, `order ${businessKey}`), { type: "application/json", content });
  assert.equal(status, 201, JSON.stringify(body));
  const result = decodeProcessInstanceStartResult(body);
  if (result.status !== "started") throw new Error(JSON.stringify(result));
  return result.instance.processInstanceId;
}

async function untilStatus(platform: Platform, processInstanceId: string, wanted: string): Promise<void> {
  await platform.until(executionPublicationPath({ processInstanceId, afterRevision: 0 }), `the order as ${wanted}`, (body) =>
    (body as Readonly<{ current?: Readonly<{ state?: Readonly<{ status?: string }> }> }>).current?.state?.status === wanted);
}

async function deploy(platform: Platform, sourceId: string, content: string): Promise<void> {
  const { status, body } = await platform.ask("POST", `/api/v1/definitions?sourceId=${sourceId}&semanticProfile=cibseven-2.2.0`, { type: "application/bpmn+xml", content });
  assert.equal(status, 201, JSON.stringify(body));
  assert.equal(decodeDefinitionDeployResult(body).status, "deployed");
}

/** The first answer to that Message is refused when it is written down, after so many seconds, as where the server ends before. The count outlives what is rolled back. */
async function loseTheFirstAnswer(commandId: string, seconds = 0): Promise<void> {
  await withDatabase(database, async (sql) => {
    await sql(`CREATE SEQUENCE public.answers_to_${commandId}`);
    await sql(`CREATE FUNCTION public.lose_answer_to_${commandId}() RETURNS trigger LANGUAGE plpgsql AS $$
      BEGIN
        IF nextval('public.answers_to_${commandId}') = 1 THEN
          PERFORM pg_sleep(${String(seconds)});
          RAISE EXCEPTION 'the answer to the Message is lost';
        END IF;
        RETURN NEW;
      END $$`);
    await sql(`CREATE TRIGGER lose_answer_to_${commandId} BEFORE UPDATE ON bpmn_platform.operate_sent_commands
      FOR EACH ROW WHEN (NEW.answered_at_epoch_ms IS NOT NULL AND NEW.command_id = '${commandId}'::bytea) EXECUTE FUNCTION public.lose_answer_to_${commandId}()`);
  });
}

async function isWritingAnAnswer(): Promise<boolean> {
  return await withDatabase(database, async (sql) => (await sql("SELECT 1 FROM pg_stat_activity WHERE datname = current_database() AND wait_event = 'PgSleep'")).length > 0);
}
