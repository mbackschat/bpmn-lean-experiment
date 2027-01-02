/**
 * Two people who work at the same time under their own names, over a real Temporal and a real PostgreSQL in shared mode: both reach the
 * platform's server only through a gateway, as the sign-in guide has an installation set up. A third one without any group runs the guide's check.
 *
 * It takes about half a minute. Each wait ends by itself after 30 seconds, and each test after the 90 seconds of its script.
 */
import assert from "node:assert/strict";
import { mkdtemp, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { after, before, test } from "node:test";
import { setTimeout as delay } from "node:timers/promises";

import {
  claimedTasksPath, decodeDefinitionDeployResult, decodeProcessInstanceSearchPage, decodeProcessInstanceStartResult, decodePublicMe, decodeWorkAuditPage, decodeWorkClaimResult,
  decodeWorkCompletionResult, decodeWorkTaskSnapshot, definitionVersionStartPath, freedClaimPath, mePath, pagePersonHeaderName, personHeaderName, personHeaderValue, processInstancesPath,
  workAuditPath, workTaskClaimPath, workTaskCompletionPath, workTasksPath,
} from "@bpmn-lean/platform-contracts";
import type { PublicWorkTask } from "@bpmn-lean/platform-contracts";

import { browserOf, readPrintedCheck } from "../../../../scripts/sign-in-guide-check.ts";
import { startSignInGateway, toldOf } from "../../../../scripts/sign-in-gateway.ts";
import type { SignInGateway } from "../../../../scripts/sign-in-gateway.ts";
import { migrate, startTemporal, withDatabase, withPlatform } from "../restore/restore-support.ts";
import type { Answer, Platform, Temporal, WhoAsks } from "../restore/restore-support.ts";

const base = process.env.BPMN_TEST_POSTGRES_URL;
if (base === undefined) throw new TypeError("BPMN_TEST_POSTGRES_URL is required");
const databaseName = `bpmn_sign_in_${String(process.pid)}`;
const databaseUrl = new URL(base);
databaseUrl.pathname = `/${databaseName}`;
const database = databaseUrl.toString();

const [Anna, Olga, Nora] = ["Anna Müller", "olga", "nora"] as const;
const people = { [Anna]: ["clerks"], [Olga]: ["process-operators"], [Nora]: [] };
const secret = "a-secret-of-this-test-0123456789-abcdefghij";

/** An expense that a clerk checks, and that whoever began it then signs. */
const expense = `<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="Definitions" targetNamespace="urn:two-people">
  <bpmn:process id="Expense" isExecutable="true"><bpmn:startEvent id="Start" camunda:initiator="starter"/>
  <bpmn:userTask id="Check" name="Check the expense" camunda:candidateGroups="clerks"/><bpmn:userTask id="Sign" name="Sign the expense" camunda:assignee="\${starter}"/><bpmn:endEvent id="End"/>
  <bpmn:sequenceFlow id="A" sourceRef="Start" targetRef="Check"/><bpmn:sequenceFlow id="B" sourceRef="Check" targetRef="Sign"/><bpmn:sequenceFlow id="C" sourceRef="Sign" targetRef="End"/>
</bpmn:process></bpmn:definitions>`;

const directory = await mkdtemp(join(tmpdir(), "bpmn-lean-sign-in-"));
let temporal: Temporal | null = null;
let gateway: SignInGateway | null = null;
/** The platform's server, which is there only after the gateway, since it has to know the address that people use. */
let server = "http://127.0.0.1:9";

before(async () => {
  await withDatabase(base, async (sql) => await sql(`CREATE DATABASE ${databaseName}`));
  await migrate(database);
  await writeFile(join(directory, "gateway-secret"), `${secret}\n`, { mode: 0o600 });
  await writeFile(join(directory, "index.html"), "<!doctype html><html><head><title>Process platform</title></head><body></body></html>");
  temporal = await startTemporal(join(directory, "temporal.db"));
  await temporal.serve();
  gateway = await startSignInGateway({ server: () => server, secret, people });
});

after(async () => {
  try {
    await gateway?.close();
    await temporal?.stop();
  } finally {
    await withDatabase(base, async (sql) => await sql(`DROP DATABASE IF EXISTS ${databaseName} WITH (FORCE)`));
    await rm(directory, { recursive: true, force: true });
  }
});

/** The page of `person`, which says with every change for whom it was opened, unless `openedFor` is somebody else. */
function pageOf(person: string, openedFor = person) {
  const fetch = browserOf(gateway!.origin, person);
  const ask = async (method: "GET" | "PUT" | "POST", path: string, content?: string, type = "application/json"): Promise<Answer> => {
    const response = await fetch(path, {
      method, ...(method === "GET" ? {} : { headers: { [pagePersonHeaderName]: personHeaderValue(openedFor), "content-type": type }, body: content ?? null }),
    });
    return { status: response.status, body: await response.json(), headers: response.headers };
  };
  return {
    ask,
    send: async (path: string, value: object): Promise<Answer> => await ask("PUT", path, JSON.stringify(value)),
    /** Reads `path` until `found` has something of the answer. */
    until: async <Found>(path: string, what: string, found: (body: unknown) => Found | undefined): Promise<Found> => {
      for (const endsAt = Date.now() + 30_000; ; await delay(250)) {
        const { status, body } = await ask("GET", path);
        const has = status === 200 ? found(body) : undefined;
        if (has !== undefined) return has;
        if (Date.now() > endsAt) throw new Error(`${what} was not seen in 30 seconds; the last answer: ${String(status)} ${JSON.stringify(body)}`);
      }
    },
  };
}

const taskOf = (element: string) => (body: unknown): PublicWorkTask | undefined => decodeWorkTaskSnapshot(body).tasks.find(({ task }) => task.id.elementId === element);

async function complete(page: ReturnType<typeof pageOf>, action: string, { task, claim }: Pick<PublicWorkTask, "task" | "claim">): Promise<void> {
  const completion = { taskId: task.id, expectedClaimGeneration: claim!.generation, submittedValues: [] };
  let answer = await page.send(workTaskCompletionPath(action), completion);
  for (let left = 40; answer.status === 202 && left > 0; left -= 1) {
    await delay(250);
    answer = await page.send(workTaskCompletionPath(action), completion);
  }
  assert.equal(answer.status, 200, JSON.stringify(answer.body));
  assert.equal(decodeWorkCompletionResult(answer.body).state, "committed");
}

const codeOf = ({ status, body }: Answer): readonly unknown[] => [status, (body as Readonly<{ error?: Readonly<{ code?: unknown }> }>).error?.code];

test("two people work at the same time, each under their own name, and the history names who did what", async () => {
  const whoAsks: WhoAsks = {
    settings: {
      PLATFORM_IDENTITY: "gateway", PLATFORM_PUBLIC_ORIGIN: gateway!.origin, PLATFORM_OPERATIONS_GROUP_ID: "process-operators", PLATFORM_GATEWAY_GROUPS_FORMAT: "json",
      PLATFORM_GATEWAY_SECRET_FILE: join(directory, "gateway-secret"), PLATFORM_WEB_ASSET_DIRECTORY: directory,
    },
    headers: Object.fromEntries(toldOf(secret, Olga, people[Olga])),
  };
  await withPlatform(database, temporal!, async (platform: Platform) => {
    server = platform.address;
    const [anna, olga, nora] = [pageOf(Anna), pageOf(Olga), pageOf(Nora)];

    const check = await readPrintedCheck();
    const printed = await check(browserOf(gateway!.origin, Nora));
    assert.deepEqual([printed.length, printed.filter((line) => !line.startsWith("GOOD: "))], [8, []], printed.join("\n"));
    const byOperator = await check(browserOf(gateway!.origin, Olga));
    assert.deepEqual(byOperator.filter((line) => !line.startsWith("GOOD: ")).map((line) => line.replace(/:.*$/u, "")), ["NOT CHECKED"], byOperator.join("\n"));
    assert.equal((await fetch(`${platform.address}${mePath()}`)).status, 401, "nobody passes by the gateway");

    const asked = await Promise.all(Array.from({ length: 40 }, async (_, index) => {
      const [person, page] = index % 2 === 0 ? [Anna, anna] as const : [Olga, olga] as const;
      const { headers, body } = await page.ask("GET", mePath());
      const { person: told, groups, isOperator } = decodePublicMe(body);
      return JSON.stringify([told, groups, isOperator, headers.get(personHeaderName)]) === JSON.stringify([person, people[person], person === Olga, personHeaderValue(person)]);
    }));
    assert.ok(asked.every(Boolean), "each answer is for whoever asked");

    const deploying = ["POST", "/api/v1/definitions?sourceId=expense.bpmn&semanticProfile=cibseven-2.2.0", expense, "application/bpmn+xml"] as const;
    assert.deepEqual(codeOf(await anna.ask(...deploying)), [403, "forbidden"]);
    const deployed = await olga.ask(...deploying);
    assert.equal(deployed.status, 201, JSON.stringify(deployed.body));
    assert.equal(decodeDefinitionDeployResult(deployed.body).status, "deployed");

    const begun = await anna.send(definitionVersionStartPath("Expense", 1, "expense-1"), { initialVariables: [], businessKey: "TRAVEL-1" });
    assert.equal(begun.status, 201, JSON.stringify(begun.body));
    const start = decodeProcessInstanceStartResult(begun.body);
    if (start.status !== "started") throw new Error(JSON.stringify(start));
    const { processInstanceId } = start.instance;
    const found = decodeProcessInstanceSearchPage((await olga.ask("GET", processInstancesPath({ processInstanceId }))).body);
    assert.deepEqual(found.startedBy, [{ processInstanceId, person: Anna }]);

    const open = await anna.until(workTasksPath(), "the expense in the list of a clerk", taskOf("Check"));
    for (const page of [olga, nora]) assert.equal(taskOf("Check")((await page.ask("GET", workTasksPath())).body), undefined, "the task is for clerks alone");
    const claimed = await anna.send(workTaskClaimPath(open.task.id), { actionId: "anna-claims", expectedGeneration: 0 });
    assert.equal(claimed.status, 201, JSON.stringify(claimed.body));

    const held = await olga.until(claimedTasksPath(), "the claimed task in the list of the operators", taskOf("Check"));
    assert.equal(held.claim?.actorId, Anna);
    const freeing = { taskId: open.task.id, heldBy: Anna, generation: held.claim.generation };
    assert.deepEqual(codeOf(await anna.send(freedClaimPath("anna-frees"), freeing)), [403, "forbidden"]);
    assert.deepEqual(codeOf(await pageOf(Olga, Anna).send(freedClaimPath("other-page"), freeing)), [409, "personChanged"]);
    const freed = await olga.send(freedClaimPath("olga-frees"), freeing);
    assert.equal(freed.status, 200, JSON.stringify(freed.body));

    const free = await anna.until(workTasksPath(), "the freed task in the list of a clerk", (body) => {
      const task = taskOf("Check")(body);
      return task?.claim === null ? task : undefined;
    });
    const again = await anna.send(workTaskClaimPath(free.task.id), { actionId: "anna-claims-again", expectedGeneration: free.claimGeneration });
    assert.equal(again.status, 201, JSON.stringify(again.body));
    await complete(anna, "anna-checks", { task: free.task, claim: decodeWorkClaimResult(again.body).claim });

    const own = await anna.until(workTasksPath(), "the second task in the list of whoever began the expense", taskOf("Sign"));
    assert.equal(own.claim?.actorId, Anna, "the model gives it to whoever began the instance");
    await complete(anna, "anna-signs", own);

    const historyOf = (body: unknown) => decodeWorkAuditPage(body).events.filter(({ action }) => action.outcome !== "reserved")
      .map(({ actorId, taskId, action }) => [actorId, taskId.elementId, action.kind, action.outcome, ...("heldBy" in action ? [action.heldBy] : [])].join(" ")).sort();
    const whole = (page: ReturnType<typeof pageOf>, entries: number) => page.until(workAuditPath(), "the whole history", (body) => historyOf(body).length >= entries ? historyOf(body) : undefined);
    assert.deepEqual(await whole(olga, 1), [`${Olga} Check release released ${Anna}`]);
    assert.deepEqual(await whole(anna, 4), ["Check claim claimed", "Check claim claimed", "Check completion committed", "Sign completion committed"].map((entry) => `${Anna} ${entry}`));
    const log = platform.output();
    for (const kept of [secret, Anna]) assert.ok(!log.includes(kept), "no log names a person or the secret");
  }, whoAsks);
});
