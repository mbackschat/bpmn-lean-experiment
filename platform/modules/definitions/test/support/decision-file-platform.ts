/** The definitions module over SQLite and the real gateway, with the engine in process, and models whose rule task needs a DMN file. */
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFile } from "node:fs/promises";
import { setTimeout as sleep } from "node:timers/promises";

import { BpmnEngineGateway, gatewayContext } from "@bpmn-lean/platform-engine-gateway";
import { createMemoryEngineHostRuntime } from "@bpmn-lean/platform-engine-gateway/testing";
import {
  ConfirmedProcessInstancePublicationService,
  DefinitionDeploymentService,
  DefinitionStartService,
  InMemoryConfirmedProcessInstanceRepository,
  SqliteDefinitionRepository,
} from "@bpmn-lean/platform-definitions";
import type { ExactArtifactStore } from "@bpmn-lean/platform-definitions";

export const text = (value: string): Uint8Array => new TextEncoder().encode(value);
export const sha256 = (bytes: Uint8Array): string => createHash("sha256").update(bytes).digest("hex");
export const profile = JSON.parse(await readFile(new URL("../../../../../profiles/cibseven-2.2.0/profile.json", import.meta.url), "utf8")) as
  Readonly<{ id: string; bpmn: Readonly<{ relationships: readonly string[] }> }>;
const limits = { maxSourceBytes: 1_048_576 } as const;

export const ruleProcess = (id: string, trigger = "", root = ""): Uint8Array => text(`<?xml version="1.0" encoding="UTF-8"?>
<definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="D" targetNamespace="urn:t">${root}
<process id="${id}" isExecutable="true"><startEvent id="S">${trigger}</startEvent><sequenceFlow id="F1" sourceRef="S" targetRef="R"/>
<businessRuleTask id="R" camunda:decisionRef="rate" camunda:mapDecisionResult="singleEntry" camunda:resultVariable="r"/>
<sequenceFlow id="F2" sourceRef="R" targetRef="E"/><endEvent id="E"/></process></definitions>`);
export const byMessage = ruleProcess("ByMessage", `<messageEventDefinition id="MD" messageRef="M"><operationRef>Receive</operationRef></messageEventDefinition>`,
  `<message id="M" name="order"/><interface id="Orders" name="Orders"><operation id="Receive" name="receive"><inMessageRef>M</inMessageRef></operation></interface>`);
export const byTimer = ruleProcess("ByTimer", `<timerEventDefinition id="TD"><timeDuration>PT1H</timeDuration></timerEventDefinition>`);

export const table = (rate: string, decision = "rate"): Uint8Array => text(`<?xml version="1.0" encoding="UTF-8"?>
<definitions xmlns="https://www.omg.org/spec/DMN/20191111/MODEL/" id="Defs_${decision}" name="N" namespace="urn:t"><decision id="${decision}" name="${decision}">
<decisionTable id="T_${decision}" hitPolicy="FIRST"><output id="O_${decision}" name="o" typeRef="integer"/>
<rule id="Rule_${decision}"><outputEntry id="OE_${decision}"><text>${rate}</text></outputEntry></rule></decisionTable></decision></definitions>`);
export const files = [{ name: "rate.dmn", bytes: table("5") }, { name: "a-second.dmn", bytes: table("7", "discount") }] as const;

/** With `dies` the server dies between the row and the dispatch, so only the row tells what to start. */
class ReservedInstances extends InMemoryConfirmedProcessInstanceRepository {
  dies = false;
  override async reserveDirect(...reservation: Parameters<InMemoryConfirmedProcessInstanceRepository["reserveDirect"]>) {
    const reserved = await super.reserveDirect(...reservation);
    if (this.dies) throw new Error("the server died");
    return reserved;
  }
}

/** A profile of the standard's reading alone, whose options differ from those of `profile`. As `bpmn-2.0.2` it takes days of history of any text. */
export const standardReading = "standard-reading";

/** `engineHost` is another platform's, for two stores over one engine. */
export function decisionPlatform(engineHost = createMemoryEngineHostRuntime({ taskQueue: "decision-files", now: () => 1_000 }).host, databaseFile = ":memory:") {
  const content = new Map<string, Uint8Array>();
  const artifacts: ExactArtifactStore = {
    put: async ({ sha256: digest, bytes }) => { content.set(digest, Uint8Array.from(bytes)); return { status: "stored" }; },
    get: async (digest) => content.get(digest)?.slice() ?? null,
  };
  const host = engineHost;
  const relations = (id: string) => id === standardReading ? ["CIB-AGR-0034"] : profile.bpmn.relationships;
  const engine = new BpmnEngineGateway({ ...limits, host, profileRelations: relations });
  const context = gatewayContext(limits, host, relations);
  // PostgreSQL's foreign key. SQLite has none, as its artifacts are files outside the database.
  const definitions = new class extends SqliteDefinitionRepository {
    override async allocateNext(...version: Parameters<SqliteDefinitionRepository["allocateNext"]>) {
      for (const { sha256: digest } of version[2] ?? []) assert.ok(content.has(digest), "the bytes of a file are stored before its version");
      return await super.allocateNext(...version);
    }
  }(databaseFile);
  /** What the operator was told of. */
  const told: unknown[] = [];
  const deployment = new DefinitionDeploymentService(engine, artifacts, definitions, null, async (delayMs) => { await sleep(delayMs / 100); }, null, (error) => { told.push(error); });
  const deploy = async (bytes: Uint8Array, decisionFiles: readonly Readonly<{ name: string; bytes: Uint8Array }>[] = files) =>
    await deployment.deploy({ bytes, decisionFiles, sourceId: "s", semanticProfile: profile.id, expectedSha256: undefined });
  const instances = new ReservedInstances();
  const confirmed = new ConfirmedProcessInstancePublicationService({
    reportFailure: (error) => { throw error; }, repository: instances,
    operate: { recordConfirmedProcessInstance: async () => undefined }, work: { recordConfirmedProcessInstance: async () => undefined },
  });
  const starts = new DefinitionStartService(engine, artifacts, definitions, ({ processId, version, startId }) => JSON.stringify([processId, version, startId]), confirmed);
  return { content, artifacts, host, engine, context, definitions, deployment, deploy, instances, confirmed, starts, told };
}
