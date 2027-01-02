/** The definitions module over a SQLite file and the real gateway, with an engine in process whose timers begin instances when `run` is called. */
import { copyFileSync } from "node:fs";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import type { TestContext } from "node:test";

import { DiagnosedFailure, TimerStartWish, withoutPerson } from "@bpmn-lean/platform-contracts";
import type { DamagedEntry, InPersonsTime, PublicTimerStart } from "@bpmn-lean/platform-contracts";
import {
  ConfirmedProcessInstancePublicationService, DefinitionDeploymentService, DefinitionDeploymentStatus, DefinitionStartService, DefinitionTimerStartService,
  SqliteConfirmedProcessInstanceRepository, SqliteDefinitionRepository, SqliteDefinitionTimerStartRepository,
} from "@bpmn-lean/platform-definitions";
import type { ExactArtifactStore, TimerStartChanged } from "@bpmn-lean/platform-definitions";
import { BpmnEngineGateway, BpmnTimerStartGateway } from "@bpmn-lean/platform-engine-gateway";
import type { DefinitionTimerHost } from "@bpmn-lean/platform-engine-gateway";
import { createMemoryEngineHostRuntime } from "@bpmn-lean/platform-engine-gateway/testing";

import { profile, text } from "./decision-file-platform.ts";

export const processId = "Nightly";
export const hourMs = 3_600_000;

/** A process that a timer starts every hour; `name` makes another version of it. */
export function nightly(name: string, timer = "<timeCycle>R/PT1H</timeCycle>", id = processId): Uint8Array {
  return text(`<?xml version="1.0" encoding="UTF-8"?>
<definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" id="D" targetNamespace="urn:t"><process id="${id}" name="${name}" isExecutable="true">
<startEvent id="S">${timer === "" ? "" : `<timerEventDefinition id="T">${timer}</timerEventDefinition>`}</startEvent>
<sequenceFlow id="F" sourceRef="S" targetRef="E"/><endEvent id="E"/></process></definitions>`);
}

export type TimerEngine = ReturnType<typeof timerEngine>;

/** How the connection to Temporal ends a request that nobody answered (gRPC UNAVAILABLE). */
const connectionLost = (message: string): Error => Object.assign(new Error(message), { code: 14, details: message, metadata: {} });

/** `silent` makes every question about a timer fail, `lost` only its answer after the engine took it. */
export function timerEngine(clock: { nowMs: number }) {
  const { host } = createMemoryEngineHostRuntime({ taskQueue: "timers", now: () => clock.nowMs });
  const real = new BpmnTimerStartGateway(host);
  const engine = {
    host, silent: false, lost: false, calls: [] as string[],
    run: async () => await host.timers.run(),
    timers: {
      order: async (definition, startEventId, order) => {
        engine.calls.push(`${order.state} ${definition.ref.definitionKey}/${definition.ref.version}@${order.revision}`);
        if (engine.silent) throw connectionLost("the engine is silent");
        const answer = await real.order(definition, startEventId, order);
        if (engine.lost) throw connectionLost("the answer was lost");
        return answer;
      },
      read: async (definition, startEventId) => {
        engine.calls.push(`read ${definition.ref.definitionKey}/${definition.ref.version}`);
        if (engine.silent) throw connectionLost("the engine is silent");
        return await real.read(definition, startEventId);
      },
    } satisfies DefinitionTimerHost,
  };
  return engine;
}

/** One installation with its database file; `restored` opens a copy of the file as it is now. */
export async function timerInstallation(context: TestContext, clock: { nowMs: number }) {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-timer-starts-"));
  const closes: (() => void)[] = [];
  context.after(async () => {
    for (const close of closes) close();
    await rm(root, { recursive: true, force: true });
  });
  const content = new Map<string, Uint8Array>();
  const artifacts: ExactArtifactStore = {
    put: async ({ sha256, bytes }) => { content.set(sha256, Uint8Array.from(bytes)); return { status: "stored" }; },
    get: async (digest) => content.get(digest)?.slice() ?? null,
  };
  let copies = 0;
  return {
    file: join(root, "store.sqlite"),
    backup(file: string): string {
      copies += 1;
      const copy = join(root, `copy-${copies}.sqlite`);
      copyFileSync(file, copy);
      return copy;
    },
    open(file: string, engine: TimerEngine, defaultWish: TimerStartWish = TimerStartWish.Active, inPersonsTime: InPersonsTime = withoutPerson) {
      const definitions = new SqliteDefinitionRepository(file);
      const repository = new SqliteDefinitionTimerStartRepository(file);
      const instances = new SqliteConfirmedProcessInstanceRepository(file);
      closes.push(() => definitions.close(), () => repository.close(), () => instances.close());
      const failures: string[] = [];
      /** The entries that the operator was told cannot be read. */
      const damaged: DamagedEntry[] = [];
      const reportFailure = (error: unknown): void => {
        failures.push(String(error));
        if (error instanceof DiagnosedFailure && error.entry !== undefined) damaged.push(error.entry);
      };
      const service = new DefinitionTimerStartService({
        repository, definitions, host: engine.timers, now: () => clock.nowMs, defaultWish, reportFailure, inPersonsTime,
      });
      const gateway = new BpmnEngineGateway({
        maxSourceBytes: 1_048_576, host: engine.host, profileRelations: () => profile.bpmn.relationships,
      });
      const deployment = new DefinitionDeploymentService(gateway, artifacts, definitions, null, async () => undefined, service, reportFailure);
      const confirmed = new ConfirmedProcessInstancePublicationService({
        reportFailure, repository: instances,
        operate: { recordConfirmedProcessInstance: async () => undefined }, work: { recordConfirmedProcessInstance: async () => undefined },
      });
      const starts = new DefinitionStartService(
        gateway, artifacts, definitions, ({ processId: id, version, startId }) => JSON.stringify([id, version, startId]), confirmed, service);
      const list = async (): Promise<readonly PublicTimerStart[]> => (await service.list()).timerStarts;
      return {
        definitions, repository, service, deployment, starts, failures, damaged, list,
        deploy: async (bytes: Uint8Array, timerStart: TimerStartWish | null = null, asVersion: number | null = null): Promise<PublicTimerStart | null> => {
          const result = await deployment.deploy({ bytes, decisionFiles: [], sourceId: "s", semanticProfile: profile.id, expectedSha256: undefined, timerStart, asVersion });
          if (result.status !== DefinitionDeploymentStatus.Deployed) throw new Error(JSON.stringify(result.diagnostics));
          return result.timerStart;
        },
        timer: async (version: number, id = processId): Promise<PublicTimerStart> => {
          const timer = (await list()).find((one) => one.processId === id && one.version === version);
          if (timer === undefined) throw new Error(`version ${version} has no timer in the list`);
          return timer;
        },
        change: async (version: number, state: TimerStartWish, revision: number, actorId = "olga"): Promise<TimerStartChanged> =>
          await service.change({ reference: { processId, version }, state, revision, actorId }),
      };
    },
  };
}
