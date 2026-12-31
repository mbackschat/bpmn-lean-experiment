import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";

import type { HumanTaskCatalogV1 } from "@bpmn-lean/platform-contracts";
import {
  ArtifactPutStatus,
} from "@bpmn-lean/platform-artifact-store";
import type {
  ArtifactPutRequest,
  ArtifactPutResult,
} from "@bpmn-lean/platform-artifact-store";
import {
  DefinitionCompilationStatus,
} from "@bpmn-lean/platform-engine-gateway";
import type {
  DefinitionCompilationRequest,
  DefinitionCompiler,
  DefinitionVersionRegistrar,
} from "@bpmn-lean/platform-engine-gateway";
import {
  DefinitionDeploymentService,
  DefinitionDeploymentStatus,
  DefinitionNotRestorableError,
  SqliteDefinitionRepository,
} from "@bpmn-lean/platform-definitions";
import type { ExactArtifactStore } from "@bpmn-lean/platform-definitions";
import { registeringEngine } from "./support/engine-registration.ts";

const profile = "bpmn-2.0.2";
const source = new TextEncoder().encode("<exact-source/>");
const sourceSha256 = createHash("sha256").update(source).digest("hex");

const catalog: HumanTaskCatalogV1 = {
  schemaVersion: "bpmn-lean-human-task-catalog/v1",
  processId: "expense-exception-review",
  semanticProfile: profile,
  sourceSha256,
  tasks: [{
    elementId: "ReviewException",
    description: "Review the expense exception.",
    worklistPriority: 80,
    form: {
      schemaVersion: "bpmn-lean-structured-form/v1",
      fields: [{
        kind: "boolean",
        key: "confirmed",
        label: "Confirm review",
        helpText: null,
        defaultValue: null,
        visibleForActions: "all",
        requiredForActions: ["approve", "abort"],
      }],
      actions: [{
        id: "approve",
        label: "Approve",
        intent: "primary",
        resolutionValue: "approved",
      }, {
        id: "abort",
        label: "Abort",
        intent: "destructive",
        resolutionValue: "aborted",
      }],
      resolutionVariable: "resolution",
    },
  }],
};

test("persists the exact accepted catalog atomically with its definition version", async () => {
  await withRepository(async ({ databaseFile, repository }) => {
    const artifacts = new MemoryArtifactStore();
    const service = new DefinitionDeploymentService(
      acceptedCompiler(),
      artifacts,
      repository,
      {
        project: () => ({
          kind: "catalog",
          catalog,
          provenance: {
            kind: "exactBpmnSource",
            processId: catalog.processId,
            semanticProfile: catalog.semanticProfile,
            sourceSha256: catalog.sourceSha256,
          },
        }),
      },
    );

    const result = await service.deploy({
      bytes: source,
      decisionFiles: [],
      sourceId: "expense-exception-review.bpmn",
      semanticProfile: profile,
      expectedSha256: sourceSha256,
    });

    assert.equal(result.status, DefinitionDeploymentStatus.Deployed);
    assert.equal(artifacts.puts.length, 1);
    assert.deepEqual(
      await repository.getHumanTaskCatalog({
        processId: catalog.processId,
        version: 1,
      }),
      catalog,
    );

    repository.close();
    const reopened = new SqliteDefinitionRepository(databaseFile);
    try {
      assert.deepEqual(
        await reopened.getHumanTaskCatalog({
          processId: catalog.processId,
          version: 1,
        }),
        catalog,
      );
    } finally {
      reopened.close();
    }
  });
});

test("a form that allows more text than the engine stores is deployed, and its sender is told each such field", async () => {
  await withRepository(async ({ repository }) => {
    const [review] = catalog.tasks;
    const text = (key: string, maxLength: number) => ({
      kind: "text", key, label: key, helpText: null, defaultValue: null, visibleForActions: "all", requiredForActions: [], multiline: true, minLength: 0, maxLength,
    } as const);
    const wide: HumanTaskCatalogV1 = {
      ...catalog, tasks: [{ ...review!, form: { ...review!.form, fields: [text("fits", 1_024), text("reason", 1_025), text("history", 8_192)] } }],
    };
    const provenance = { kind: "exactBpmnSource", processId: catalog.processId, semanticProfile: catalog.semanticProfile, sourceSha256: catalog.sourceSha256 } as const;
    const service = new DefinitionDeploymentService(acceptedCompiler(), new MemoryArtifactStore(), repository, { project: () => ({ kind: "catalog", catalog: wide, provenance }) });
    const result = await service.deploy({ bytes: source, decisionFiles: [], sourceId: "expense-exception-review.bpmn", semanticProfile: profile, expectedSha256: sourceSha256 });
    assert.equal(result.status, DefinitionDeploymentStatus.Deployed);
    assert.deepEqual(result.notices, ["reason", "history"].map((detail) => ({ code: "platform.formTextLimited", element: "ReviewException", detail })));
  });
});

test("a form that no person can ever complete is refused with its task, its field and the way out, and nothing is stored", async () => {
  const [review] = catalog.tasks;
  const { form } = review!;
  const demanding = { kind: "text", key: "reason", label: "Reason", helpText: null, defaultValue: null, visibleForActions: "all", requiredForActions: [], multiline: true, maxLength: 2_000 } as const;
  const [first, ...others] = form.actions;
  const withForm = (changed: Partial<typeof form>): HumanTaskCatalogV1 => ({ ...catalog, tasks: [{ ...review!, form: { ...form, ...changed } }] });
  const deploy = async (deployed: HumanTaskCatalogV1, asVersion: number | null = null) => {
    let result: Awaited<ReturnType<DefinitionDeploymentService["deploy"]>> | undefined;
    const artifacts = new MemoryArtifactStore();
    await withRepository(async ({ repository }) => {
      const provenance = { kind: "exactBpmnSource", processId: catalog.processId, semanticProfile: catalog.semanticProfile, sourceSha256: catalog.sourceSha256 } as const;
      const service = new DefinitionDeploymentService(acceptedCompiler(), artifacts, repository, { project: () => ({ kind: "catalog", catalog: deployed, provenance }) });
      result = await service.deploy({ bytes: source, decisionFiles: [], sourceId: "expense-exception-review.bpmn", semanticProfile: profile, expectedSha256: sourceSha256, ...(asVersion === null ? {} : { asVersion }) });
    });
    return { result: result!, puts: artifacts.puts.length };
  };
  for (const [deployed, evidence] of [
    [withForm({ fields: [{ ...demanding, minLength: 1_025 }] }),
      'The form field "reason" asks for at least 1025 characters, and the engine stores at most 1024 bytes in one text, so nobody could ever fill it. Set its minLength to 1024 or less.'],
    [withForm({ actions: [{ ...first!, resolutionValue: "ä".repeat(513) }, ...others] as unknown as typeof form.actions }),
      `The action "${first!.id}" submits a resolutionValue of 1026 bytes, and the engine stores at most 1024 in one text, so nobody could ever choose it. Shorten its resolutionValue.`],
  ] as const) {
    const { result, puts } = await deploy(deployed);
    assert.ok(result.status === DefinitionDeploymentStatus.Rejected);
    assert.deepEqual(result.diagnostics, [{ code: "unsupportedHumanTaskCatalog", element: "ReviewException", evidence }]);
    assert.equal(puts, 0);
  }
  await assert.rejects(deploy(withForm({ fields: [{ ...demanding, minLength: 1_025 }] }), 3), DefinitionNotRestorableError,
    "a lost version is not judged by its form, only looked for in the engine");
  const { result } = await deploy(withForm({ fields: [{ ...demanding, minLength: 1_024 }] }));
  assert.equal(result.status, DefinitionDeploymentStatus.Deployed, "a text of exactly so many plain letters fits");
});

test("deploys a source without the structured rendering under the standards profile and stores no catalog", async () => {
  await withRepository(async ({ repository }) => {
    const artifacts = new MemoryArtifactStore();
    const service = new DefinitionDeploymentService(
      acceptedCompiler(),
      artifacts,
      repository,
      { project: () => ({ kind: "absent" as const }) },
    );

    const result = await service.deploy({
      bytes: source,
      decisionFiles: [],
      sourceId: "expense-exception-review.bpmn",
      semanticProfile: profile,
      expectedSha256: sourceSha256,
    });

    assert.equal(result.status, DefinitionDeploymentStatus.Deployed);
    assert.deepEqual(result.diagnostics, []);
    assert.equal(
      await repository.getHumanTaskCatalog({ processId: catalog.processId, version: 1 }),
      null,
    );
  });
});

test("refuses an invalid structured catalog before artifact or metadata writes", async () => {
  for (const { projection, told } of [
    { projection: { kind: "invalid" as const, evidence: "catalogContract" as const }, told: /Human Task catalog/u },
    { projection: { kind: "invalid" as const, evidence: "renderingPlacement" as const },
      told: /works only on a User Task directly in the process, not inside a Sub-Process, as the only rendering of its task, and written exactly in the form's own format\./u },
    { projection: { kind: "formInOtherProcess" as const, processId: "CalledReview", elementId: "Confirm" },
      told: /User Task Confirm of process CalledReview .*only in the deployed process, expense-exception-review,/u },
    { projection: { kind: "hiddenFieldWithoutItem" as const, elementId: "Review", field: "approvedAmount" },
      told: /User Task Review hides the field approvedAmount .*one item of its own, or show it for every action/u },
    { projection: { kind: "formOnRepeatedTask" as const, elementId: "Review" },
      told: /User Task Review is repeated .*nobody could complete it\. .*a gateway lead back to the task/u },
  ]) {
    await withRepository(async ({ repository }) => {
      const artifacts = new MemoryArtifactStore();
      const service = new DefinitionDeploymentService(
        acceptedCompiler(),
        artifacts,
        repository,
        { project: () => projection },
      );

      const result = await service.deploy({
        bytes: source,
        decisionFiles: [],
        sourceId: "expense-exception-review.bpmn",
        semanticProfile: profile,
        expectedSha256: sourceSha256,
      });

      assert.equal(result.status, DefinitionDeploymentStatus.Rejected);
      assert.match(result.diagnostics[0]?.evidence ?? "", told);
      assert.deepEqual(artifacts.puts, []);
      assert.deepEqual(await service.listLatestDefinitions(), []);
      assert.equal(
        await repository.getHumanTaskCatalog({
          processId: catalog.processId,
          version: 1,
        }),
        null,
      );
    });
  }
});

function acceptedCompiler(): DefinitionCompiler & DefinitionVersionRegistrar {
  return {
    ...registeringEngine(),
    async compileDefinition(request: DefinitionCompilationRequest) {
      assert.deepEqual(request.bytes, source);
      return {
        status: DefinitionCompilationStatus.Accepted,
        source: {
          kind: "bpmnSource",
          id: request.sourceId,
          sha256: sourceSha256,
          byteLength: source.byteLength,
          declaredEncoding: null,
          decodedAs: "UTF-8",
        },
        diagnostics: [],
        notices: [],
        timerStartSchedule: null,
        userTasks: [],
        resources: [],
        definition: {
        sourceOverlay: null,
          processId: catalog.processId,
          semanticProfile: request.semanticProfile,
        },
        startCapabilities: { messageStarts: [], timerStarts: [] },
      };
    },
  };
}

class MemoryArtifactStore implements ExactArtifactStore {
  readonly puts: ArtifactPutRequest[] = [];
  readonly #content = new Map<string, Uint8Array>();

  async put(request: ArtifactPutRequest): Promise<ArtifactPutResult> {
    this.puts.push({
      sha256: request.sha256,
      bytes: Uint8Array.from(request.bytes),
    });
    this.#content.set(request.sha256, Uint8Array.from(request.bytes));
    return { status: ArtifactPutStatus.Stored };
  }

  async get(digest: string): Promise<Uint8Array | null> {
    const bytes = this.#content.get(digest);
    return bytes === undefined ? null : Uint8Array.from(bytes);
  }
}

async function withRepository(
  run: (fixture: Readonly<{
    databaseFile: string;
    repository: SqliteDefinitionRepository;
  }>) => Promise<void>,
): Promise<void> {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-catalog-"));
  const databaseFile = join(root, "definitions.sqlite");
  const repository = new SqliteDefinitionRepository(databaseFile);
  try {
    await run({ databaseFile, repository });
  } finally {
    if (repository.isOpen) repository.close();
    await rm(root, { recursive: true, force: true });
  }
}
