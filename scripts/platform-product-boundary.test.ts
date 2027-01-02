import assert from "node:assert/strict";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

import {
  assessPlatformProductBoundary,
  packageExportsFromManifests,
  packageRootsFromManifests,
  repositoryProductBoundary,
} from "./platform-product-boundary.ts";

const projectRoot = fileURLToPath(new URL("../", import.meta.url));

test("rejects every product-boundary regression class", () => {
  assert.deepEqual(
    assessPlatformProductBoundary([
      {
        path: "platform/modules/definitions/src/upload.ts",
        source: 'import { compile } from "@bpmn-lean/bpmn-source/src/compile.js";',
      },
      {
        path: "packages/semantic-core/src/escape.ts",
        source: 'import { upload } from "../../../platform/modules/definitions/src/upload.js";',
      },
      {
        path: "platform/modules/operate/src/history.ts",
        source: 'import { WorkflowExecutionHistory } from "@temporalio/client";',
      },
      {
        path: "platform/apps/server/src/server.ts",
        source: 'import { helper } from "../../../../showcase/m1-definition-deployment/src/helper.js";',
      },
      {
        path: "platform/apps/web/src/definitions.ts",
        source: 'import { deploy } from "../../../modules/definitions/src/deploy.js";',
      },
      {
        path: "platform/foundation/projection-runtime/src/definitions.ts",
        source: 'import { project } from "../../../modules/definitions/src/project.js";',
      },
      {
        path: "platform/modules/definitions/src/operate.ts",
        source: 'import { retry } from "../../operate/src/retry.js";',
      },
      {
        path: "platform/contracts/src/compile.ts",
        source: 'import { compile } from "../../foundation/engine-gateway/src/compile.js";',
      },
      {
        path: "platform/workers/juel-evaluator/src/definitions.ts",
        source: 'import { deploy } from "../../../modules/definitions/src/deploy.js";',
      },
      {
        path: "platform/misc/src/orphan.ts",
        source: "export const orphan = true;",
      },
      {
        path: "runners/juel/src/worker.ts",
        source: "export class JuelWorker {}",
      },
    ]),
    [
      "packages/semantic-core/src/escape.ts: engine import of product-2 module ../../../platform/modules/definitions/src/upload.js",
      "platform/apps/server/src/server.ts: production import of showcase evidence ../../../../showcase/m1-definition-deployment/src/helper.js",
      "platform/apps/web/src/definitions.ts: disallowed platform dependency ../../../modules/definitions/src/deploy.js",
      "platform/contracts/src/compile.ts: disallowed platform dependency ../../foundation/engine-gateway/src/compile.js",
      "platform/foundation/projection-runtime/src/definitions.ts: disallowed platform dependency ../../../modules/definitions/src/project.js",
      "platform/misc/src/orphan.ts: source outside an approved platform owner",
      "platform/modules/definitions/src/operate.ts: disallowed platform dependency ../../operate/src/retry.js",
      "platform/modules/definitions/src/upload.ts: engine internal import @bpmn-lean/bpmn-source/src/compile.js",
      "platform/modules/operate/src/history.ts: Temporal Event History API reference WorkflowExecutionHistory",
      "platform/workers/juel-evaluator/src/definitions.ts: disallowed platform dependency ../../../modules/definitions/src/deploy.js",
      "runners/juel/src/worker.ts: production JUEL Worker belongs under platform/workers, not runners/juel",
    ],
  );
});

test("permits only explicitly named narrow engine entry points through the gateway", () => {
  const packageRoots = packageRootsFromManifests([
    {
      path: "packages/engine-api/package.json",
      source: '{"name":"@bpmn-lean/engine-api"}',
    },
    {
      path: "packages/temporal-adapter/client/package.json",
      source: '{"name":"@bpmn-lean/temporal-client"}',
    },
  ]);
  const gatewaySources = [
    {
      path: "platform/foundation/engine-gateway/src/compile.ts",
      source: 'import { compile } from "@bpmn-lean/engine-api";',
    },
    {
      path: "platform/foundation/engine-gateway/src/start.ts",
      source: 'import { start } from "@bpmn-lean/temporal-client/definition-start";',
    },
    {
      path: "platform/foundation/engine-gateway/src/schedule.ts",
      source: 'import { schedule } from "@bpmn-lean/temporal-client/definition-schedule";',
    },
    {
      path: "platform/foundation/engine-gateway/src/work.ts",
      source: 'import { observe } from "@bpmn-lean/temporal-client/process-work";',
    },
  ] as const;
  assert.deepEqual(
    assessPlatformProductBoundary(gatewaySources, { packageRoots }),
    [
      "platform/foundation/engine-gateway/src/compile.ts: engine internal import @bpmn-lean/engine-api",
      "platform/foundation/engine-gateway/src/schedule.ts: engine internal import @bpmn-lean/temporal-client/definition-schedule",
      "platform/foundation/engine-gateway/src/start.ts: engine internal import @bpmn-lean/temporal-client/definition-start",
      "platform/foundation/engine-gateway/src/work.ts: engine internal import @bpmn-lean/temporal-client/process-work",
    ],
  );
  assert.deepEqual(
    assessPlatformProductBoundary(
      gatewaySources,
      {
        allowedEngineImports: new Set([
          "@bpmn-lean/engine-api",
          "@bpmn-lean/temporal-client/definition-schedule",
          "@bpmn-lean/temporal-client/definition-start",
          "@bpmn-lean/temporal-client/process-work",
        ]),
        packageRoots,
      },
    ),
    [],
  );
  assert.deepEqual(
    assessPlatformProductBoundary(
      [{
        path: "platform/workers/juel-evaluator/src/worker.ts",
        source: gatewaySources[0].source,
      }],
      {
        allowedEngineImports: new Set(["@bpmn-lean/engine-api"]),
        packageRoots,
      },
    ),
    [
      "platform/workers/juel-evaluator/src/worker.ts: public engine import outside engine gateway @bpmn-lean/engine-api",
    ],
  );
  assert.deepEqual(
    assessPlatformProductBoundary(
      [{
        path: "platform/apps/server/src/schedule.ts",
        source: gatewaySources[2].source,
      }],
      {
        allowedEngineImports: new Set([
          "@bpmn-lean/engine-api",
          "@bpmn-lean/temporal-client/definition-schedule",
          "@bpmn-lean/temporal-client/definition-start",
        ]),
        packageRoots,
      },
    ),
    [
      "platform/apps/server/src/schedule.ts: public engine import outside engine gateway @bpmn-lean/temporal-client/definition-schedule",
    ],
  );
});

test("distinguishes fixture text from executable imports", () => {
  assert.deepEqual(
    assessPlatformProductBoundary([
      {
        path: "packages/semantic-core/test/boundary-fixture.test.ts",
        source: [
          'const fixture = \'import x from "../../../platform/hidden.js";\';',
          '// import x from "../../../platform/comment.js";',
          'const matcher = /import\\s+"platform\\/regex"/u;',
          'const actual = `${await import("../../../platform/actual.js")}`;',
        ].join("\n"),
      },
    ]),
    [
      "packages/semantic-core/test/boundary-fixture.test.ts: engine import of product-2 module ../../../platform/actual.js",
    ],
  );
});

test("applies path-based ownership to exact package names and subpaths", () => {
  const packageRoots = packageRootsFromManifests([
    {
      path: "platform/modules/definitions/package.json",
      source: '{"name":"@bpmn-lean/platform-definitions"}',
    },
    {
      path: "packages/bpmn-source/package.json",
      source: '{"name":"@bpmn-lean/bpmn-source"}',
    },
  ]);
  assert.deepEqual(
    assessPlatformProductBoundary(
      [
        {
          path: "platform/apps/web/src/view.ts",
          source: 'import { deploy } from "@bpmn-lean/platform-definitions/deploy";',
        },
        {
          path: "platform/apps/server/src/server.ts",
          source: 'import { deploy } from "@bpmn-lean/platform-definitions";',
        },
        {
          path: "platform/foundation/engine-gateway/src/compile.ts",
          source: 'import { compile } from "@bpmn-lean/bpmn-source/src/compile.js";',
        },
        {
          path: "packages/semantic-core/src/platform-escape.ts",
          source: 'import { deploy } from "@bpmn-lean/platform-definitions";',
        },
      ],
      { packageRoots },
    ),
    [
      "packages/semantic-core/src/platform-escape.ts: engine import of product-2 module @bpmn-lean/platform-definitions",
      "platform/apps/web/src/view.ts: disallowed platform dependency @bpmn-lean/platform-definitions/deploy",
      "platform/foundation/engine-gateway/src/compile.ts: engine internal import @bpmn-lean/bpmn-source/src/compile.js",
    ],
  );
});

test("allows only the named server-side application composition roots", () => {
  const packageRoots = packageRootsFromManifests([
    {
      path: "platform/apps/postgresql-migrate/package.json",
      source: '{"name":"@bpmn-lean/platform-postgresql-migrate"}',
    },
    {
      path: "platform/apps/recovery-worker/package.json",
      source: '{"name":"@bpmn-lean/platform-recovery-worker"}',
    },
    {
      path: "platform/apps/server/package.json",
      source: '{"name":"@bpmn-lean/platform-server"}',
    },
    {
      path: "platform/apps/web/package.json",
      source: '{"name":"@bpmn-lean/platform-web"}',
    },
    {
      path: "platform/foundation/postgresql-runtime/package.json",
      source: '{"name":"@bpmn-lean/platform-postgresql-runtime"}',
    },
    {
      path: "platform/modules/definitions/package.json",
      source: '{"name":"@bpmn-lean/platform-definitions"}',
    },
  ]);
  assert.deepEqual(
    assessPlatformProductBoundary([
      {
        path: "platform/apps/postgresql-migrate/src/composition.ts",
        source: 'import { migrate } from "@bpmn-lean/platform-postgresql-runtime";',
      },
      {
        path: "platform/apps/recovery-worker/src/worker.ts",
        source: 'import { recover } from "@bpmn-lean/platform-definitions";',
      },
      {
        path: "platform/apps/server/src/automatic-migration.ts",
        source: 'import { migrate } from "@bpmn-lean/platform-postgresql-migrate";',
      },
      {
        path: "platform/apps/recovery-worker/src/automatic-migration.ts",
        source: 'import { migrate } from "@bpmn-lean/platform-postgresql-migrate";',
      },
      {
        path: "platform/apps/postgresql-migrate/src/browser.ts",
        source: 'import { view } from "@bpmn-lean/platform-web";',
      },
      {
        path: "platform/apps/unplanned/src/orphan.ts",
        source: "export const orphan = true;",
      },
    ], { packageRoots }),
    [
      "platform/apps/postgresql-migrate/src/browser.ts: disallowed platform dependency @bpmn-lean/platform-web",
      "platform/apps/recovery-worker/src/automatic-migration.ts: disallowed platform dependency @bpmn-lean/platform-postgresql-migrate",
      "platform/apps/server/src/automatic-migration.ts: disallowed platform dependency @bpmn-lean/platform-postgresql-migrate",
      "platform/apps/unplanned/src/orphan.ts: source outside an approved platform owner",
    ],
  );
});

test("classifies only contract-types as a neutral cross-product package", () => {
  const packageRoots = packageRootsFromManifests([
    {
      path: "packages/contract-types/package.json",
      source: '{"name":"@bpmn-lean/contract-types"}',
    },
    {
      path: "packages/semantic-core/package.json",
      source: '{"name":"@bpmn-lean/semantic-core"}',
    },
  ]);
  assert.deepEqual(
    assessPlatformProductBoundary([
      {
        path: "platform/contracts/src/immutable.ts",
        source: 'import type { DeepReadonly } from "@bpmn-lean/contract-types";',
      },
      {
        path: "platform/contracts/src/escape.ts",
        source: 'import type { Scenario } from "@bpmn-lean/semantic-core";',
      },
    ], { packageRoots }),
    [
      "platform/contracts/src/escape.ts: engine internal import @bpmn-lean/semantic-core",
    ],
  );
});

test("lets showcases drive exact public packages while rejecting engine internals", () => {
  const manifests = [
    {
      path: "packages/temporal-host/package.json",
      source: '{"name":"@bpmn-lean/temporal-host","exports":{"./testing":{},"./worker":{}}}',
    },
    {
      path: "packages/engine-api/package.json",
      source: '{"name":"@bpmn-lean/engine-api","exports":{".":{}}}',
    },
  ];
  assert.deepEqual(
    assessPlatformProductBoundary([
      {
        path: "showcase/m1-definition-deployment/src/host.ts",
        source: 'import { createCachedLocalEnvironment } from "@bpmn-lean/temporal-host/testing";',
      },
      {
        path: "showcase/m1-definition-deployment/src/address.ts",
        source: 'import { engineDefinitionMessageStartWorkflowId } from "@bpmn-lean/engine-api";',
      },
      {
        path: "showcase/m1-definition-deployment/src/deep-import.ts",
        source: 'import { createHostWorker } from "@bpmn-lean/temporal-host/src/worker.js";',
      },
      {
        path: "showcase/m1-definition-deployment/src/undeclared.ts",
        source: 'import { kernelPort } from "@bpmn-lean/temporal-host/kernel-port";',
      },
      {
        path: "platform/apps/server/src/escape.ts",
        source: 'import { engineDefinitionMessageStartWorkflowId } from "@bpmn-lean/engine-api";',
      },
    ], {
      allowedEngineImports: new Set(["@bpmn-lean/engine-api"]),
      packageRoots: packageRootsFromManifests(manifests),
      packageExports: packageExportsFromManifests(manifests),
    }),
    [
      "platform/apps/server/src/escape.ts: public engine import outside engine gateway @bpmn-lean/engine-api",
      "showcase/m1-definition-deployment/src/deep-import.ts: engine internal import @bpmn-lean/temporal-host/src/worker.js",
      "showcase/m1-definition-deployment/src/undeclared.ts: engine internal import @bpmn-lean/temporal-host/kernel-port",
    ],
  );
});

test("allows only named showcase evidence owners to fetch history", () => {
  assert.deepEqual(
    assessPlatformProductBoundary([
      {
        path: "showcase/m2-definition-scheduling/test/m2-definition-scheduling.test.ts",
        source: "await handle.fetchHistory();",
      },
      {
        path: "showcase/m2-definition-scheduling/test/temporal-support.ts",
        source: "await handle.fetchHistory();",
      },
      {
        path: "showcase/m2-definition-scheduling/test/m2-definition-scheduling.test.ts",
        source: "await service.getWorkflowExecutionHistory();",
      },
      {
        path: "showcase/m2-definition-scheduling/src/host.ts",
        source: "await handle.fetchHistory();",
      },
      {
        path: "showcase/m2-message-start-ingress/test/m2-message-start-ingress.test.ts",
        source: "await handle.fetchHistory();",
      },
      {
        path: "showcase/m2-message-start-ingress/test/temporal-support.ts",
        source: "await handle.fetchHistory();",
      },
      {
        path: "showcase/m2-process-instance-search/test/m2-process-instance-search.test.ts",
        source: "await handle.fetchHistory();",
      },
      {
        path: "showcase/m2-process-instance-search/test/temporal-support.ts",
        source: "await handle.fetchHistory();",
      },
      {
        path: "showcase/m3-human-work/test/m3-human-work.test.ts",
        source: "await handle.fetchHistory();",
      },
      {
        path: "showcase/m4-incident-operations/test/temporal-evidence.ts",
        source: "await handle.fetchHistory();",
      },
      {
        path: "showcase/mue-preview-alpha/test/temporal-evidence.ts",
        source: "await handle.fetchHistory();",
      },
      {
        path: "showcase/m4-incident-operations/src/showcase-runtime.ts",
        source: "await handle.fetchHistory();",
      },
      {
        path: "showcase/m4-incident-operations/test/runtime-support.ts",
        source: "await handle.fetchHistory();",
      },
    ]),
    [
      "showcase/m2-definition-scheduling/src/host.ts: Temporal Event History API reference fetchHistory",
      "showcase/m2-definition-scheduling/test/m2-definition-scheduling.test.ts: Temporal Event History API reference getWorkflowExecutionHistory",
      "showcase/m2-definition-scheduling/test/temporal-support.ts: Temporal Event History API reference fetchHistory",
      "showcase/m2-message-start-ingress/test/temporal-support.ts: Temporal Event History API reference fetchHistory",
      "showcase/m2-process-instance-search/test/temporal-support.ts: Temporal Event History API reference fetchHistory",
      "showcase/m4-incident-operations/src/showcase-runtime.ts: Temporal Event History API reference fetchHistory",
      "showcase/m4-incident-operations/test/runtime-support.ts: Temporal Event History API reference fetchHistory",
    ],
  );
});

test("fails closed for malformed and duplicate package identities", () => {
  assert.throws(
    () => packageRootsFromManifests([{ path: "platform/contracts/package.json", source: "{" }]),
    /platform\/contracts\/package\.json: malformed package\.json/u,
  );
  assert.throws(
    () => packageRootsFromManifests([
      { path: "platform/contracts/package.json", source: '{"name":7}' },
    ]),
    /platform\/contracts\/package\.json: package name must be a string/u,
  );
  assert.throws(
    () => packageRootsFromManifests([
      { path: "platform/contracts/package.json", source: '{"name":"@platform/shared"}' },
      { path: "platform/ui-kit/package.json", source: '{"name":"@platform/shared"}' },
    ]),
    /platform\/ui-kit\/package\.json: duplicate package name @platform\/shared also declared by platform\/contracts\/package\.json/u,
  );
});

test("keeps tracked and pending sources and manifests inside the product boundary", async () => {
  const repository = await repositoryProductBoundary(projectRoot);
  assert.deepEqual(
    assessPlatformProductBoundary(repository.sources, {
      allowedEngineImports: new Set([
        "@bpmn-lean/engine-api",
        "@bpmn-lean/engine-api/testing",
      ]),
      packageRoots: repository.packageRoots,
      packageExports: repository.packageExports,
    }),
    [],
  );
});

test("only the named files ask who acts, and one file alone reads the headers of the gateway that say it", async () => {
  const { sources } = await repositoryProductBoundary(projectRoot);
  const shipped = sources.filter(({ path }) => /^platform\/(?:[^/]+\/)+src\//u.test(path));
  const naming = (pattern: RegExp) => shipped.filter(({ source }) => pattern.test(source)).map(({ path }) => path).sort();
  // Whoever asks gets the person of the request at work, and an error without one: a file belongs here only if all it does for that person is done within the request.
  assert.deepEqual(naming(/\bresolveActor\b/u), [
    "platform/apps/server/src/composition.ts",
    "platform/apps/server/src/me-route.ts",
    "platform/apps/server/src/shared-composition.ts",
    "platform/foundation/identity-policy/src/fake-actor-resolver.ts",
    "platform/foundation/identity-policy/src/request-actors.ts",
    "platform/modules/operate/src/engine-population-http-routes.ts",
    "platform/modules/operate/src/execution-publication-http-routes.ts",
    "platform/modules/operate/src/failing-instances-http-routes.ts",
    "platform/modules/operate/src/flow-node-metrics-http-routes.ts",
    "platform/modules/operate/src/history-deletion-http-routes.ts",
    "platform/modules/operate/src/history-losses-http-routes.ts",
    "platform/modules/operate/src/incident-http-routes.ts",
    "platform/modules/operate/src/instance-release-http-routes.ts",
    "platform/modules/operate/src/instance-search-http-routes.ts",
    "platform/modules/operate/src/instance-waiting-steps-http-routes.ts",
    "platform/modules/operate/src/operator-audit-export-http-routes.ts",
    "platform/modules/operate/src/process-instance-http-routes.ts",
    "platform/modules/operate/src/sent-commands.ts",
    "platform/modules/operate/src/stopped-instances-http-routes.ts",
    "platform/modules/work/src/postgresql-work-task-list.ts",
    "platform/modules/work/src/work-audit-service.ts",
    "platform/modules/work/src/work-completion-service.ts",
    "platform/modules/work/src/work-mutation-service.ts",
    "platform/modules/work/src/work-task-projection.ts",
  ]);
  assert.deepEqual(naming(/\breadGatewayPerson\b/u), ["platform/apps/server/src/gateway-person.ts", "platform/apps/server/src/sign-in.ts"]);
  assert.deepEqual(naming(/bpmn-gateway-/iu), ["platform/apps/server/src/gateway-settings.ts"]);
  assert.deepEqual(naming(/\brawHeaders\b/u), ["platform/apps/server/src/gateway-person.ts", "platform/apps/server/src/http-adapter.ts", "platform/apps/server/src/sign-in.ts"]);
});
