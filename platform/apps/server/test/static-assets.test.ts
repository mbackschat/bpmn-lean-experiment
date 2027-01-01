import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import {
  mkdtemp,
  mkdir,
  rm,
  symlink,
  writeFile,
} from "node:fs/promises";
import { createServer } from "node:http";
import { tmpdir } from "node:os";
import { basename, join } from "node:path";
import { test } from "node:test";

import {
  createPlatformHttpServer,
  createStaticAssets,
} from "@bpmn-lean/platform-server";
import { unexpectedInternalFailure } from "@bpmn-lean/platform-contracts/testing";

test("serves SPA assets with bounded MIME and cache policy", async () => {
  const root = await createAssetTree();
  try {
    const { route } = await createStaticAssets(root);

    const index = await route(new Request("http://platform.test/instances/one"));
    assert.equal(index?.status, 200);
    assert.equal(index?.headers.get("content-type"), "text/html; charset=utf-8");
    assert.equal(index?.headers.get("cache-control"), "no-cache");
    assert.equal(await index?.text(), "<h1>platform</h1>");

    const asset = await route(
      new Request("http://platform.test/assets/app-D3BrNGB4.js"),
    );
    assert.equal(asset?.status, 200);
    assert.equal(asset?.headers.get("content-type"), "text/javascript; charset=utf-8");
    assert.equal(
      asset?.headers.get("cache-control"),
      "public, max-age=31536000, immutable",
    );

    const unversioned = await route(
      new Request("http://platform.test/assets/readme.js"),
    );
    assert.equal(unversioned?.headers.get("cache-control"), "no-cache");
    assert.equal(
      await route(new Request("http://platform.test/assets/missing.js")),
      null,
    );
    assert.equal(
      await route(new Request("http://platform.test/assets")),
      null,
    );

    const head = await route(
      new Request("http://platform.test/assets/app-D3BrNGB4.js", {
        method: "HEAD",
      }),
    );
    assert.equal(head?.status, 200);
  } finally {
    await rm(root, { recursive: true, force: true });
  }
});

test("never escapes its root through raw, encoded, or symlink traversal", async () => {
  const parent = await mkdtemp(join(tmpdir(), "bpmn-platform-static-boundary-"));
  const root = join(parent, "web");
  const secret = join(parent, "secret.txt");
  await mkdir(root);
  await writeFile(join(root, "index.html"), "safe-index");
  await writeFile(secret, "outside-secret");
  await symlink(secret, join(root, "leak.txt"));
  try {
    const { route } = await createStaticAssets(root);
    for (const path of [
      `/../${basename(secret)}`,
      `/..%2f${basename(secret)}`,
      "/%2e%2e%2fsecret.txt",
      "/%5c..%5csecret.txt",
      "/leak.txt",
    ]) {
      const response = await route(new Request(`http://platform.test${path}`));
      assert.notEqual(await response?.text(), "outside-secret", path);
    }
  } finally {
    await rm(parent, { recursive: true, force: true });
  }
});

test("refuses an empty root itself instead of serving the working directory", async () => {
  for (const root of ["", " "]) {
    await assert.rejects(createStaticAssets(root), { name: "PlatformConfigurationError" });
  }
});

test("names the build by index.html as built, in the served page and on every answer under /api", async () => {
  const built = `<!doctype html><html><head><meta charset="UTF-8"></head><body><div id="root"></div></body></html>`;
  const served = built.replace("</head>", `<meta name="bpmn-web-build" content="${sha256(built)}"></head>`);
  const root = await createAssetTree(built);
  const assets = await createStaticAssets(root);
  const server = createPlatformHttpServer({
    publicOrigin: "http://127.0.0.1:8388",
    webBuild: assets.webBuild,
    routes: [answers, assets.route],
    reportInternalFailure: () => undefined,
  });
  const origin = `http://127.0.0.1:${await listen(server)}`;
  try {
    for (const path of ["/", "/index.html", "/index.html/", "/instances/one"]) {
      const page = await fetch(`${origin}${path}`);
      assert.equal(await page.text(), served, path);
      assert.equal(page.headers.get("content-length"), String(Buffer.byteLength(served)), path);
      assert.equal(page.headers.get("cache-control"), "no-cache", path);
    }
    const head = await fetch(origin, { method: "HEAD" });
    assert.equal(head.headers.get("content-length"), String(Buffer.byteLength(served)));
    for (const [method, path, status] of [
      ["GET", "/api/answer", 200], ["POST", "/api/answer", 200], ["GET", "/api/nothing", 204], ["GET", "/api/download", 200],
      ["GET", "/api/broken", 500], ["GET", "/api/unknown", 404], ["GET", "/api", 404],
    ] as const) {
      const response = await fetch(`${origin}${path}`, { method });
      await response.arrayBuffer();
      assert.deepEqual([response.status, response.headers.get("bpmn-web-build")], [status, sha256(built)], `${method} ${path}`);
    }
  } finally {
    await closed(server);
    await rm(root, { recursive: true, force: true });
  }
});

test("an address longer than any file's name is answered as every other one without a file", async () => {
  const root = await createAssetTree("<head></head>page");
  try {
    const { route } = await createStaticAssets(root);
    for (const long of ["a".repeat(300), "deep/".repeat(1_000)]) {
      assert.equal((await route(new Request(`http://platform.test/${long}`)))?.status, 200, "the page, whose own addresses have no file either");
      assert.equal(await route(new Request(`http://platform.test/assets/${long}`)), null);
    }
  } finally {
    await rm(root, { recursive: true, force: true });
  }
});

test("reads index.html once, at the start, so that the page and the answers name one build", async () => {
  const root = await createAssetTree("<head></head>first");
  try {
    const { route, webBuild } = await createStaticAssets(root);
    await writeFile(join(root, "index.html"), "<head></head>second");
    const page = await route(new Request("http://platform.test/"));
    assert.equal(webBuild, sha256("<head></head>first"));
    assert.equal(await page?.text(), `<head><meta name="bpmn-web-build" content="${webBuild}"></head>first`);
  } finally {
    await rm(root, { recursive: true, force: true });
  }
});

test("names no build where there is no index.html at the start, and serves one that comes later as it is", async () => {
  const root = await mkdtemp(join(tmpdir(), "bpmn-platform-static-empty-"));
  try {
    const assets = await createStaticAssets(root);
    assert.equal(assets.webBuild, null);
    const server = createPlatformHttpServer({
      publicOrigin: "http://127.0.0.1:8388",
      webBuild: assets.webBuild,
      routes: [answers, assets.route],
      reportInternalFailure: unexpectedInternalFailure,
    });
    const origin = `http://127.0.0.1:${await listen(server)}`;
    try {
      assert.equal((await fetch(`${origin}/api/answer`)).headers.get("bpmn-web-build"), null);
      await writeFile(join(root, "index.html"), "<head></head>late");
      assert.equal(await (await fetch(origin)).text(), "<head></head>late");
    } finally {
      await closed(server);
    }
  } finally {
    await rm(root, { recursive: true, force: true });
  }
});

test("an index.html that cannot be read ends the start as a wrong setting", async () => {
  const root = await mkdtemp(join(tmpdir(), "bpmn-platform-static-loop-"));
  try {
    await symlink("index.html", join(root, "index.html"));
    await assert.rejects(createStaticAssets(root), { name: "PlatformConfigurationError" });
  } finally {
    await rm(root, { recursive: true, force: true });
  }
});

const answers = async (request: Request): Promise<Response | null> => {
  switch (new URL(request.url).pathname) {
    case "/api/answer": return new Response("{}", { headers: { "content-type": "application/json" } });
    case "/api/nothing": return new Response(null, { status: 204 });
    case "/api/download": return new Response(new ReadableStream<Uint8Array>({
      start: (controller) => { controller.enqueue(new TextEncoder().encode("part")); controller.close(); },
    }), { headers: { "content-disposition": "attachment" } });
    case "/api/broken": throw new Error("broken");
    default: return null;
  }
};

function sha256(text: string): string {
  return createHash("sha256").update(text).digest("hex");
}

async function closed(server: ReturnType<typeof createServer>): Promise<void> {
  await new Promise<void>((resolve, reject) => {
    server.close((error) => error === undefined ? resolve() : reject(error));
  });
}

test("leaves API misses to the ordered API JSON 404", async () => {
  const root = await createAssetTree();
  const server = createPlatformHttpServer({
    publicOrigin: "http://127.0.0.1:8388",
    routes: [(await createStaticAssets(root)).route],
    reportInternalFailure: unexpectedInternalFailure,
  });
  const port = await listen(server);
  try {
    for (const path of ["/api", "/api/unknown", "/api%2Funknown"]) {
      const response = await fetch(`http://127.0.0.1:${port}${path}`);
      assert.equal(response.status, 404);
      assert.deepEqual(await response.json(), {
        error: { code: "notFound", message: "Resource not found." },
      });
    }
    assert.equal(
      await (await createStaticAssets(root)).route(new Request("http://platform.test/api")),
      null,
    );
    assert.equal(
      await (await createStaticAssets(root)).route(new Request("http://platform.test/", {
        method: "POST",
      })),
      null,
    );
  } finally {
    await new Promise<void>((resolve, reject) => {
      server.close((error) => error === undefined ? resolve() : reject(error));
    });
    await rm(root, { recursive: true, force: true });
  }
});

async function createAssetTree(index = "<h1>platform</h1>"): Promise<string> {
  const root = await mkdtemp(join(tmpdir(), "bpmn-platform-static-"));
  await mkdir(join(root, "assets"));
  await writeFile(join(root, "index.html"), index);
  await writeFile(join(root, "assets", "app-D3BrNGB4.js"), "export {};\n");
  await writeFile(join(root, "assets", "readme.js"), "export {};\n");
  return root;
}

async function listen(server: ReturnType<typeof createServer>): Promise<number> {
  await new Promise<void>((resolve, reject) => {
    server.once("error", reject);
    server.listen(0, "127.0.0.1", () => resolve());
  });
  const address = server.address();
  assert.ok(address !== null && typeof address !== "string");
  return address.port;
}
