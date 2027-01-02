import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { mkdir, mkdtemp, readFile, readdir, rm, symlink, truncate, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";

import { ArtifactConflictError, ArtifactPutStatus, FileArtifactStore } from "../dist/index.js";
import { registerExactArtifactStoreContract } from "./support/artifact-store-contract.ts";
import type { StoredArtifactRecord } from "./support/artifact-store-contract.ts";

registerExactArtifactStoreContract("FileArtifactStore", async (run) => {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-artifacts-"));
  const directory = join(root, "sha256");
  try {
    await run({
      store: new FileArtifactStore(root),
      corruptStoredContent: async (sha256) => {
        const path = join(directory, sha256);
        const bytes = Uint8Array.from(await readFile(path));
        bytes[0] = (bytes[0] ?? 0) ^ 0xff;
        await writeFile(path, bytes);
      },
      readStoredRecord: async (sha256): Promise<StoredArtifactRecord> => {
        const bytes = Uint8Array.from(await readFile(join(directory, sha256)));
        return { sha256, byteLength: bytes.byteLength, bytes };
      },
    });
    const entries = await readDirectoryIfPresent(directory);
    assert.deepEqual(
      entries.filter((name) => name.startsWith(".")),
      [],
    );
  } finally {
    await rm(root, { recursive: true, force: true });
  }
});

test("a stored file that was cut or cannot be read is repaired, and what is no file stays", async () => {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-artifacts-"));
  try {
    const store = new FileArtifactStore(root);
    const bytes = new TextEncoder().encode("a stored file");
    const sha256 = createHash("sha256").update(bytes).digest("hex");
    const path = join(root, "sha256", sha256);
    await store.put({ sha256, bytes });
    for (const damage of [async () => { await truncate(path, 3); }, async () => { await truncate(path, 0); }, async () => { await rm(path); await symlink(path, path); }]) {
      await damage();
      assert.deepEqual(await store.put({ sha256, bytes }), { status: ArtifactPutStatus.Repaired });
      assert.deepEqual(await store.get(sha256), bytes);
    }

    await rm(path);
    await mkdir(path);
    await assert.rejects(store.put({ sha256, bytes }), (error: unknown) => error instanceof ArtifactConflictError && error.sha256 === sha256);
    assert.deepEqual(await readDirectoryIfPresent(join(root, "sha256")), [sha256], "nothing is left beside it");
  } finally {
    await rm(root, { recursive: true, force: true });
  }
});

async function readDirectoryIfPresent(path: string): Promise<readonly string[]> {
  try {
    return await readdir(path);
  } catch (error: unknown) {
    if (error instanceof Error && "code" in error && error.code === "ENOENT") {
      return [];
    }
    throw error;
  }
}
