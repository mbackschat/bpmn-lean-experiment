/** A version as a server stored it before its days of history had a place of their own. */
import { createHash } from "node:crypto";

import { PostgresqlExactArtifactStore } from "@bpmn-lean/platform-artifact-store";
import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { profile, text } from "./decision-file-platform.ts";

/** One process from its start to its end, with `attribute` written at it. */
export const model = (attribute: string, processId = "Kept"): Uint8Array => text(`<?xml version="1.0" encoding="UTF-8"?>
<definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="D" targetNamespace="urn:t">
<process id="${processId}" isExecutable="true"${attribute}><startEvent id="S"/><sequenceFlow id="F" sourceRef="S" targetRef="E"/><endEvent id="E"/></process></definitions>`);
export const days = (value: string): string => ` camunda:historyTimeToLive="${value}"`;

/** Versions 1, 2 and so on of the process `Kept`, each with one of `files` and taken by the engine, in the tables as migration 62 left them. */
export async function storeVersionsFromBefore(runtime: PostgresqlRuntime, files: readonly Uint8Array[]): Promise<void> {
  const artifacts = new PostgresqlExactArtifactStore(runtime);
  const bytesOf = (value: string): Buffer => Buffer.from(value, "utf8");
  await runtime.query({ text: "INSERT INTO bpmn_platform.definition_version_heads (process_id, next_version) VALUES ($1, $2)", values: [bytesOf("Kept"), files.length + 1] });
  for (const [index, bytes] of files.entries()) {
    const sha256 = createHash("sha256").update(bytes).digest("hex");
    await artifacts.put({ sha256, bytes });
    await runtime.query({
      text: `
        INSERT INTO bpmn_platform.definition_versions (process_id, version, source_kind, source_id, source_sha256, source_byte_length,
          source_declared_encoding, source_decoded_as, semantic_profile, start_capabilities_json)
        VALUES ($1, $2, 'bpmnSource', $3, $4, $5, $6, 'UTF-8', $7, $8)
      `,
      values: [bytesOf("Kept"), index + 1, bytesOf("s"), sha256, bytes.byteLength, bytesOf("UTF-8"), bytesOf(profile.id), JSON.stringify({ messageStarts: [], timerStarts: [] })],
    });
    await runtime.query({ text: "INSERT INTO bpmn_platform.definition_engine_registrations (process_id, version, state) VALUES ($1, $2, 'registered')", values: [bytesOf("Kept"), index + 1] });
  }
}
