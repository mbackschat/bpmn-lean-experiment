import assert from "node:assert/strict";
import { test } from "node:test";

import { serializeCanonicalExecutionPublicationValue } from "@bpmn-lean/platform-contracts";
import type { ExecutionPublicationPage } from "@bpmn-lean/platform-contracts";
import {
  PostgresqlOperateRecoveryFenceError,
  PostgresqlOperateRecoveryStepKind,
} from "@bpmn-lean/platform-operate";
import type { ExecutionPublicationProjectionImage } from "@bpmn-lean/platform-operate";
import {
  decodeOperateRecoveryCandidateKey,
} from "@bpmn-lean/platform-operate";
import {
  PostgresqlExecutionRecoveryStep,
} from "@bpmn-lean/platform-operate";
import {
  PostgresqlFlowNodeOccurrenceRecoveryStep,
} from "@bpmn-lean/platform-operate";

import { current, firstPage, headOnlyPage, registration, secondPage } from "./execution-publication-fixture.ts";
import { storedExecution, storedGaps } from "./stored-occurrence-pair-fixture.ts";

test("PostgreSQL Operate recovery exposes one erasable closed step result", () => {
  assert.deepEqual(Object.values(PostgresqlOperateRecoveryStepKind), [
    "complete",
    "undecided",
    "retry",
    "fail",
  ]);
});

test("candidate keys preserve U+0000 and reject malformed UTF-8 before I/O", async () => {
  const exact = "instance\u0000é😀";
  assert.equal(
    decodeOperateRecoveryCandidateKey(new TextEncoder().encode(exact)),
    exact,
  );

  let queryCount = 0;
  let gatewayCount = 0;
  const runtime = {
    query: async () => {
      queryCount += 1;
      throw new Error("unexpected SQL");
    },
  };
  const execution = new PostgresqlExecutionRecoveryStep({
    runtime: runtime as never,
    gateway: {
      observe: async () => {
        gatewayCount += 1;
        throw new Error("unexpected gateway");
      },
    },
  });
  const occurrence = new PostgresqlFlowNodeOccurrenceRecoveryStep({
    runtime: runtime as never,
    gateway: {
      observe: async () => {
        gatewayCount += 1;
        throw new Error("unexpected gateway");
      },
    },
  });
  for (const step of [execution, occurrence]) {
    await assert.rejects(step.prepare(Uint8Array.of(0xc3, 0x28)), /UTF-8/u);
  }
  assert.equal(queryCount, 0);
  assert.equal(gatewayCount, 0);
});

test("database Error and TypeError failures stay outside recovery outcomes", async () => {
  let gatewayCount = 0;
  const gateway = {
    observe: async () => {
      gatewayCount += 1;
      return { kind: "notReady" };
    },
  };
  for (const infrastructureError of [
    new Error("database unavailable"),
    new TypeError("driver rejected query"),
  ]) {
    const runtime = {
      query: async () => {
        throw infrastructureError;
      },
    };
    for (const step of [
      new PostgresqlExecutionRecoveryStep({ runtime: runtime as never, gateway }),
      new PostgresqlFlowNodeOccurrenceRecoveryStep({ runtime: runtime as never, gateway }),
    ]) {
      await assert.rejects(
        step.prepare(new TextEncoder().encode("instance")),
        infrastructureError,
      );
    }
  }
  assert.equal(gatewayCount, 0);
});

const canonical = (value: unknown) => new TextDecoder().decode(serializeCanonicalExecutionPublicationValue(value));

/** The rows in which one statement reads the registration and `image`. */
function executionRows(
  image: ExecutionPublicationProjectionImage | null, observation: string = registration.observation, unknownSince: string | null = null,
): readonly Readonly<Record<string, unknown>>[] {
  const { instance, locator, ordinal } = registration;
  const header = {
    registration_ordinal: String(ordinal),
    registration_process_instance_id: Buffer.from(instance.processInstanceId),
    registration_process_id: Buffer.from(instance.definition.processId),
    registration_definition_version: String(instance.definition.version),
    registration_source_sha256: instance.definition.source.sha256,
    registration_identity_json: JSON.stringify(instance),
    registration_locator: Buffer.from(locator),
    registration_observation: observation,
    registration_unknown_since: unknownSince,
    identity_json: image === null ? null : canonical(image.identity),
    status: image?.status ?? null,
    head_revision: image === null ? null : String(image.headRevision),
    producer_head_revision: image === null ? null : String(image.producerHeadRevision),
    current_json: image === null || image.current === null ? null : canonical(image.current),
    execution_gaps: storedGaps(image?.gaps),
  };
  const none = {
    from_revision: null, through_revision: null, command_id: null, batch_json: null,
    revision: null, batch_from_revision: null, record_json: null,
  };
  return image === null ? [{ ...header, ...none }] : image.batches.flatMap((batch) => batch.transitions.map((record) => ({
    ...header,
    from_revision: String(batch.fromRevision),
    through_revision: String(batch.throughRevision),
    command_id: Buffer.from(batch.commandId),
    batch_json: canonical(batch),
    revision: String(record.revision),
    batch_from_revision: String(batch.fromRevision),
    record_json: canonical(record),
  })));
}

test("a page still counts when the registration was closed between its reading and its writing", async () => {
  const stored = storedExecution(firstPage(3));
  for (const observation of ["active", "closed"]) {
    let atCommit = "active";
    const written: string[] = [];
    const query = async ({ text }: Readonly<{ text: string }>) => {
      if (/^\s*(?:INSERT|UPDATE|DELETE)/u.test(text)) written.push(text);
      return /^\s*WITH registration/u.test(text) ? { rows: executionRows(stored, atCommit) } : { rows: [] };
    };
    const step = new PostgresqlExecutionRecoveryStep({ runtime: { query } as never, gateway: { observe: async () => ({ kind: "available", page: secondPage() }) } });
    const prepared = await step.prepare(new TextEncoder().encode(registration.instance.processInstanceId));
    if (prepared.kind !== "complete") return assert.fail(prepared.kind);
    atCommit = observation;
    await prepared.apply({ query } as never);
    assert.equal(written.filter((text) => text.includes("INSERT INTO")).length, 3, observation);
  }
});

test("a late answer of a worker writes nothing over what another one has stored meanwhile", async () => {
  const goesOn = [firstPage(3), secondPage()];
  const over = [firstPage(3), {
    ...secondPage(),
    current: { revision: 3, state: { ...current(3).state, status: "completed", openWaits: [] } },
  } as ExecutionPublicationPage];
  for (const pages of [goesOn, over]) {
    for (const late of [{ kind: "available", page: firstPage() }, { kind: "unavailable", stopped: "endedOutsideEngine" }]) {
      let stored: ExecutionPublicationProjectionImage | null = null;
      const written: string[] = [];
      const query = async ({ text }: Readonly<{ text: string }>) => {
        if (/^\s*(?:INSERT|UPDATE|DELETE)/u.test(text)) written.push(text);
        return /^\s*WITH registration/u.test(text) ? { rows: executionRows(stored) } : { rows: [] };
      };
      const step = new PostgresqlExecutionRecoveryStep({ runtime: { query } as never, gateway: { observe: async () => late } });
      const prepared = await step.prepare(new TextEncoder().encode(registration.instance.processInstanceId));
      if (!("apply" in prepared) || prepared.apply === undefined) return assert.fail(prepared.kind);
      stored = storedExecution(...pages);
      await assert.rejects(prepared.apply({ query } as never), PostgresqlOperateRecoveryFenceError);
      assert.deepEqual(written, []);
      stored = null;
      await prepared.apply({ query } as never);
      assert.notEqual(written.length, 0, "the same answer is written where nothing changed");
    }
  }
});

/** What a step makes of `stored` while the engine answers `answers` in turn, and the cursors it asked for. */
async function prepareStep(stored: ExecutionPublicationProjectionImage | null, answers: readonly unknown[]) {
  const cursors: number[] = [];
  const query = async ({ text }: Readonly<{ text: string }>) => ({ rows: /^\s*WITH registration/u.test(text) ? executionRows(stored) : [] });
  const step = new PostgresqlExecutionRecoveryStep({ runtime: { query } as never, gateway: { observe: async ({ afterRevision }) => {
    cursors.push(afterRevision);
    return answers[cursors.length - 1];
  } } });
  return { prepared: await step.prepare(new TextEncoder().encode(registration.instance.processInstanceId)), cursors };
}

const missing = { kind: "gap", retainedAfterRevision: 4, early: true } as const;
const afterGap = { ...headOnlyPage(4, true), headRevision: 4 };

test("a gap is written with the page after it, ends the occurrences and is judged against what is stored by then", async () => {
  const { prepared, cursors } = await prepareStep(storedExecution(firstPage()), [missing, { kind: "available", page: afterGap }]);
  if (prepared.kind !== "complete") return assert.fail(prepared.kind);
  assert.deepEqual(cursors, [2, 4]);
  for (const [stored, overtaken] of [[storedExecution(firstPage()), false], [storedExecution(firstPage(3), secondPage()), true]] as const) {
    const written: (readonly [table: string | undefined, values: readonly unknown[]])[] = [];
    const query = async ({ text, values = [] }: Readonly<{ text: string; values?: readonly unknown[] }>) => {
      if (text.includes("clock_timestamp") && text.trimStart().startsWith("SELECT")) return { rows: [{ now_epoch_ms: "7000" }] };
      if (/^\s*(?:INSERT|UPDATE|DELETE)/u.test(text)) written.push([/bpmn_platform\.(\w+)/u.exec(text)?.[1], values]);
      return { rows: /^\s*WITH registration/u.test(text) ? executionRows(stored) : [], rowCount: 1 };
    };
    if (overtaken) {
      await assert.rejects(prepared.apply({ query } as never), PostgresqlOperateRecoveryFenceError);
      assert.deepEqual(written, []);
      continue;
    }
    await prepared.apply({ query } as never);
    assert.deepEqual(written.map(([table]) => table).slice(0, 3),
      ["operate_execution_publications", "operate_execution_history_gaps", "operate_flow_node_occurrence_publications"]);
    assert.deepEqual(written[1]![1].slice(1), [2, 4, 7_000, true]);
    assert.equal(written[2]![1][2], "lost");
  }
});

test("a gap without a page after it leaves nothing behind, and an answer that does not go beyond its question is refused", async () => {
  for (const [answers, kind] of [
    [[missing, { kind: "unavailable" }], "retry"],
    [[missing, { kind: "unavailable", paused: true }], "undecided"],
    [[missing, { ...missing, retainedAfterRevision: 5 }], "undecided"],
    [[missing, { kind: "available", page: { ...afterGap, current: null } }], "retry"],
    [[missing, { kind: "available", page: firstPage() }], "fail"],
    [[missing, missing], "fail"],
    [[{ kind: "unavailable", paused: true }], "undecided"],
  ] as const) {
    const { prepared } = await prepareStep(storedExecution(firstPage()), answers);
    assert.equal(prepared.kind, kind, JSON.stringify(answers));
    assert.equal("apply" in prepared && prepared.apply !== undefined, false);
  }
});

test("an instance the engine does not know is noted and told once, asked for again, and no longer noted once the engine knows it", async () => {
  const observed = async (unknownSince: string | null, answer: unknown, stored = storedExecution(firstPage())) => {
    const written: string[] = [];
    const query = async ({ text }: Readonly<{ text: string }>) => {
      if (/^\s*UPDATE/u.test(text) && text.includes("unknown_to_engine_since_epoch_ms")) {
        written.push(/unknown_to_engine_since_epoch_ms = NULL/u.test(text) ? "known" : "unknown");
      }
      return /^\s*WITH registration/u.test(text) ? { rows: executionRows(stored, "active", unknownSince) } : { rows: [], rowCount: 1 };
    };
    const step = new PostgresqlExecutionRecoveryStep({ runtime: { query } as never, gateway: { observe: async () => answer } });
    const prepared = await step.prepare(new TextEncoder().encode(registration.instance.processInstanceId));
    if ("apply" in prepared) await prepared.apply?.({ query } as never);
    return [prepared.kind, written, prepared.cause === null ? null : (prepared.cause.error as Error).name];
  };
  const unknown = { kind: "notFound" };
  assert.deepEqual(await observed(null, unknown), ["undecided", ["unknown"], "DiagnosedFailure"]);
  assert.deepEqual(await observed("1000", unknown), ["undecided", [], null]);
  assert.deepEqual(await observed(null, { kind: "available", page: secondPage() }, storedExecution(firstPage(3))), ["complete", [], null]);
  assert.deepEqual(await observed("1000", { kind: "available", page: secondPage() }, storedExecution(firstPage(3))), ["complete", ["known"], null]);
  assert.deepEqual(await observed("1000", { kind: "unavailable", stopped: "endedOutsideEngine" }), ["undecided", ["known"], null]);
  // The engine answers so of an instance it knows alone, as while it looks for one of its Runs, which can take a day.
  assert.deepEqual(await observed("1000", { kind: "unavailable", paused: true }), ["undecided", ["known"], null]);
  assert.deepEqual(await observed(null, { kind: "unavailable", paused: true }), ["undecided", [], null]);
  assert.deepEqual(await observed("1000", { kind: "unavailable" }), ["retry", [], null]);
  assert.deepEqual(await observed("1000", { kind: "integrityFailure" }), ["fail", [], null]);
});

test("a gap up to the end of a finished or a terminated instance closes its registration with the gap", async () => {
  const end = current(4);
  for (const last of [{ ...end, state: { ...end.state, status: "completed", openWaits: [] } }, { ...end, stopped: "endedOutsideEngine" }]) {
    const { prepared } = await prepareStep(storedExecution(firstPage()), [missing, { kind: "available", page: { ...afterGap, current: last } }]);
    if (prepared.kind !== "complete") return assert.fail(prepared.kind);
    const written: (string | undefined)[] = [];
    await prepared.apply({ query: async ({ text }: Readonly<{ text: string }>) => {
      if (text.includes("clock_timestamp") && text.trimStart().startsWith("SELECT")) return { rows: [{ now_epoch_ms: "7000" }] };
      if (/^\s*INSERT/u.test(text)) written.push(/bpmn_platform\.(\w+)/u.exec(text)?.[1]);
      if (text.includes("SET observation = 'closed'")) written.push("closed");
      return { rows: /^\s*WITH registration/u.test(text) ? executionRows(storedExecution(firstPage())) : [], rowCount: 1 };
    } } as never);
    assert.deepEqual(written.slice(0, 4),
      ["operate_execution_publications", "operate_execution_history_gaps", "operate_flow_node_occurrence_publications", "closed"]);
  }
});
