import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { test } from "node:test";
import { ArtifactConflictError } from "@bpmn-lean/platform-artifact-store";
import { DefinitionStartDescriptionStatus, DefinitionStartReadinessStatus, DefinitionStartStatus } from "@bpmn-lean/platform-engine-gateway";
import type { DefinitionVersionStarter, PreparedDefinitionVersionStartRequest } from "@bpmn-lean/platform-engine-gateway";

import type { HumanTaskCatalogV1 } from "@bpmn-lean/platform-contracts";
import {
  ConfirmedProcessInstanceIntegrityError,
  ConfirmedProcessInstanceState,
  DefinitionPresentationIntegrityError,
  DefinitionScheduleState,
  DefinitionStartService,
  ConfirmedProcessInstancePublicationService,
  MessageStartPublicationIntegrityError,
  MessageStartPublicationState,
} from "@bpmn-lean/platform-definitions";
import type {
  CallerPlace,
  ConfirmedProcessInstanceRepository,
  DefinitionCallRepository,
  DefinitionDeploymentNumberRepository,
  DefinitionEngineRegistrationRepository,
  DefinitionNumberRepository,
  DefinitionMetadata,
  DefinitionPresentationRepository,
  DefinitionRepository,
  DirectProcessInstanceHost,
  ExactArtifactStore,
  DefinitionScheduleRecord,
  DefinitionScheduleRepository,
  HumanTaskCatalogRepository,
  MessageStartPublicationRepository,
  NewDefinitionMetadata,
} from "@bpmn-lean/platform-definitions";
import { judgedIn } from "./judged-row.ts";

export type DefinitionsRepositoryContractFixture = Readonly<{
  definitions: DefinitionRepository & DefinitionNumberRepository & DefinitionEngineRegistrationRepository & DefinitionDeploymentNumberRepository & DefinitionCallRepository & HumanTaskCatalogRepository;
  presentations: DefinitionPresentationRepository;
  confirmed: ConfirmedProcessInstanceRepository & Readonly<{ startersOf(processInstanceIds: readonly string[], reportUnreadable: (error: unknown) => void): Promise<ReadonlyMap<string, string | null>>; recordedInstances(processInstanceIds: readonly string[]): Promise<Readonly<{ recorded: ReadonlySet<string>; open: ReadonlySet<string> }>> }>;
  schedules: DefinitionScheduleRepository;
  messages: MessageStartPublicationRepository;
  dispose: () => Promise<void>;
}>;

export type DefinitionsRepositoryContractFactory =
  () => Promise<DefinitionsRepositoryContractFixture>;

export const sourceBytes = new TextEncoder().encode("<exact-definition/>");
export const sourceSha256 = createHash("sha256").update(sourceBytes).digest("hex");
export const overlayBytes = new TextEncoder().encode('{"selection":"original"}');
export const laterOverlayBytes = new TextEncoder().encode('{"selection":"later"}');
/** What the DMN files of the contract's versions hold; PostgreSQL refuses a version whose bytes the artifact store does not have. */
export const decisionFileContents = ["a", "b", "B", "changed", "x"].map((content) => new TextEncoder().encode(content));
const decisionFileBytes = new TextEncoder().encode("<definitions/>");
const laterDecisionFileBytes = new TextEncoder().encode("<definitions />");
export const overlayIdentity = { id: "overlay-🚀\u0000", sha256: digest(overlayBytes) };
export const laterOverlayIdentity = { id: overlayIdentity.id, sha256: digest(laterOverlayBytes) };

function digest(bytes: Uint8Array): string {
  return createHash("sha256").update(bytes).digest("hex");
}

export function registerDefinitionsRepositoryContract(
  label: string,
  createFixture: DefinitionsRepositoryContractFactory,
): void {
  test(`${label}: a version keeps its DMN files in the order of their names, and a version without any has none`, async () => {
    const fixture = await createFixture();
    try {
      const { definitions } = fixture;
      const file = (name: string, content: string, ...decisions: string[]) => ({ name, sha256: digest(new TextEncoder().encode(content)), byteLength: content.length, decisions });
      const first = [file("b \u{1f680}.dmn", "b", "rate", "second"), file("B.dmn", "B"), file("a.dmn", "a", "discount")];
      const metadataOf = metadata("Decision_Files");
      await definitions.allocateNext(metadataOf, null, first);
      await definitions.allocateNext(metadataOf, null, [file("a.dmn", "changed", "discount")]);
      await definitions.allocateNext(metadataOf, null, []);
      const held = async (version: number) => await definitions.decisionFiles({ processId: metadataOf.processId, version });
      assert.deepEqual(await held(1), [first[1], first[2], first[0]]);
      assert.deepEqual(await held(2), [file("a.dmn", "changed", "discount")]);
      assert.deepEqual([await held(3), await held(4)], [[], []]);
      await assert.rejects(definitions.allocateNext(metadataOf, null, [file("a.dmn", "a"), file("a.dmn", "a")]));
      assert.equal((await definitions.listVersions(metadataOf.processId)).length, 3, "a refused file takes its version with it");
      const holder = { ...metadataOf, processId: "Other_Holder" };
      await definitions.allocateNext(holder, null, [file("x.dmn", "x", "second", "rate"), file("a.dmn", "a", "discount")]);
      const elsewhere = async (version: number) => await definitions.decisionsElsewhere({ processId: metadataOf.processId, version });
      assert.deepEqual(await elsewhere(1), ["rate", "second"].map((decision) => ({ decision, processId: "Other_Holder", version: 1 })));
      await definitions.recordEngineRegistration({ processId: "Other_Holder", version: 1 }, { state: "refused", code: "x" });
      assert.deepEqual(await elsewhere(1), [], "a refused version holds nothing");
    } finally { await fixture.dispose(); }
  });
  test(`${label}: the engine's answer is read of one version alone`, async () => {
    await usingFixture(createFixture, async ({ definitions }) => {
      const { processId } = await definitions.allocateNext(metadata("Answers"), null, []);
      await definitions.allocateNext(metadata(processId), null, []);
      await definitions.allocateNext(metadata(processId), null, []);
      await definitions.recordEngineRegistration({ processId, version: 1 }, { state: "registered" });
      await definitions.recordEngineRegistration({ processId, version: 2 }, { state: "refused", code: "x" });
      const answers = [];
      for (const version of [1, 2, 3, 4]) answers.push(await definitions.engineRegistration({ processId, version }));
      assert.deepEqual(answers, [{ state: "registered" }, { state: "refused", code: "x" }, null, null]);
      assert.equal(await definitions.engineRegistration({ processId: "Other", version: 1 }), null);
      // What a version declares and calls stands with it as long as it is pending, and what the engine tells is taken with its answer.
      const linked = await definitions.allocateNext(metadata("Linked"), null, [], 0, undefined, { declared: ["Linked", "Second\u0000%"], called: ["Check"] });
      const waiting = (await definitions.pendingProcesses()).filter((one) => one.processId === "Linked" || one.processId === processId);
      assert.deepEqual(waiting.find((one) => one.processId === "Linked"), { processId: "Linked", version: 1, declared: ["Linked", "Second\u0000%"], called: ["Check"], refusal: null });
      assert.deepEqual(waiting.find((one) => one.processId === processId), { processId, version: 3, declared: [processId], called: [], refusal: null }, "one that names nothing else declares its own process");
      const deployedAs = { processId: "Check", version: 5, sourceSha256: "c".repeat(64) };
      const registered = { numbers: [{ processId: "Linked", version: 1 }, { processId: "Second\u0000%", version: 7 }],
        calls: [{ caller: { processId: "Linked", version: 1, deployedAs: null }, element: "Call", called: { processId: "Check", version: 4, deployedAs }, within: false },
          { caller: { processId: "Second\u0000%", version: 7, deployedAs: null }, element: "Inner", called: { processId: "Linked", version: 1, deployedAs: null }, within: true }] };
      const refusal = { code: "host.call.options", evidence: "Deploy `Check\u0000` again 😀." };
      const refusalNow = async () => (await definitions.pendingProcesses()).find((one) => one.processId === "Linked")?.refusal;
      await definitions.recordCallRefusal(linked, refusal);
      assert.deepEqual(await refusalNow(), refusal);
      await definitions.recordCallRefusal(linked, null);
      assert.equal(await refusalNow(), null);
      await definitions.recordCallRefusal(linked, refusal);
      await definitions.recordEngineRegistration(linked, { state: "registered" }, registered);
      await definitions.recordEngineRegistration(linked, { state: "registered" }, registered);
      assert.equal((await definitions.pendingProcesses()).some((one) => one.processId === "Linked"), false);
      const kept = { reference: { processId: "Linked", version: 1 }, isWhole: true, ...registered };
      assert.deepEqual(await definitions.registeredProcesses(linked), kept);
      assert.equal(await definitions.registeredProcesses({ processId, version: 3 }), null, "a pending one calls nothing yet");
      assert.deepEqual(await definitions.registeredProcessesOf([linked, { processId: "Linked", version: 9 }]), [kept]);
      const linkedFile = { reference: { processId: "Linked", version: 1 }, declared: ["Linked", "Second\u0000%"], direct: [{ processId: "Check", version: 4 }] };
      const named = ["Second\u0000%", "Linked", "Check"];
      const newest = async () => (await definitions.newestProcesses(named)).toSorted((left, right) => left.processId < right.processId ? -1 : 1);
      assert.deepEqual(await newest(), [{ processId: "Linked", version: 1, file: linkedFile }, { processId: "Second\u0000%", version: 7, file: linkedFile }]);
      const reached = async (name: string) => (await definitions.reachedByNewest([name])).map(({ by, reached: { processId: called, version } }) => `${by === name ? "" : by}${called} ${String(version)}`).toSorted();
      assert.deepEqual([await reached("Linked"), await reached("Second\u0000%")], [["Check 4"], ["Check 4"]], "also through a neighbour in the file");
      // `Check` came with another number than the one called.
      const check = await definitions.allocateNext(metadata("Check"), null, []);
      await definitions.recordEngineRegistration(check, { state: "registered" }, { numbers: [{ processId: "Check", version: 5 }], calls: [] });
      const inForce = async (after: CallerPlace | null, limit: number) => await definitions.callersInForce(["Check"], after, limit);
      const caller = (name: string, version: number, isBehind: boolean) => ({ processId: name, version, file: { processId: "Linked", version: 1 }, isBehind });
      assert.deepEqual(await inForce(null, 5), { callers: [caller("Linked", 1, true), caller("Second\u0000%", 7, true)], total: 2, behind: 2 });
      assert.deepEqual(await inForce({ isBehind: true, processId: "Linked" }, 5), { callers: [caller("Second\u0000%", 7, true)], total: 2, behind: 2 });
      assert.deepEqual(await inForce(null, 0), { callers: [], total: 2, behind: 2 }, "the counts alone");
      const also = await definitions.allocateNext(metadata("Also"), null, []);
      await definitions.recordEngineRegistration(also, { state: "registered" }, { numbers: [{ processId: "Also", version: 1 }],
        calls: [{ caller: { processId: "Also", version: 1, deployedAs: null }, element: "Call", called: { processId: "Check", version: 5, deployedAs: null }, within: false }] });
      const current = { processId: "Also", version: 1, file: { processId: "Also", version: 1 }, isBehind: false };
      assert.deepEqual((await inForce(null, 1)).callers, [caller("Linked", 1, true)], "those behind before the first name");
      assert.deepEqual((await inForce({ isBehind: true, processId: "Second\u0000%" }, 5)).callers, [current]);
      // The second version of the file has the engine's next number of one process, while the other is newest in the first one still.
      const second = await definitions.allocateNext(metadata("Linked"), null, []);
      const next = { numbers: [{ processId: "Linked", version: 2 }], calls: null };
      await definitions.recordEngineRegistration(second, { state: "registered" }, next);
      assert.deepEqual((await newest()).map(({ version, file }) => [version, file?.reference.version, file?.direct]), [[5, 1, []], [2, 2, null], [7, 1, linkedFile.direct]]);
      const older = (name: string, version: number) => ({ processId: name, version, file: { processId: "Linked", version: 1 } });
      assert.deepEqual(await definitions.olderCallers(["Check"], 5), { callers: [older("Linked", 1)], total: 1 });
      assert.deepEqual((await inForce(null, 5)).callers, [caller("Second\u0000%", 7, true), current], "the other process of the file is still in force");
      const third = await definitions.allocateNext(metadata("Linked"), null, []);
      await definitions.recordEngineRegistration(third, { state: "registered" }, { numbers: [{ processId: "Linked", version: 3 }, { processId: "Second\u0000%", version: 8 }], calls: [] });
      assert.deepEqual(await definitions.olderCallers(["Other", "Check"], 5), { callers: [older("Linked", 1), older("Second\u0000%", 7)], total: 2 });
      assert.deepEqual(await definitions.olderCallers(["Check"], 1), { callers: [older("Linked", 1)], total: 2 });
      assert.deepEqual(await definitions.olderCallers(["Other"], 5), { callers: [], total: 0 });
      assert.deepEqual([...await definitions.storedSources([linked, { processId: "Linked", version: 9 }])], [[JSON.stringify(["Linked", 1]), linked.source.sha256]]);
    });
  });
  test(`${label}: a file saved later replaces a pending version of each of its processes, and none saved earlier does`, async () => {
    await usingFixture(createFixture, async ({ definitions }) => {
      const save = async (processId: string, ...others: readonly string[]) => await definitions.allocateNext(metadata(processId), null, [], 0, undefined, { declared: [processId, ...others], called: [] });
      const take = async (reference: { processId: string; version: number }, ...numbers: readonly (readonly [string, number])[]) => {
        await definitions.recordEngineRegistration(reference, { state: "registered" }, { numbers: numbers.map(([processId, version]) => ({ processId, version })), calls: [] });
      };
      const first = await save("First", "Shared\u0000%");
      const held = await save("Held", "Shared\u0000%");
      const by = async (reference: { processId: string; version: number }) => await definitions.replacingFile(reference, [reference.processId, "Shared\u0000%"]);
      await take(first, ["First", 1], ["Shared\u0000%", 1]);
      assert.equal(await by(held), null, "a file saved earlier");
      const later = await save("Later", "Shared\u0000%", "Held");
      assert.equal(await by(held), null, "one that is not in force");
      await take(later, ["Later", 1], ["Shared\u0000%", 2]);
      assert.deepEqual(await by(held), { processId: "Shared\u0000%", file: { processId: "Later", version: 1 } });
      assert.equal(await by(later), null, "a file does not replace itself");
      assert.equal(await definitions.replacingFile(held, ["Held"]), null, "only by a process that the engine numbered");
      // A lost version comes back to its place before its successors, and one without a successor is the latest of all.
      const back = await definitions.allocateNext(metadata("Back"), null, [], 1);
      await take(await save("Last", "Back"), ["Last", 1], ["Back", 1]);
      const lost = await definitions.allocateAt(metadata("Back"), null, [], 1);
      const newest = await definitions.allocateAt(metadata("Back"), null, [], 7);
      const replacing = async (reference: { processId: string; version: number } | null) => (await definitions.replacingFile(reference!, ["Back"]))?.file.processId ?? null;
      assert.deepEqual([back.version, await replacing(back), await replacing(lost), await replacing(newest)], [2, "Last", "Last", null]);
      const refusal = { state: "refused", code: "replaced", evidence: "`Later\u0000` is in use 😀." } as const;
      await definitions.recordCallRefusal(held, { code: "before", evidence: "Something else." });
      await definitions.recordEngineRegistration(held, refusal);
      assert.deepEqual(await definitions.engineRegistration(held), refusal);
      await definitions.recordCallRefusal(back, { code: "before", evidence: "Something else." });
      await definitions.recordEngineRegistration(back, { state: "refused", code: "x" });
      assert.deepEqual(await definitions.engineRegistration(back), { state: "refused", code: "x" }, "the words belong to their code");
      assert.deepEqual(await definitions.versionOfSource("Back", back.source.sha256), { processId: "Back", version: 7 });
      assert.deepEqual([await definitions.versionOfSource("Back", "f".repeat(64)), await definitions.versionOfSource("Nobody", back.source.sha256)], [null, null]);
    });
  });
  test(`${label}: a number that only the engine used is passed over, and given back while it is free`, async () => {
    await usingFixture(createFixture, async ({ definitions }) => {
      const { processId } = await definitions.allocateNext(metadata("Lost_Numbers"), null, []);
      assert.equal((await definitions.allocateNext(metadata(processId), null, [], 5)).version, 6);
      assert.equal((await definitions.allocateNext(metadata(processId), null, [], 3)).version, 7, "a lower one changes nothing");
      const back = await Promise.all([1, 2].map(async () => await definitions.allocateAt(metadata(processId), null, [], 4)));
      assert.deepEqual(back.map((stored) => stored?.version ?? null).sort(), [4, null], "one of two at a time gets it");
      assert.equal(await definitions.allocateAt(metadata(processId), null, [], 1), null);
      await definitions.recordEngineRegistration({ processId, version: 6 }, { state: "refused", code: "x" });
      assert.deepEqual(await definitions.storedNumbers(processId), { all: new Set([1, 4, 6, 7]), refused: new Set([6]) }, "pending and refused ones too");
      assert.deepEqual(await definitions.storedNumbers("Nobody"), { all: new Set(), refused: new Set() });
      assert.equal((await definitions.allocateAt(metadata(processId), null, [], 9))?.version, 9);
      assert.equal((await definitions.allocateNext(metadata(processId), null, [])).version, 10);
      const first = await definitions.allocateAt(metadata("First_Is_Lost"), null, [], 3);
      assert.deepEqual([first?.version, (await definitions.allocateNext(metadata("First_Is_Lost"), null, [])).version], [3, 4]);
    });
  });
  test(`${label}: nonnull overlay identities remain detached and distinct across exact versions and snapshots`, async () => {
    await usingFixture(createFixture, async ({ definitions, confirmed, schedules, messages }) => {
      const candidate = { ...metadata("Overlay_Process"), sourceOverlay: { ...overlayIdentity } };
      const first = await definitions.allocateNext(candidate, null, []);
      Object.assign(candidate.sourceOverlay, { id: "changed", sha256: "f".repeat(64) });
      Object.assign(first.sourceOverlay!, { id: "changed", sha256: "f".repeat(64) });
      const retained = await definitions.get({ processId: first.processId, version: first.version });
      assert.ok(retained !== null);
      assert.deepEqual(retained.sourceOverlay, overlayIdentity);
      const second = await definitions.allocateNext({ ...metadata(first.processId), sourceOverlay: { ...laterOverlayIdentity } }, null, []);
      assert.deepEqual((await definitions.listVersions(first.processId)).map(({ version, sourceOverlay }) => ({ version, sourceOverlay })), [
        { version: 1, sourceOverlay: overlayIdentity }, { version: 2, sourceOverlay: laterOverlayIdentity },
      ]);
      assert.deepEqual((await definitions.listLatest())[0]?.sourceOverlay, laterOverlayIdentity);
      const publication = { instance: { processInstanceId: "retained-overlay", definition: retained }, locator: "opaque" };
      await confirmed.confirm(publication);
      assert.deepEqual((await confirmed.get(publication.instance.processInstanceId))?.instance.definition.sourceOverlay, overlayIdentity);
      await assert.rejects(confirmed.confirm({ ...publication, instance: { ...publication.instance, definition: { ...retained, sourceOverlay: { ...laterOverlayIdentity } } } }), ConfirmedProcessInstanceIntegrityError);
      const scheduled = await definitions.allocateNext({ ...timerMetadata(), sourceOverlay: { ...overlayIdentity } }, null, []);
      const scheduleRecord = schedule(scheduled, "retained-overlay", 1);
      await schedules.reserve(scheduleRecord);
      assert.deepEqual((await schedules.get(scheduleRecord.reference))?.definition.sourceOverlay, overlayIdentity);
      const messaged = await definitions.allocateNext({ ...messageMetadata(), sourceOverlay: { ...laterOverlayIdentity } }, null, []);
      await messages.reserve(messagePublication(messaged, "retained-overlay", 1));
      assert.deepEqual((await messages.get("retained-overlay"))?.definition.sourceOverlay, laterOverlayIdentity);
      assert.equal(second.version, 2);
    });
  });

  test(`${label}: definitions preserve process-local versions and canonical catalogs`, async () => {
    await usingFixture(createFixture, async ({ definitions }) => {
      const candidate = metadata("Process_🚀");
      const first = await definitions.allocateNext(candidate, catalog(candidate), []);
      Object.assign(candidate.source, { id: "mutated" });
      const second = await definitions.allocateNext(metadata("Process_🚀"), null, []);
      await definitions.allocateNext(metadata("A"), null, []);
      await definitions.allocateNext(metadata("\ue000"), null, []);
      await definitions.allocateNext(metadata("NUL\u0000Process"), null, []);

      assert.equal(first.version, 1);
      assert.equal(first.source.id, "definition.bpmn");
      assert.equal(second.version, 2);
      assert.deepEqual(
        (await definitions.listVersions("Process_🚀")).map(({ version }) => version),
        [1, 2],
      );
      assert.deepEqual(
        (await definitions.listLatest()).map(({ processId }) => processId),
        ["A", "\ue000", "NUL\u0000Process", "Process_🚀"].sort(compareUnicodeScalars),
      );
      assert.equal(
        (await definitions.get({ processId: "NUL\u0000Process", version: 1 }))?.processId,
        "NUL\u0000Process",
      );
      assert.deepEqual(
        await definitions.getHumanTaskCatalog({ processId: "Process_🚀", version: 1 }),
        catalog(metadata("Process_🚀")),
      );
      assert.equal(
        await definitions.getHumanTaskCatalog({ processId: "Process_🚀", version: 2 }),
        null,
      );
      assert.equal(await definitions.get({ processId: "missing", version: 1 }), null);

      for (const [processId, mismatch] of [
        ["Catalog_Process_Mismatch", { processId: "other" }],
        ["Catalog_Profile_Mismatch", { semanticProfile: "other-profile" }],
        ["Catalog_Source_Mismatch", { sourceSha256: "f".repeat(64) }],
      ] as const) {
        const candidateMetadata = metadata(processId);
        await assert.rejects(
          definitions.allocateNext(
            candidateMetadata,
            { ...catalog(candidateMetadata), ...mismatch },
            [],
          ),
          /catalog identity does not match/u,
        );
        assert.deepEqual(await definitions.listVersions(processId), []);
      }
    });
  });

  test(`${label}: engine registrations keep the first answer, list pending versions in order and hide refused ones`, async () => {
    await usingFixture(createFixture, async ({ definitions }) => {
      for (const processId of ["B", "A", "A", "A"]) await definitions.allocateNext(metadata(processId), null, []);
      const pending = async (processId?: string) =>
        (await definitions.listPendingEngineRegistrations(processId)).map(({ processId: id, version }) => `${id}/${version}`);
      assert.deepEqual(await pending(), ["A/1", "A/2", "A/3", "B/1"]);
      assert.equal(await definitions.hasRegisteredVersion(), false);
      await definitions.recordEngineRegistration({ processId: "B", version: 1 }, { state: "refused", code: "deployment.messageStartName" });
      assert.equal(await definitions.hasRegisteredVersion(), false, "a refused version binds the store to no engine");
      await definitions.recordEngineRegistration({ processId: "A", version: 1 }, { state: "registered" });
      assert.equal(await definitions.hasRegisteredVersion(), true);
      await definitions.recordEngineRegistration({ processId: "A", version: 3 }, { state: "refused", code: "deployment.messageStartName" });
      await definitions.recordEngineRegistration({ processId: "A", version: 3 }, { state: "registered" });
      assert.deepEqual(await pending(), ["A/2"]);
      assert.deepEqual(await pending("A"), ["A/2"]);
      assert.deepEqual((await definitions.listVersions("A")).map(({ version }) => version), [1, 2]);
      assert.deepEqual((await definitions.listLatest()).map(({ processId, version }) => `${processId}/${version}`), ["A/2"]);
      // A refused version stays stored and readable; only the listings omit it.
      assert.equal((await definitions.get({ processId: "A", version: 3 }))?.version, 3);
      assert.equal((await definitions.allocateNext(metadata("A"), null, [])).version, 4);
    });
  });

  test(`${label}: a version keeps the number each engine registered it under, the newest one it told`, async () => {
    await usingFixture(createFixture, async ({ definitions }) => {
      for (const processId of ["B", "A", "A", "A"]) await definitions.allocateNext(metadata(processId), null, []);
      assert.equal(await definitions.versionOfDeployment("run-1", 0), null);
      const versionOf = async (engine: string, number: number) => {
        const version = await definitions.versionOfDeployment(engine, number);
        return version === null ? null : `${version.processId}/${version.version}`;
      };
      for (const deploymentId of [9, 0]) await definitions.recordDeployment("run-1", { processId: "A", version: 1 }, deploymentId);
      assert.deepEqual([await versionOf("run-1", 0), await versionOf("run-1", 9)], ["A/1", null]);
      await definitions.recordDeployment("run-1", { processId: "B", version: 1 }, 0);
      assert.equal(await versionOf("run-1", 0), "B/1", "given out again");
      await definitions.forgetDeployment("run-1", { processId: "B", version: 1 });
      assert.equal(await versionOf("run-1", 0), null);
      await definitions.recordDeployment("run-1", { processId: "A", version: 1 }, 0);
      assert.equal(await versionOf("run-2", 0), null, "another engine counts anew");
      await definitions.recordDeployment("run-2", { processId: "B", version: 1 }, 0);
      assert.deepEqual([await versionOf("run-1", 0), await versionOf("run-2", 0)], ["A/1", "B/1"]);
    });
  });

  test(`${label}: a stored version that the engine did not register is found by its file, one it may still answer for first`, async () => {
    await usingFixture(createFixture, async ({ definitions }) => {
      const stored = metadata("A");
      const found = async () => {
        const version = await definitions.unregisteredVersion("A", stored.source.sha256);
        return version === null ? null : [version.processId, version.version, version.registration];
      };
      assert.equal(await found(), null);
      for (const _ of [1, 2, 3]) await definitions.allocateNext(stored, null, []);
      await definitions.recordEngineRegistration({ processId: "A", version: 1 }, { state: "registered" });
      await definitions.recordEngineRegistration({ processId: "A", version: 3 }, { state: "refused", code: "x" });
      assert.deepEqual(await found(), ["A", 2, "pending"]);
      await definitions.recordEngineRegistration({ processId: "A", version: 2 }, { state: "registered" });
      assert.deepEqual(await found(), ["A", 3, "refused"]);
      assert.deepEqual([await definitions.unregisteredVersion("B", stored.source.sha256), await definitions.unregisteredVersion("A", "0".repeat(64))], [null, null]);
    });
  });

  test(`${label}: presentation is exact insert-or-compare storage`, async () => {
    await usingFixture(createFixture, async ({ presentations }) => {
      const exact = sidecar("<bpmndi:BPMNDiagram/>");
      assert.deepEqual(await presentations.insertOrCompare(exact), exact);
      assert.deepEqual(await presentations.insertOrCompare(structuredClone(exact)), exact);
      assert.deepEqual(await presentations.insertOrCompare({
        diagramInterchangeXml: exact.diagramInterchangeXml,
        provenance: {
          effectiveGeneratorSha256: exact.provenance.effectiveGeneratorSha256,
          generatorVersion: exact.provenance.generatorVersion,
          generatorId: exact.provenance.generatorId,
          kind: exact.provenance.kind,
        },
        presentationSha256: exact.presentationSha256,
        diagramInterchangeSha256: exact.diagramInterchangeSha256,
        sourceSha256: exact.sourceSha256,
        schemaEpoch: exact.schemaEpoch,
      }), exact);
      assert.deepEqual(await presentations.get({
        schemaEpoch: 1,
        sourceSha256,
        effectiveGeneratorSha256: "2".repeat(64),
      }), exact);
      await assert.rejects(
        presentations.insertOrCompare({ ...exact, presentationSha256: "4".repeat(64) }),
        DefinitionPresentationIntegrityError,
      );
      const changedXml = sidecar("<bpmndi:BPMNDiagram id=\"changed\"/>");
      await assert.rejects(
        presentations.insertOrCompare(changedXml),
        DefinitionPresentationIntegrityError,
      );
      assert.deepEqual(await presentations.get({
        schemaEpoch: 1,
        sourceSha256,
        effectiveGeneratorSha256: "2".repeat(64),
      }), exact);
    });
  });

  test(`${label}: confirmed registrations preserve intent, CAS, and subscriber isolation`, async () => {
    await usingFixture(createFixture, async ({ confirmed }) => {
      const publication = confirmedPublication();
      const exactStartCommand = '{"initialVariables":[]}';
      const callerStartCommandBytes = new TextEncoder().encode(exactStartCommand);
      const reservation = await confirmed.reserveDirect({
        ...publication,
        intent: { protocol: "direct-v1", intentSha256: "5".repeat(64) },
        startCommandBytes: callerStartCommandBytes,
      });
      assert.equal(reservation.inserted, true);
      callerStartCommandBytes.fill(0);
      reservation.record.startCommandBytes!.fill(0);
      assert.equal(
        new TextDecoder().decode(
          (await confirmed.get(publication.instance.processInstanceId))!.startCommandBytes!,
        ),
        exactStartCommand,
      );
      const winners = await Promise.all([
        confirmed.compareAndSetState(
          await judgedIn(ConfirmedProcessInstanceState.Reserved, confirmed.get(publication.instance.processInstanceId)),
          ConfirmedProcessInstanceState.Starting,
        ),
        confirmed.compareAndSetState(
          await judgedIn(ConfirmedProcessInstanceState.Reserved, confirmed.get(publication.instance.processInstanceId)),
          ConfirmedProcessInstanceState.Starting,
        ),
      ]);
      assert.equal(winners.filter((value) => value !== null).length, 1);
      const confirmedRecord = await confirmed.compareAndSetState(
        await judgedIn(ConfirmedProcessInstanceState.Starting, confirmed.get(publication.instance.processInstanceId)),
        ConfirmedProcessInstanceState.Confirmed,
      );
      assert.equal(confirmedRecord?.operatePending, true);
      assert.equal(confirmedRecord?.workPending, true);
      confirmedRecord!.startCommandBytes!.fill(0);
      assert.equal(
        new TextDecoder().decode(
          (await confirmed.get(publication.instance.processInstanceId))!.startCommandBytes!,
        ),
        exactStartCommand,
      );
      const afterOperate = await confirmed.acknowledge(
        await judgedIn("confirmed", confirmed.get(publication.instance.processInstanceId)),
        "operate",
      );
      assert.equal(afterOperate?.operatePending, false);
      assert.equal(afterOperate?.workPending, true);
      await assert.rejects(
        confirmed.reserveDirect({
          ...publication,
          intent: { protocol: "direct-v1", intentSha256: "6".repeat(64) },
          startCommandBytes: new TextEncoder().encode('{"initialVariables":[]}'),
        }),
        ConfirmedProcessInstanceIntegrityError,
      );
      await assert.rejects(
        confirmed.reserveDirect({
          ...publication,
          locator: "different-locator",
          intent: { protocol: "direct-v1", intentSha256: "5".repeat(64) },
          startCommandBytes: new TextEncoder().encode('{"initialVariables":[]}'),
        }),
        ConfirmedProcessInstanceIntegrityError,
      );
      await assert.rejects(
        confirmed.reserveDirect({
          ...publication,
          intent: { protocol: "direct-v1", intentSha256: "5".repeat(64) },
          startCommandBytes: new TextEncoder().encode(
            '{"initialVariables":[{"name":"changed","value":{"kind":"null"}}]}',
          ),
        }),
        ConfirmedProcessInstanceIntegrityError,
      );
      for (const processInstanceId of ["A", "\ue000", "😀"]) {
        await confirmed.confirm(confirmedPublication(processInstanceId));
      }
      assert.deepEqual(
        await confirmed.listForReconciliation((error) => { throw error; }),
        ["A", "confirmed-instance", "\ue000", "😀"],
      );
      assert.deepEqual(
        await confirmed.listConfirmed((error) => { throw error; }),
        ["A", "confirmed-instance", "\ue000", "😀"],
      );
      const fullyAcknowledged = await confirmed.acknowledge(
        await judgedIn("confirmed", confirmed.get(publication.instance.processInstanceId)),
        "work",
      );
      assert.equal(fullyAcknowledged?.operatePending, false);
      assert.equal(fullyAcknowledged?.workPending, false);
    });
  });

  test(`${label}: a start found in the engine is stored by its intent, and only the same start brings its command`, async () => {
    await usingFixture(createFixture, async ({ confirmed }) => {
      const publication = confirmedPublication();
      const id = publication.instance.processInstanceId;
      const intent = { protocol: "direct-v1", intentSha256: "5".repeat(64) };
      const other = { ...intent, intentSha256: "6".repeat(64) };
      const startCommandBytes = new TextEncoder().encode('{"initialVariables":[]}');
      const { inserted, record } = await confirmed.confirm(publication, intent);
      assert.deepEqual([inserted, record], [true, { ...publication, intent, startCommandBytes: null, state: "confirmed", operatePending: true, workPending: true }]);
      assert.deepEqual(await confirmed.confirm(publication, intent), { inserted: false, record });
      for (const wrong of [other, null]) await assert.rejects(confirmed.confirm(publication, wrong), ConfirmedProcessInstanceIntegrityError);
      await assert.rejects(confirmed.takeOver(record, { ...publication, intent: other, startCommandBytes }), ConfirmedProcessInstanceIntegrityError);
      const completed = await confirmed.takeOver(record, { ...publication, intent, startCommandBytes });
      assert.deepEqual(completed, { ...record, startCommandBytes });
      assert.equal(await confirmed.takeOver(record, { ...publication, intent, startCommandBytes }), null);
      await assert.rejects(confirmed.takeOver(completed!, { ...publication, intent, startCommandBytes }), ConfirmedProcessInstanceIntegrityError);

      const failed = confirmedPublication("failed");
      await confirmed.reserveDirect({ ...failed, intent: other, startCommandBytes });
      const refused = await confirmed.compareAndSetState(await judgedIn("reserved", confirmed.get("failed")), "integrityFailure");
      assert.deepEqual(await confirmed.takeOver(refused!, { ...failed, intent, startCommandBytes: null }), { ...record, ...failed });
      assert.equal((await confirmed.get(id))?.startCommandBytes?.byteLength, startCommandBytes.byteLength);
    });
  });

  test(`${label}: a start keeps its starter through every state and delivery, and a person, nobody and not known are told apart`, async () => {
    await usingFixture(createFixture, async ({ definitions, confirmed, messages }) => {
      const intent = { protocol: "direct-v1", intentSha256: "5".repeat(64) };
      const startCommandBytes = new TextEncoder().encode('{"initialVariables":[]}');
      const starter = { person: "anna 😀, clerk" };
      const byPerson = confirmedPublication("by a person");
      const asked = { ...byPerson, intent, startCommandBytes, starter };
      const { record } = await confirmed.reserveDirect(asked);
      assert.deepEqual(record, { ...asked, state: "reserved", operatePending: false, workPending: false });
      assert.deepEqual((await confirmed.reserveDirect({ ...asked, starter: { person: "carl" } })).record, record, "the first one stays");
      const starting = await confirmed.compareAndSetState(record, "starting");
      assert.equal(await confirmed.compareAndSetState({ ...starting!, starter: { person: "carl" } }, "confirmed"), null, "a row with another starter is another row");
      const done = await confirmed.compareAndSetState(starting!, "confirmed");
      assert.deepEqual((await confirmed.acknowledge(done!, "work"))?.starter, starter);

      for (const [id, known] of [["by nobody", { person: null }], ["not known", undefined]] as const) {
        const { record: kept } = await confirmed.confirm(confirmedPublication(id), null, known);
        assert.deepEqual([kept.starter, Object.hasOwn(kept, "starter")], [known, known !== undefined]);
        assert.deepEqual((await confirmed.confirm(confirmedPublication(id), null, { person: "carl" })).record, kept);
      }
      const reserved = { ...confirmedPublication("reserved"), intent, startCommandBytes, starter };
      const failed = await confirmed.compareAndSetState((await confirmed.reserveDirect(reserved)).record, "integrityFailure");
      const read = async () => [...await confirmed.startersOf(["reserved", "by nobody", "not known", "missing", "by a person"], (error) => { throw error; })].sort();
      assert.deepEqual(await read(), [["by a person", starter.person], ["by nobody", null]], "a start that failed began no instance");
      const taken = await confirmed.takeOver(failed!, { ...confirmedPublication("reserved"), intent, startCommandBytes: null, starter });
      assert.deepEqual(taken?.starter, starter, "the start that takes the place brings its starter");
      const { record: another } = await confirmed.reserveDirect({ ...reserved, ...confirmedPublication("another") });
      const wrong = await confirmed.compareAndSetState(another, "integrityFailure");
      const replaced = await confirmed.takeOver(wrong!, { ...confirmedPublication("another"), intent: { ...intent, intentSha256: "6".repeat(64) }, startCommandBytes });
      assert.deepEqual([replaced?.state, replaced?.starter], ["confirmed", undefined], "or brings none");
      assert.deepEqual(await confirmed.startersOf([], (error) => { throw error; }), new Map());

      const message = { ...messagePublication(await definitions.allocateNext(messageMetadata(), null, []), "publication-a", 1), startedBy: starter.person };
      const { record: published } = await messages.reserve(message);
      assert.deepEqual(published, { ...message, state: "reserved" });
      assert.equal(await messages.compareAndSet({ ...published, startedBy: "carl" }, "starting"), null);
      assert.equal((await messages.compareAndSet(published, "starting"))?.startedBy, starter.person);
    });
  });

  test(`${label}: an instance is recorded by its confirmed start or its accepted Message start, and an open one is told apart`, async () => {
    await usingFixture(createFixture, async ({ definitions, confirmed, schedules, messages }) => {
      await confirmed.confirm(confirmedPublication("confirmed 😀"));
      await confirmed.reserveDirect({
        ...confirmedPublication("reserved"), intent: { protocol: "direct-v1", intentSha256: "4".repeat(64) }, startCommandBytes: new TextEncoder().encode('{"initialVariables":[]}'),
      });
      const byMessage = messagePublication(await definitions.allocateNext(messageMetadata(), null, []), "publication-a", 1);
      await messages.reserve(byMessage);
      const timed = await definitions.allocateNext(timerMetadata(), null, []);
      await schedules.reserve({
        reference: { processId: timed.processId, version: timed.version, scheduleId: "timer" }, definition: timed, timerStart: timed.startCapabilities.timerStarts[0]!,
        dueAt: "2026-08-17T12:00:01.000Z", identity: { processInstanceId: "by schedule", hostScheduleId: "host" },
      });
      const known = ["confirmed 😀", "reserved", byMessage.identity.processInstanceId, "by schedule"];
      const read = async (asked: readonly string[] = known) => {
        const { recorded, open } = await confirmed.recordedInstances(asked);
        return [[...recorded].sort(), [...open].sort()];
      };
      const lasting = ["confirmed 😀"];
      const sentHere = [byMessage.identity.processInstanceId, "reserved"].sort();
      assert.deepEqual(await read(["nobody", ...known]), [lasting, sentHere]);
      assert.deepEqual(await read([]), [[], []]);

      // A failed start began no instance, whatever runs at its address.
      const direct = await confirmed.get("reserved");
      const publication = await messages.get("publication-a");
      assert.ok(direct !== null && publication !== null);
      const sent = [await confirmed.compareAndSetState(direct, "starting"), await messages.compareAndSet(publication, "starting")] as const;
      assert.ok(sent[0] !== null && sent[1] !== null);
      assert.deepEqual(await read(), [lasting, sentHere]);
      const unanswered = [await confirmed.compareAndSetState(sent[0], "indeterminate"), await messages.compareAndSet(sent[1], "indeterminate")] as const;
      assert.ok(unanswered[0] !== null && unanswered[1] !== null);
      assert.deepEqual(await read(), [lasting, sentHere]);
      await confirmed.compareAndSetState(unanswered[0], "addressTaken");
      await messages.compareAndSet(unanswered[1], "integrityFailure");
      assert.deepEqual(await read(), [lasting, []]);
      const failed = await messages.get("publication-a");
      assert.ok(failed !== null);
      await messages.compareAndSet(failed, "addressTaken");
      assert.deepEqual(await read(), [lasting, []]);
    });
  });

  test(`${label}: a planned start is no record of its date's instance in any state, since another firing may have begun that one`, async () => {
    await usingFixture(createFixture, async ({ definitions, confirmed, schedules }) => {
      const timed = await definitions.allocateNext(timerMetadata(), null, []);
      const states = Object.values(DefinitionScheduleState);
      const known: [string, unknown][] = [];
      for (const [index, state] of states.entries()) {
        const processInstanceId = `date of ${state}`;
        const { record } = await schedules.reserve({
          reference: { processId: timed.processId, version: timed.version, scheduleId: state }, definition: timed, timerStart: timed.startCapabilities.timerStarts[0]!,
          dueAt: new Date(Date.UTC(2026, 7, 17, 12, 0, index)).toISOString(), identity: { processInstanceId, hostScheduleId: `host of ${state}` },
        });
        known.push([processInstanceId, await broughtTo(schedules, record, state)]);
      }
      assert.deepEqual(known.map(([, state]) => state), states);
      const asked = known.map(([processInstanceId]) => processInstanceId);
      const { recorded, open } = await confirmed.recordedInstances(asked);
      assert.deepEqual([[...recorded], [...open]], [[], []]);
      await confirmed.confirm(confirmedPublication("date of started"));
      assert.deepEqual([...(await confirmed.recordedInstances(asked)).recorded], ["date of started"]);
    });
  });

  test(`${label}: Message Start preserves three private identities and closed CAS`, async () => {
    await usingFixture(createFixture, async ({ definitions, messages }) => {
      const definition = await definitions.allocateNext(messageMetadata(), null, []);
      const first = messagePublication(definition, "publication-a", 1);
      assert.equal((await messages.reserve(first)).inserted, true);
      const changedSameKey = messagePublication(definition, "publication-a", 9);
      assert.deepEqual(
        await messages.reserve(changedSameKey),
        { inserted: false, record: { ...first, state: MessageStartPublicationState.Reserved } },
      );
      for (const [suffix, collision] of [
        ["process", { processInstanceId: first.identity.processInstanceId }],
        ["command", { commandId: first.identity.commandId }],
        ["workflow", { workflowId: first.identity.workflowId }],
      ] as const) {
        const conflict = messagePublication(definition, `publication-${suffix}`, 2);
        Object.assign(conflict.identity, collision);
        await assert.rejects(
          messages.reserve(conflict),
          MessageStartPublicationIntegrityError,
        );
      }
      await assert.rejects(
        messages.compareAndSet(
          await judgedIn(MessageStartPublicationState.Reserved, messages.get(first.publicationId)),
          MessageStartPublicationState.Accepted,
        ),
        /illegal Message Start publication transition/u,
      );
      assert.equal(
        (await messages.get(first.publicationId))?.state,
        MessageStartPublicationState.Reserved,
      );
      const winners = await Promise.all([
        messages.compareAndSet(
          await judgedIn(MessageStartPublicationState.Reserved, messages.get(first.publicationId)),
          MessageStartPublicationState.Starting,
        ),
        messages.compareAndSet(
          await judgedIn(MessageStartPublicationState.Reserved, messages.get(first.publicationId)),
          MessageStartPublicationState.Starting,
        ),
      ]);
      assert.equal(winners.filter((value) => value !== null).length, 1);
      const accepted = await messages.compareAndSet(
        await judgedIn(MessageStartPublicationState.Starting, messages.get(first.publicationId)),
        MessageStartPublicationState.Accepted,
      );
      assert.equal(accepted?.state, MessageStartPublicationState.Accepted);
      await assert.rejects(
        messages.compareAndSet(
          await judgedIn(MessageStartPublicationState.Accepted, messages.get(first.publicationId)),
          MessageStartPublicationState.Starting,
        ),
        /illegal Message Start publication transition/u,
      );
      assert.equal(
        (await messages.get(first.publicationId))?.state,
        MessageStartPublicationState.Accepted,
      );
      assert.deepEqual(await messages.listForReconciliation((error) => { throw error; }), [first.publicationId]);
    });
  });

  test(`${label}: a Message Start whose Message its Event names without an Operation is stored so, and read so again`, async () => {
    await usingFixture(createFixture, async ({ definitions, messages }) => {
      const direct = { startEventId: "MessageStart", channel: { kind: "directMessage", messageId: "Order \u0000 😀" } } as const;
      const definition = await definitions.allocateNext({ ...messageMetadata(), startCapabilities: { messageStarts: [direct, messageStart()], timerStarts: [] } }, null, []);
      assert.deepEqual((await definitions.get(definition))?.startCapabilities.messageStarts, [direct, messageStart()]);
      const stored = { ...messagePublication(definition, "direct", 1), messageStart: direct, state: MessageStartPublicationState.Reserved };
      assert.deepEqual((await messages.reserve(stored)).record, stored);
      assert.deepEqual(await messages.get("direct"), stored);
      const held = { ...stored, identity: { ...stored.identity, commandId: "the one that holds the address" }, state: MessageStartPublicationState.Accepted };
      const undecided = await messages.compareAndSet(stored, MessageStartPublicationState.Starting);
      assert.deepEqual(await messages.takeOver(undecided!, held), held);
    });
  });

  test(`${label}: a Message Start keeps its business key exactly, and has none where it was given none`, async () => {
    await usingFixture(createFixture, async ({ definitions, messages }) => {
      const definition = await definitions.allocateNext(messageMetadata(), null, []);
      const named = { ...messagePublication(definition, "named", 1), businessKey: "\u0000 A 1 😀" };
      const without = messagePublication(definition, "without", 2);
      for (const record of [named, without]) {
        assert.deepEqual((await messages.reserve(record)).record, { ...record, state: MessageStartPublicationState.Reserved });
        assert.deepEqual(await messages.get(record.publicationId), { ...record, state: MessageStartPublicationState.Reserved });
      }
    });
  });
}

export async function usingFixture(
  createFixture: DefinitionsRepositoryContractFactory,
  run: (fixture: DefinitionsRepositoryContractFixture) => Promise<void>,
): Promise<void> {
  const fixture = await createFixture();
  try {
    await run(fixture);
  } finally {
    await fixture.dispose();
  }
}

export type RetainedOverlayRecoveryFixture = Readonly<{
  definitions: DefinitionRepository;
  confirmed: ConfirmedProcessInstanceRepository;
  artifacts: ExactArtifactStore;
  reopen: () => Promise<void>;
  recover: (host: DirectProcessInstanceHost, processInstanceId: string) => Promise<void>;
  removeArtifact: (sha256: string) => Promise<void>;
  corruptArtifact: (sha256: string, bytes: Uint8Array) => Promise<void>;
  dispose: () => Promise<void>;
}>;

export function registerRetainedOverlayRecoveryContract(
  label: string,
  createFixture: () => Promise<RetainedOverlayRecoveryFixture>,
): void {
  const intent = { protocol: "bpmn-direct-start-v1", intentSha256: "e".repeat(64) } as const;
  const command = '{"initialVariables":[{"name":"request","value":{"kind":"string","value":"retained request"}}]}';
  async function reserved(run: (value: Awaited<ReturnType<typeof reserve>>) => Promise<void>) {
    const fixture = await createFixture();
    try { await run(await reserve(fixture)); } finally { await fixture.dispose(); }
  }
  async function reserve(fixture: RetainedOverlayRecoveryFixture) {
    await fixture.artifacts.put({ sha256: sourceSha256, bytes: sourceBytes });
    await fixture.artifacts.put({ ...overlayIdentity, bytes: overlayBytes });
    await fixture.artifacts.put({ ...laterOverlayIdentity, bytes: laterOverlayBytes });
    for (const bytes of [decisionFileBytes, laterDecisionFileBytes]) await fixture.artifacts.put({ sha256: digest(bytes), bytes });
    const table = (bytes: Uint8Array) => [{ name: "rate.dmn", sha256: digest(bytes), byteLength: bytes.byteLength, decisions: ["rate"] }];
    const definition = await fixture.definitions.allocateNext({ ...metadata("Retained_Overlay"), sourceOverlay: { ...overlayIdentity } }, null, table(decisionFileBytes));
    const instance = { processInstanceId: "reserved-🚀\u0000", definition };
    await fixture.confirmed.reserveDirect({ instance, locator: "opaque", intent, startCommandBytes: new TextEncoder().encode(command) });
    await fixture.definitions.allocateNext({ ...metadata(definition.processId), sourceOverlay: { ...laterOverlayIdentity } }, null, table(laterDecisionFileBytes));
    await fixture.reopen();
    assert.deepEqual((await fixture.definitions.get(definition))?.sourceOverlay, overlayIdentity);
    assert.deepEqual((await fixture.definitions.listLatest())[0]?.sourceOverlay, laterOverlayIdentity);
    fixture.definitions.get = async () => { assert.fail("recovery must use its reserved snapshot"); };
    fixture.definitions.listLatest = async () => { assert.fail("recovery must never select latest"); };
    const calls: PreparedDefinitionVersionStartRequest[] = [];
    const descriptions: string[] = [];
    const starter: DefinitionVersionStarter = {
      prepareDefinitionVersion: async () => { assert.fail("recovery must not prepare again"); },
      startDefinitionVersion: async () => { assert.fail("recovery must not use an unbound start"); },
      readyDefinitionVersionStart: async (selected) => ({
        status: DefinitionStartReadinessStatus.Ready,
        send: async () => {
          calls.push(structuredClone(selected));
          return { status: DefinitionStartStatus.Started, processInstanceId: selected.processInstanceId, source: definition.source, definition: { processId: definition.processId, semanticProfile: definition.semanticProfile, sourceOverlay: selected.sourceOverlay === undefined || selected.sourceOverlay === null ? null : { id: selected.sourceOverlay.id, sha256: selected.sourceOverlay.sha256 } } };
        },
      }),
      describeDefinitionVersionStart: async (selected) => { descriptions.push(selected.processInstanceId); assert.deepEqual(selected.expectedIntent, intent); return { status: DefinitionStartDescriptionStatus.Matching }; },
    };
    const publication = new ConfirmedProcessInstancePublicationService({ reportFailure: () => undefined, repository: fixture.confirmed, operate: { recordConfirmedProcessInstance: async () => {} }, work: { recordConfirmedProcessInstance: async () => {} } });
    const service = new DefinitionStartService(starter, fixture.artifacts, fixture.definitions, () => { assert.fail("recovery must not allocate an instance"); }, publication);
    return { fixture, instance, calls, descriptions, host: service.directStartRecoveryHost() };
  }
  test(`${label}: restart dispatch reconstructs the reserved nonnull overlay and command despite a later same-ID version`, async () => {
    await reserved(async ({ fixture, instance, calls, descriptions, host }) => {
      await fixture.recover(host, instance.processInstanceId);
      assert.equal(calls.length, 1);
      assert.deepEqual(calls[0]?.bytes, sourceBytes);
      assert.deepEqual(calls[0]?.sourceOverlay, { ...overlayIdentity, bytes: overlayBytes });
      assert.deepEqual(calls[0]?.resources, [{ name: "rate.dmn", sha256: digest(decisionFileBytes), bytes: decisionFileBytes }]);
      assert.deepEqual(calls[0]?.initialVariables, JSON.parse(command).initialVariables);
      assert.deepEqual(calls[0]?.expectedIntent, intent);
      assert.deepEqual((await fixture.confirmed.get(instance.processInstanceId))?.instance, instance);
      assert.deepEqual(descriptions, []);
      await fixture.recover(host, instance.processInstanceId);
      assert.equal(calls.length, 1);
    });
  });
  for (const mutation of ["missing", "corrupt", "wrongDigest", "storeRejectsCorruption", "decision file missing", "decision file corrupt"] as const) {
    test(`${label}: reserved overlay ${mutation} refuses before SDK dispatch or describe`, async () => {
      await reserved(async ({ fixture, instance, calls, descriptions, host }) => {
        switch (mutation) {
          case "missing": await fixture.removeArtifact(overlayIdentity.sha256); break;
          case "corrupt": await fixture.corruptArtifact(overlayIdentity.sha256, new TextEncoder().encode("corrupt")); break;
          case "wrongDigest": await fixture.corruptArtifact(overlayIdentity.sha256, laterOverlayBytes); break;
          case "decision file missing": await fixture.removeArtifact(digest(decisionFileBytes)); break;
          case "decision file corrupt": await fixture.corruptArtifact(digest(decisionFileBytes), laterDecisionFileBytes); break;
          case "storeRejectsCorruption": fixture.artifacts.get = async () => { throw new ArtifactConflictError(overlayIdentity.sha256); }; break;
        }
        try { await fixture.recover(host, instance.processInstanceId); } catch (error) {
          if (!(error instanceof ConfirmedProcessInstanceIntegrityError)) throw error;
        }
        assert.deepEqual(calls, []);
        assert.deepEqual(descriptions, []);
        assert.equal((await fixture.confirmed.get(instance.processInstanceId))?.state, "integrityFailure");
      });
    });
  }
  test(`${label}: indeterminate nonnull-overlay recovery describes only when retained artifacts are unavailable`, async () => {
    await reserved(async ({ fixture, instance, calls, descriptions, host }) => {
      await fixture.confirmed.compareAndSetState(
        await judgedIn("reserved", fixture.confirmed.get(instance.processInstanceId)),
        "starting",
      );
      await fixture.confirmed.compareAndSetState(
        await judgedIn("starting", fixture.confirmed.get(instance.processInstanceId)),
        "indeterminate",
      );
      await fixture.removeArtifact(overlayIdentity.sha256);
      fixture.artifacts.get = async () => { assert.fail("already-dispatched recovery must not read artifacts"); };
      await fixture.recover(host, instance.processInstanceId);
      assert.deepEqual(calls, []);
      assert.deepEqual(descriptions, [instance.processInstanceId]);
      assert.equal((await fixture.confirmed.get(instance.processInstanceId))?.state, "confirmed");
      assert.deepEqual((await fixture.confirmed.get(instance.processInstanceId))?.instance, instance);
    });
  });
}

/** Takes a reserved planned start to `state` by the steps that lead there, and answers the state that is stored then. */
async function broughtTo(schedules: DefinitionScheduleRepository, reserved: DefinitionScheduleRecord, state: DefinitionScheduleState): Promise<DefinitionScheduleState | undefined> {
  const { reference } = reserved;
  const { Creating, CreatingHost, Scheduled, Cancelling, Cancelled, Started } = DefinitionScheduleState;
  if (state === Cancelled) await schedules.requestCancellation(reference);
  else if (state !== Creating) {
    const hosted = await schedules.compareAndSet(reserved, { state: CreatingHost });
    const scheduled = state === CreatingHost ? null : await schedules.compareAndSet(hosted!, { state: Scheduled });
    if (state === Cancelling) await schedules.requestCancellation(reference);
    else if (scheduled !== null && state !== Scheduled) {
      await schedules.compareAndSet(scheduled, { state, processLocator: state === Started ? "locator" : null, refusalCode: state === DefinitionScheduleState.Refused ? "code" : null });
    }
  }
  return (await schedules.get(reference))?.state;
}

function metadata(processId: string): NewDefinitionMetadata {
  return {
    processId,
    source: {
      kind: "bpmnSource",
      id: "definition.bpmn",
      sha256: sourceSha256,
      byteLength: sourceBytes.byteLength,
      declaredEncoding: null,
      decodedAs: "UTF-8",
    },
    semanticProfile: "profile-v1",
    startCapabilities: { messageStarts: [], timerStarts: [] },
    sourceOverlay: null,
  };
}

export function timerMetadata(durationMs: number | null = 1_000): NewDefinitionMetadata {
  return {
    ...metadata("Timer_Process"),
    startCapabilities: {
      messageStarts: [],
      timerStarts: [{ startEventId: "TimerStart", durationMs }],
    },
  };
}

export function messageMetadata(): NewDefinitionMetadata {
  return {
    ...metadata("Message_Process"),
    startCapabilities: { messageStarts: [messageStart()], timerStarts: [] },
  };
}

export function catalog(metadataValue: NewDefinitionMetadata): HumanTaskCatalogV1 {
  return {
    schemaVersion: "bpmn-lean-human-task-catalog/v1",
    processId: metadataValue.processId,
    semanticProfile: metadataValue.semanticProfile,
    sourceSha256: metadataValue.source.sha256,
    tasks: [{
      elementId: "Review",
      description: "Review the request.",
      worklistPriority: 50,
      form: {
        schemaVersion: "bpmn-lean-structured-form/v1",
        fields: [{
          kind: "boolean",
          key: "approved",
          label: "Approved",
          helpText: null,
          defaultValue: null,
          visibleForActions: "all",
          requiredForActions: ["complete"],
        }],
        actions: [{
          id: "complete",
          label: "Complete",
          intent: "primary",
          resolutionValue: "completed",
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
}

export function sidecar(diagramInterchangeXml: string) {
  return {
    schemaEpoch: 1 as const,
    sourceSha256,
    diagramInterchangeSha256: createHash("sha256")
      .update(diagramInterchangeXml, "utf8")
      .digest("hex"),
    presentationSha256: "3".repeat(64),
    provenance: {
      kind: "generated" as const,
      generatorId: "bpmn-auto-layout" as const,
      generatorVersion: "1.3.0" as const,
      effectiveGeneratorSha256: "2".repeat(64),
    },
    diagramInterchangeXml,
  };
}

export function confirmedPublication(processInstanceId: string = "confirmed-instance") {
  const definition = { ...metadata("Confirmed_Process"), version: 1 };
  return {
    instance: { processInstanceId, definition },
    locator: "private-work-locator",
  };
}

export function schedule(
  definition: DefinitionMetadata,
  scheduleId: string,
  identity: number,
  dueAt: string = "2026-08-11T12:00:01.000Z",
) {
  const timerStart = definition.startCapabilities.timerStarts[0];
  assert.ok(timerStart !== undefined);
  return {
    reference: { processId: definition.processId, version: definition.version, scheduleId },
    definition,
    timerStart: { ...timerStart },
    dueAt,
    identity: {
      processInstanceId: `schedule-instance-${identity}`,
      hostScheduleId: `host-schedule-${identity}`,
    },
  };
}

export function scheduleReference(definition: DefinitionMetadata, scheduleId: string) {
  return {
    processId: definition.processId,
    version: definition.version,
    scheduleId,
  };
}

function messageStart() {
  return {
    startEventId: "MessageStart",
    channel: {
      kind: "operationMessage" as const,
      interfaceId: "Orders",
      interfaceOperationId: "SubmitOrder",
      messageId: "OrderSubmitted",
    },
  };
}

export function messagePublication(
  definition: DefinitionMetadata,
  publicationId: string,
  identity: number,
) {
  return {
    publicationId,
    definition,
    messageStart: messageStart(),
    identity: {
      processInstanceId: `message-instance-${identity}`,
      commandId: `message-command-${identity}`,
      workflowId: `message-workflow-${identity}`,
    },
    intent: {
      protocol: "message-start-v1",
      intentSha256: identity.toString().repeat(64),
    },
  };
}

function compareUnicodeScalars(left: string, right: string): number {
  const leftPoints = [...left].map((value) => value.codePointAt(0) ?? 0);
  const rightPoints = [...right].map((value) => value.codePointAt(0) ?? 0);
  for (let index = 0; index < Math.min(leftPoints.length, rightPoints.length); index += 1) {
    const difference = (leftPoints[index] ?? 0) - (rightPoints[index] ?? 0);
    if (difference !== 0) return difference;
  }
  return leftPoints.length - rightPoints.length;
}
