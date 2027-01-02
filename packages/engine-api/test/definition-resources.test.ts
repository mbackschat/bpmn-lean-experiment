/**
 * A definition deployed with its DMN files: a file as a modeller saves it runs through the public API, a version keeps the
 * tables it was deployed with, every operation of a stored version takes them, and a refusal says where in which file.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  EngineDefinitionCompilationStatus,
  EngineDefinitionMessageStartStatus,
  EngineDefinitionStartStatus,
  EngineDeploymentStatus,
  EngineOpenWorkStatus,
  EnginePublicationStatus,
  EngineTimerStartOccurrencesStatus,
  compileBpmnDefinition,
  compileDefinitionForDeployment,
  completeWork,
  engineDefinitionMessageStartWorkflowId,
  engineDeploymentIds,
  engineProcessLocatorForCanonicalProcess,
  engineDeployedVersion,
  engineRecordedVersion,
  listEngineTimerStartOccurrences,
  observeEngineProcessExecution,
  observeOpenWork,
  prepareBpmnDefinitionMessageStart,
  prepareBpmnDefinitionVersionStart,
  readyBpmnDefinitionMessageStart,
  registerEngineDeployment,
  startBpmnDefinitionVersion,
  type EngineDiagnostic,
  type EngineResourceSelection,
} from "@bpmn-lean/engine-api";

import { changedTableJourney } from "./decision-journey.ts";
import { cibProfile, deployed, limits, scenarioBytes, sha256, testHost, testPopulation, type TestHost } from "./support.ts";

const profile = await cibProfile();
const directory = "open-rows/decision-files";
const encoded = (text: string): Uint8Array => new TextEncoder().encode(text);

async function file(name: string, bytes: Uint8Array | string): Promise<EngineResourceSelection> {
  const content = typeof bytes === "string" ? encoded(bytes) : bytes;
  return { name, bytes: content, sha256: await sha256(content) };
}
const scenarioFile = async (name: string): Promise<EngineResourceSelection> => file(name, await scenarioBytes(`${directory}/${name}`));

/** The stored `version` of a process deployed with `resources`, as a request of any operation. */
async function stored(host: TestHost, bytes: Uint8Array, expectedProcessId: string, resources: readonly EngineResourceSelection[], version = 1) {
  return { host, bytes, sourceId: "bonus", expectedSha256: await sha256(bytes), profile, expectedProcessId, version, resources, limits };
}

const locatorOf = (instance: string) => engineProcessLocatorForCanonicalProcess(testPopulation, instance);

async function start(request: Awaited<ReturnType<typeof stored>>, processInstanceId: string, customerClass: string) {
  return startBpmnDefinitionVersion({ ...request, processInstanceId,
    initialVariables: [{ name: "customerClass", value: { kind: "string", value: customerClass } }] });
}

/** Completes the one open User Task of `instance`, which must be `elementId`. */
async function complete(host: TestHost, instance: string, elementId: string): Promise<void> {
  const work = await observeOpenWork({ host, locator: locatorOf(instance), hostingProcessInstanceId: instance });
  assert.deepEqual(work.status === EngineOpenWorkStatus.Open && work.openUserTasks.map((task) => task.id.elementId), [elementId]);
  const result = await completeWork({ host, locator: locatorOf(instance), hostingProcessInstanceId: instance,
    completion: { commandId: `${instance}-${elementId}`, taskId: { processInstanceId: instance, elementId, activation: 1 }, values: [] } }, Infinity);
  assert.equal(result.kind === "semantic" ? result.outcome : result.kind, "committed");
}

/** The `bonus` a decision wrote in `instance` of the version `request` names. */
async function bonusOf(request: Awaited<ReturnType<typeof stored>>, instance: string): Promise<unknown> {
  const page = await observeEngineProcessExecution({ host: request.host, locator: locatorOf(instance), processInstanceId: instance, afterRevision: 0,
    definition: { ref: { definitionKey: request.expectedProcessId, version: request.version, sha256: request.expectedSha256 }, profile: profile.id, sourceOverlay: null } });
  if (page.status !== EnginePublicationStatus.Available || page.current === null) throw new Error("no committed state");
  const bonus = page.current.state.variables.find(({ name }) => name === "bonus")?.value;
  return bonus?.kind === "integer" ? bonus.value : bonus;
}

test("a process deploys with a file as the modeller saves it, and its decision task runs", async () => {
  const host = testHost();
  const bytes = await scenarioBytes(`${directory}/bonus.bpmn`);
  const saved = await scenarioFile("as-the-editor-saves-it.dmn");
  const compiled = await compileDefinitionForDeployment({ host, bytes, sourceId: "bonus", profile, resources: [saved], limits });
  assert.equal(compiled.status, EngineDefinitionCompilationStatus.Accepted, JSON.stringify(compiled));
  if (compiled.status !== EngineDefinitionCompilationStatus.Accepted) return;
  assert.deepEqual(compiled.resources, [{ name: saved.name, sha256: saved.sha256, decisions: ["customerBonus"] }]);
  const request = await deployed(await stored(host, bytes, "Process_Bonus", [saved]));
  for (const [instance, customerClass, bonus] of [["gold", "gold", 5], ["other", "silver", 1]] as const) {
    assert.equal((await start(request, instance, customerClass)).status, EngineDefinitionStartStatus.Started);
    assert.equal(await bonusOf(request, instance), bonus);
    await complete(host, instance, "UserTask_Confirm");
    assert.equal((await observeOpenWork({ host, locator: locatorOf(instance), hostingProcessInstanceId: instance })).status, EngineOpenWorkStatus.Closed);
  }
});

test("an instance keeps the table of its version when the next version brings another", async () => {
  assert.deepEqual(await changedTableJourney(testHost(), profile, "memory"), { earlier: [5, 5], later: [7] });
});

test("a version registered with one table is refused with another, and starts with neither another nor none", async () => {
  const host = testHost();
  const bytes = await scenarioBytes(`${directory}/bonus-later.bpmn`);
  const first = await stored(host, bytes, "Process_BonusLater", [await scenarioFile("first-table.dmn")]);
  const registered = await registerEngineDeployment(first);
  assert.equal(registered.status, EngineDeploymentStatus.Registered);
  assert.deepEqual(await registerEngineDeployment(first), registered);
  const changed = { ...first, resources: [await scenarioFile("second-table.dmn")] };
  const refused = await registerEngineDeployment(changed);
  assert.equal(refused.status, EngineDeploymentStatus.IntegrityFailure);
  assert.deepEqual("failure" in refused && [refused.failure.code, /other DMN files/u.test(refused.failure.evidence)], ["definitionDecisionFilesDrift", true]);
  const other = await start(changed, "changed", "gold");
  assert.equal(other.status === EngineDefinitionStartStatus.Rejected && other.failure.code, "host.deployment.programChanged");
  const { resources: _, ...forgotten } = first;
  const none = await startBpmnDefinitionVersion({ ...forgotten, processInstanceId: "forgotten", initialVariables: [] });
  assert.equal(none.status, EngineDefinitionStartStatus.IntegrityFailure);
  assert.match("failure" in none ? none.failure.evidence : "", /work\.rule\.decisionMissing/u);
  assert.equal((await start(first, "right", "gold")).status, EngineDefinitionStartStatus.Started);
});

test("a start with other files is refused although the registration cannot be read: it names no reason, and a repeated registration is not answered", async () => {
  const host = testHost();
  const first = await stored(host, await scenarioBytes(`${directory}/bonus-later.bpmn`), "Process_BonusLater", [await scenarioFile("first-table.dmn")]);
  assert.equal((await registerEngineDeployment(first)).status, EngineDeploymentStatus.Registered);
  const answering = (registered: () => Promise<null>) => new Proxy(host.population, { get: (population, name) => {
    if (name === "registered") return registered;
    const member: unknown = Reflect.get(population, name);
    return typeof member === "function" ? member.bind(population) as unknown : member;
  } });
  const lost = new Error("server unreachable");
  const resources = [await scenarioFile("second-table.dmn")];
  // A server that does not answer is a failure to report; a registration that Temporal holds no more is none.
  for (const [registered, reported] of [[() => Promise.reject(lost), [lost]], [() => Promise.resolve(null), []]] as const) {
    const told: unknown[] = [];
    const reportFailure = (error: unknown) => { told.push(error); };
    const refused = await start({ ...first, host: { ...host, population: answering(registered), reportFailure }, resources }, "changed", "gold");
    assert.equal(refused.status === EngineDefinitionStartStatus.Rejected && refused.failure.code, "host.deployment.programChanged");
    const said = "failure" in refused ? refused.failure.evidence : "";
    assert.match(said, /Why cannot be told, because the registered program cannot be read\./u);
    assert.doesNotMatch(said, /now compiles|other DMN files/u);
    assert.deepEqual(told, reported);
  }
  await assert.rejects(registerEngineDeployment({ ...first, host: { ...host, population: answering(() => Promise.reject(lost)) }, resources }), /server unreachable/u);
});

test("a registered version answers a sending without its files, or with broken or other ones, as an integrity failure", async () => {
  const host = testHost();
  const bytes = ruleProcess(["d"]);
  const table = await file("t.dmn", dmn(decision({})));
  const first = await stored(host, bytes, "P", [table]);
  const registered = await registerEngineDeployment(first);
  assert.equal(registered.status, EngineDeploymentStatus.Registered);
  const unused = async (at: number) => file(`u${String(at)}.dmn`, dmn(decision({ id: `u${String(at)}` }), `U${String(at)}`));
  for (const [sent, resources] of [
    ["none", []],
    ["a table with a refused cell", [await file("t.dmn", dmn(decision({ rules: [["-", ""]] })))]],
    ["a file that is no XML", [await file("t.dmn", "no XML")]],
    ["a file named t.TXT", [await file("t.TXT", dmn(decision({ rules: [["-", "2"]] })))]],
    ["17 files", [table, ...await Promise.all(Array.from({ length: 16 }, (_, at) => unused(at)))]],
    ["a sound other table", [await file("t.dmn", dmn(decision({ rules: [["-", "2"]] })))]],
    ["the same and an unused one", [table, await unused(0)]],
  ] as const) {
    const answer = await registerEngineDeployment({ ...first, resources });
    assert.equal(answer.status, EngineDeploymentStatus.IntegrityFailure, sent);
    assert.match("failure" in answer ? answer.failure.evidence : "", /^The version is registered with other DMN files than the ones sent/u, sent);
  }
  assert.deepEqual(await registerEngineDeployment({ ...first, resources: [{ ...table, name: "renamed.dmn" }] }), registered);
  // The files are the version's, so its record answers for an engine that no longer takes one of them by its name.
  assert.deepEqual(await registerEngineDeployment({ ...first, resources: [{ ...table, name: "t.TXT" }] }), registered);
  const unregistered = await registerEngineDeployment({ ...first, version: 2, resources: [] });
  assert.equal(unregistered.status, EngineDeploymentStatus.Unproducible, "a version without a record is told why it does not compile");
});

/** A process whose start event holds `trigger` and whose decision tasks name `decisions`. */
const ruleProcess = (decisions: readonly string[], trigger = "", root = "", id = "P") => encoded(`<?xml version="1.0" encoding="UTF-8"?>
<definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="D" targetNamespace="urn:t">${root}
<process id="${id}" isExecutable="true"><startEvent id="S">${trigger}</startEvent>
${decisions.map((decision, at) => `<businessRuleTask id="R${at}" camunda:decisionRef="${decision}" camunda:mapDecisionResult="singleEntry" camunda:resultVariable="r${at}"/>`).join("")}
<endEvent id="E"/>${["S", ...decisions.map((_, at) => `R${at}`), "E"].slice(1).map((target, at) =>
    `<sequenceFlow id="F${at}" sourceRef="${at === 0 ? "S" : `R${at - 1}`}" targetRef="${target}"/>`).join("")}</process></definitions>`);

type Table = Readonly<{ id?: string; rules?: readonly (readonly [input: string, output: string])[]; type?: string; attributes?: string; logic?: string }>;
const decision = ({ id = "d", rules = [["-", "1"]], type = "integer", attributes = "", logic }: Table) => `<decision id="${id}" name="${id}"${attributes}>${logic ?? `<decisionTable id="T_${id}" hitPolicy="FIRST">
<input id="I_${id}"><inputExpression id="X_${id}" typeRef="${type}"><text>score</text></inputExpression></input><output id="O_${id}" name="o" typeRef="integer"/>
${rules.map(([input, output], at) => `<rule id="Rule_${id}_${at}"><inputEntry id="IE_${id}_${at}"><text>${input}</text></inputEntry><outputEntry id="OE_${id}_${at}"><text>${output}</text></outputEntry></rule>`).join("")}</decisionTable>`}</decision>`;
const dmn = (decisions: string, id = "Defs", namespace = "https://www.omg.org/spec/DMN/20191111/MODEL/") =>
  `<?xml version="1.0" encoding="UTF-8"?><definitions xmlns="${namespace}" xmlns:camunda="http://camunda.org/schema/1.0/dmn" id="${id}" name="N" namespace="urn:t">${decisions}</definitions>`;

/** What a process whose tasks name `decisions` is refused with, each as code, element and the text after the common beginning. */
async function refusals(resources: readonly EngineResourceSelection[], decisions: readonly string[] = ["d"], processId = "P", maxBytes: number = limits.maxBytes) {
  const result = await compileBpmnDefinition({ bytes: ruleProcess(decisions, "", "", processId), sourceId: "s", profile, resources, limits: { ...limits, maxBytes } });
  assert.equal(result.status, EngineDefinitionCompilationStatus.Rejected, JSON.stringify(result).slice(0, 300));
  const diagnostics: readonly EngineDiagnostic[] = result.status === EngineDefinitionCompilationStatus.Rejected ? result.diagnostics : [];
  return diagnostics.map(({ code, element, evidence }) => `${code}|${element ?? ""} ${evidence.replace(`Kernel admission refused the definition: ${code}; `, "")}`);
}

test("the order in which a caller names the files changes neither the program nor the answer", async () => {
  const host = testHost();
  const bytes = ruleProcess(["a", "b"]);
  const [a, b] = [await file("a.dmn", dmn(decision({ id: "a" }), "A")), await file("b.dmn11.xml", dmn(decision({ id: "b" }), "B"))];
  const intents = [];
  for (const resources of [[a, b], [b, a]]) {
    const request = await deployed(await stored(host, bytes, "P", resources));
    const prepared = await prepareBpmnDefinitionVersionStart({ ...request, processInstanceId: "i", initialVariables: [] });
    intents.push(prepared.status === EngineDefinitionStartStatus.Admitted && prepared.intent.intentSha256);
    const compiled = await compileBpmnDefinition(request);
    assert.deepEqual(compiled.status === EngineDefinitionCompilationStatus.Accepted && compiled.resources.map(({ name }) => name), ["a.dmn", "b.dmn11.xml"]);
  }
  assert.equal(typeof intents[0], "string");
  assert.equal(intents[0], intents[1]);
});

test("the names of the files have no part in the version: two files that swap them register and start as before", async () => {
  const host = testHost();
  const [a, b] = [dmn(decision({ id: "a" }), "A"), dmn(decision({ id: "b" }), "B")];
  const first = await stored(host, ruleProcess(["a", "b"]), "P", [await file("1.dmn", a), await file("2.dmn", b)]);
  const registered = await registerEngineDeployment(first);
  assert.equal(registered.status, EngineDeploymentStatus.Registered);
  const swapped = { ...first, resources: [await file("1.dmn", b), await file("2.dmn", a)] };
  assert.deepEqual(await registerEngineDeployment(swapped), registered);
  assert.equal((await start(swapped, "swapped", "gold")).status, EngineDefinitionStartStatus.Started);
  // The answers name the files in the order of their names, whatever order their digests give the program.
  for (const [one, two] of [[a, b], [b, a]] as const) {
    const wrong = (text: string) => text.replace("<text>1</text>", "<text></text>");
    assert.deepEqual((await refusals([await file("2.dmn", wrong(two)), await file("1.dmn", wrong(one))], ["a", "b"])).map((text) => text.split(":")[0]),
      ["decision.blankOutput| 1.dmn", "decision.blankOutput| 2.dmn"]);
    const compiled = await compileBpmnDefinition({ ...first, resources: [await file("2.dmn", two), await file("1.dmn", one)] });
    assert.deepEqual(compiled.status === EngineDefinitionCompilationStatus.Accepted && compiled.resources.map(({ name }) => name), ["1.dmn", "2.dmn"]);
  }
  // Two files with the same bytes have no order of their own, and need none: their decisions are there twice.
  assert.deepEqual((await refusals([await file("2.dmn", a), await file("1.dmn", a)], ["a"]))[0], `decision.duplicateId| 1.dmn: decision "a" is there twice, also in 2.dmn.`);
});

test("a start with other files than the version's is told so, and not that the engine changed", async () => {
  const host = testHost();
  const table = await file("t.dmn", dmn(decision({})));
  const request = await deployed(await stored(host, ruleProcess(["d"]), "P", [table]));
  const other = [await file("t.dmn", dmn(decision({ rules: [["-", "2"]] })))];
  const refused = await start({ ...request, resources: other }, "other", "gold");
  assert.equal(refused.status, EngineDefinitionStartStatus.Rejected);
  if (!("failure" in refused)) return;
  assert.equal(refused.failure.code, "host.deployment.programChanged");
  assert.match(refused.failure.evidence, /^The version is registered with other DMN files than the ones sent/u);
  // A Message start is prepared without the registration, so only its dispatch finds the other files.
  const bytes = ruleProcess(["d"], `<messageEventDefinition id="MD" messageRef="M"/>`, `<message id="M" name="order"/>`, "ByMessage");
  const byMessage = { ...await deployed(await stored(host, bytes, "ByMessage", [table])), resources: other };
  const compiled = await compileBpmnDefinition(byMessage);
  if (compiled.status !== EngineDefinitionCompilationStatus.Accepted) throw new Error(JSON.stringify(compiled));
  const [offered] = compiled.capabilities.starts;
  if (offered?.trigger.kind !== "message") throw new Error("no Message start");
  const sending = { ...byMessage, expectedByteLength: bytes.byteLength, expectedStarts: compiled.capabilities.starts, processInstanceId: "m", commandId: "c",
    messageStart: { startEventId: "S", channel: offered.trigger.channel }, workflowId: engineDefinitionMessageStartWorkflowId(testPopulation, "m") };
  const prepared = await prepareBpmnDefinitionMessageStart(sending);
  if (prepared.status !== EngineDefinitionMessageStartStatus.Admitted) throw new Error(JSON.stringify(prepared));
  const ready = await readyBpmnDefinitionMessageStart({ ...sending, expectedIntent: prepared.intent });
  assert.deepEqual("failure" in ready && ready.failure, refused.failure);
});

test("a file is refused by its name, by its number, by its size with the source and by its digest", async () => {
  const good = dmn(decision({}));
  for (const name of ["rules.DMN", "rules.xml", "other.bpmn", "dmn", "rules.dmn.txt"]) {
    const [refusal] = await refusals([await file(name, good)]);
    assert.ok(refusal?.startsWith(`source.resourceKind| ${name}: `), refusal);
  }
  const longest = `${"n".repeat(251)}.dmn`;
  const named = await compileBpmnDefinition({ bytes: ruleProcess(["d"]), sourceId: "s", profile, resources: [await file(longest, good)], limits });
  assert.equal(named.status, EngineDefinitionCompilationStatus.Accepted);
  assert.match((await refusals([await file(`n${longest}`, good)]))[0]!, /^source\.resourceName\| n+\.\.\.n+\.dmn: the name has 256 characters, more than the 255 allowed\.$/u);
  for (const character of ["\n", "\u0000", "\u007f", "\u2028"]) {
    assert.deepEqual(await refusals([await file(`a${character}b.dmn`, good)]), ["source.resourceName| a\ufffdb.dmn: the name holds a control character or a line break."]);
  }
  assert.match((await refusals([await file("a.dmn", good), await file("a.dmn", dmn(decision({ id: "e" }), "E"))]))[0]!, /^source\.duplicateResourceName\| a\.dmn: /u);
  const seventeen = await Promise.all(Array.from({ length: 17 }, (_, at) => file(`${String(at)}.dmn`, dmn(decision({ id: `d${String(at)}` }), `D${String(at)}`))));
  assert.match((await refusals(seventeen))[0]!, /^source\.tooLarge\| 17 DMN files, more than the 16 /u);
  const together = ruleProcess(["d"]).byteLength + encoded(good).byteLength;
  assert.match((await refusals([await file("a.dmn", good)], ["d"], "P", together - 1))[0]!, new RegExp(`^source\\.tooLarge\\| .* ${String(together)} bytes together`, "u"));
  const fits = await compileBpmnDefinition({ bytes: ruleProcess(["d"]), sourceId: "s", profile, resources: [await file("a.dmn", good)], limits: { ...limits, maxBytes: together } });
  assert.equal(fits.status, EngineDefinitionCompilationStatus.Accepted);
  const damaged = { ...await file("a.dmn", good), bytes: encoded(good.replace("score", "scare")) };
  assert.match((await refusals([damaged]))[0]!, /^source\.identityMismatch\| a\.dmn: /u);
  const answer = await registerEngineDeployment(await stored(testHost(), ruleProcess(["d"]), "P", [damaged]));
  assert.equal(answer.status, EngineDeploymentStatus.IntegrityFailure);
  assert.match("failure" in answer ? answer.failure.evidence : "", /DMN file a\.dmn/u);
});

test("a refused table names every wrong cell with its file, decision, rule and column", async () => {
  const sound = await file("sound.dmn", dmn(decision({ id: "e" }), "E"));
  const wrong = await file("grading.dmn", dmn(decision({ rules: [["-", "1"], ["score + 1", "2"], ["3", ""], ["now()", "1.5"]] }) + decision({ id: "f", rules: [["-", "x + y"]] })));
  assert.deepEqual(await refusals([wrong, sound]), [
    `decision.feel| grading.dmn: decision "d": rule 2 (Rule_d_1), input 1.`,
    `decision.blankOutput| grading.dmn: decision "d": rule 3 (Rule_d_2), output 1.`,
    `decision.feel| grading.dmn: decision "d": rule 4 (Rule_d_3), input 1.`,
    `decision.number| grading.dmn: decision "d": rule 4 (Rule_d_3), output 1.`,
    `decision.feel| grading.dmn: decision "f": rule 1 (Rule_f_0), output 1.`,
  ]);
});

test("an output without a name is refused only where the task's variable would hold it under one, and the refusal says what helps", async () => {
  const resources = [await file("t.dmn", dmn(decision({}).replace(` name="o"`, "")))];
  const compiled = async (mapping: string) => compileBpmnDefinition({
    bytes: encoded(new TextDecoder().decode(ruleProcess(["d"])).replace(` camunda:mapDecisionResult="singleEntry"`, mapping)), sourceId: "s", profile, resources, limits });
  for (const mapping of ["singleEntry", "collectEntries"]) {
    assert.equal((await compiled(` camunda:mapDecisionResult="${mapping}"`)).status, EngineDefinitionCompilationStatus.Accepted, mapping);
  }
  for (const mapping of ["", ` camunda:mapDecisionResult="singleResult"`]) {
    const result = await compiled(mapping);
    assert.deepEqual(result.status === EngineDefinitionCompilationStatus.Rejected && result.diagnostics, [{ code: "work.rule.outputName", element: "R0",
      evidence: "Kernel admission refused the definition: work.rule.outputName; the decision's only output has no name, and the variable would hold it under one; "
        + "give the output a name, or store the result as singleEntry or collectEntries." }]);
  }
});

test("a refusal lists 100 places at most, says that there are more, and shortens long names", async () => {
  const complete = async (resources: readonly EngineResourceSelection[]) => {
    const result = await compileBpmnDefinition({ bytes: ruleProcess(["d"]), sourceId: "s", profile, resources, limits });
    if (result.status !== EngineDefinitionCompilationStatus.Rejected) throw new Error("not refused");
    const named = result.diagnostics.filter(({ element }) => element === null);
    return { count: named.length, complete: result.complete, longest: Math.max(...named.map(({ evidence }) => evidence.length)), last: named.at(-1)!.evidence };
  };
  const long = (from: string) => `${from}${"x".repeat(8_000)}`;
  const columns = Array.from({ length: 400 }, (_, at) => `<output id="C${String(at)}" name="c${String(at)}" typeRef="integer"/>`).join("");
  const short = (rules: number, id: string) => dmn(decision({ rules: Array.from({ length: rules }, () => ["-", "1"] as const) }).replace(/<output .*?\/>/u, columns)
    .replace(`<decision id="d"`, `<decision id="${id}"`));
  const wide = await complete([await file(`${"n".repeat(200)}.dmn`, short(400, long("d")))]);
  assert.deepEqual([wide.count, wide.complete], [100, false]);
  assert.ok(wide.longest < 500, String(wide.longest));
  assert.match(wide.last, /, 1 of 400 outputs\.$/u);
  const wrong = (count: number) => dmn(decision({ rules: Array.from({ length: count }, () => ["-", ""] as const) }));
  assert.deepEqual(await complete([await file("t.dmn", wrong(100))]).then(({ count, complete: all }) => [count, all]), [100, true]);
  assert.deepEqual(await complete([await file("t.dmn", wrong(101))]).then(({ count, complete: all }) => [count, all]), [100, false]);
  const lasting = (count: number) => dmn(decision({}) + Array.from({ length: count }, (_, at) =>
    decision({ id: `l${String(at)}`, attributes: ` camunda:historyTimeToLive="${long("P")}"` })).join(""));
  const times = await complete([await file("t.dmn", lasting(120))]);
  assert.deepEqual([times.count, times.complete], [100, false]);
  assert.ok(times.longest < 500, String(times.longest));
  const twice = Array.from({ length: 101 }, (_, at) => decision({ id: `t${String(at)}` })).join("");
  assert.deepEqual(await complete([await file("a.dmn", dmn(decision({}) + twice, "A")), await file("b.dmn", dmn(twice, "B"))])
    .then(({ count, complete: all }) => [count, all]), [100, false]);
});

test("a refused column, table, decision, file and pair of decisions is named as such", async () => {
  const one = async (decisions: string, id?: string, namespace?: string) => refusals([await file("t.dmn", dmn(decisions, id, namespace))]);
  assert.deepEqual(await one(decision({ type: "money", rules: [["-", ""]] })),
    [`decision.typeRef| t.dmn: decision "d": input 1.`, `decision.blankOutput| t.dmn: decision "d": rule 1 (Rule_d_0), output 1.`]);
  assert.deepEqual(await one(decision({}).replace("FIRST", "PRIORITY")), [`decision.hitPolicy| t.dmn: decision "d".`]);
  const output = `<output id="O_d" name="o" typeRef="integer"/>`;
  assert.deepEqual(await one(decision({}).replace(output, `${output}<output id="O2" name="o" typeRef="integer"/>`)),
    [`decision.outputName| t.dmn: decision "d".`, `decision.schema| t.dmn: decision "d": rule 1 (Rule_d_0), 1 of 2 outputs.`]);
  assert.deepEqual(await one(decision({}).replace(output, `${output}<output id="O2" name="o" typeRef="money"/>`)),
    [`decision.outputName| t.dmn: decision "d".`, `decision.typeRef| t.dmn: decision "d": output 2.`, `decision.schema| t.dmn: decision "d": rule 1 (Rule_d_0), 1 of 2 outputs.`]);
  const unnamed = decision({}).replace(output, `<output id="O_d" name="o" typeRef="money"/><output id="O2" typeRef="integer"/>`);
  assert.deepEqual((await one(unnamed)).slice(0, 2), [`decision.outputName| t.dmn: decision "d": output 2.`, `decision.typeRef| t.dmn: decision "d": output 1.`]);
  assert.deepEqual(await one(decision({}).replace(output, `${output}<output id="O2" name="p" typeRef="integer"/>`)), [`decision.schema| t.dmn: decision "d": rule 1 (Rule_d_0), 1 of 2 outputs.`]);
  assert.deepEqual(await one(decision({}).replace("</rule>", `<outputEntry id="More"><text>1</text></outputEntry></rule>`)), [`decision.schema| t.dmn: decision "d": rule 1 (Rule_d_0), 2 outputs instead of 1.`]);
  assert.deepEqual(await one(decision({}).replace(output, `${output}<output id="O2" name="p" typeRef="integer"/>`).replace(/<inputEntry .*?<\/inputEntry>/u, "")),
    [`decision.schema| t.dmn: decision "d": rule 1 (Rule_d_0), 0 of 1 inputs, 1 of 2 outputs.`]);
  assert.deepEqual(await one(decision({ logic: `<variable id="V" name="v"/><literalExpression id="L"><text>1</text></literalExpression>` })), [`decision.literalExpression| t.dmn: decision "d".`]);
  // The kernel finds no decision in a file it does not read, nor one of two; its refusal of the task follows the cause.
  const missing = "work.rule.decisionMissing|R0 Kernel admission refused the definition: work.rule.decisionMissing.";
  assert.deepEqual(await one(decision({}), "Defs", "http://www.omg.org/spec/DMN/20151101/dmn.xsd"),
    ["decision.namespace| t.dmn: namespace http://www.omg.org/spec/DMN/20151101/dmn.xsd.", missing]);
  assert.deepEqual(await refusals([await file("a.dmn", dmn(decision({}), "A")), await file("b.dmn", dmn(decision({}), "B"))]),
    [`decision.duplicateId| a.dmn: decision "d" is there twice, also in b.dmn.`, missing]);
});

test("a task whose decision no file holds names the decision and what to send", async () => {
  const help = (id: string) => `no DMN file sent with the process holds the decision "${id}"; send the file that holds it together with the BPMN file.`;
  assert.deepEqual(await refusals([], ["d"]), [`work.rule.decisionMissing|R0 ${help("d")}`]);
  assert.deepEqual(await refusals([await file("t.dmn", dmn(decision({})))], ["d", "e"]), [`work.rule.decisionMissing|R1 ${help("e")}`]);
  const long = "x".repeat(2_000);
  assert.ok((await refusals([], [long]))[0]!.length < 500);
});

test("a refused time to live names its file and decision, also where the decision has the id of the process", async () => {
  const lasting = (id: string, days: string) => decision({ id, attributes: ` camunda:historyTimeToLive="${days}"` });
  assert.deepEqual(await refusals([await file("t.dmn", dmn(lasting("Same", "P5d") + lasting("other", "P5D"))), await file("u.dmn", dmn(lasting("x", "-1"), "U"))], ["Same"], "Same"), [
    `deployment.historyTimeToLive| t.dmn: decision "Same": historyTimeToLive "P5d".`,
    `deployment.historyTimeToLive| u.dmn: decision "x": historyTimeToLive "-1".`,
  ]);
});

test("what the reader refuses in a file names the file, and two files are read together", async () => {
  assert.match((await refusals([await file("t.dmn", dmn(decision({ rules: [["-", "1"]] }).replace(`<rule id="Rule_d_0">`, "<rule>")))]))[0]!,
    /^decision\.schema\| t\.dmn: decision "d": rule 1: /u);
  const two = (first: string, second: string) => dmn(decision({ id: first }) + decision({ id: second }), "Same");
  assert.match((await refusals([await file("b.dmn", two("d", "e")), await file("a.dmn", two("f", "g"))]))[0]!, /^source\.duplicateDefinitionsId\| a\.dmn and b\.dmn /u);
});

test("a Message start and a Timer start of a stored version take its tables", async () => {
  const host = testHost();
  const table = await file("t.dmn", dmn(decision({})));
  const message = ruleProcess(["d"], `<messageEventDefinition id="MD" messageRef="M"/>`, `<message id="M" name="order"/>`, "ByMessage");
  const timer = ruleProcess(["d"], `<timerEventDefinition id="TD"><timeDuration>PT1H</timeDuration></timerEventDefinition>`, "", "ByTimer");
  const prepared = async (bytes: Uint8Array, id: string) => {
    const request = await deployed(await stored(host, bytes, id, [table]));
    const compiled = await compileBpmnDefinition(request);
    if (compiled.status !== EngineDefinitionCompilationStatus.Accepted) throw new Error(JSON.stringify(compiled));
    return { ...request, expectedByteLength: bytes.byteLength, expectedStarts: compiled.capabilities.starts };
  };
  const byMessage = await prepared(message, "ByMessage");
  const [offered] = byMessage.expectedStarts;
  if (offered?.trigger.kind !== "message") throw new Error("no Message start");
  const start = await prepareBpmnDefinitionMessageStart({ ...byMessage, messageStart: { startEventId: "S", channel: offered.trigger.channel },
    processInstanceId: "m", commandId: "c", workflowId: engineDefinitionMessageStartWorkflowId(testPopulation, "m") });
  assert.equal(start.status, EngineDefinitionMessageStartStatus.Admitted, JSON.stringify(start));
  const byTimer = await prepared(timer, "ByTimer");
  const [scheduled] = byTimer.expectedStarts;
  if (scheduled?.schedule === null || scheduled === undefined) throw new Error("no Timer start");
  const listed = await listEngineTimerStartOccurrences({ ...byTimer, timerStart: { startEventId: "S", schedule: scheduled.schedule }, fromEpochMs: 0, limit: 1 });
  assert.equal(listed.status, EngineTimerStartOccurrencesStatus.Listed, JSON.stringify(listed));
});

test("a program over the host's bound says how much of it its tables take", async () => {
  const rules = Array.from({ length: 1_500 }, (_, at) => [String(at), String(at)] as const);
  const result = await compileDefinitionForDeployment({ host: testHost(), bytes: ruleProcess(["d"]), sourceId: "s", profile,
    resources: [await file("large.dmn", dmn(decision({ rules })))], limits });
  assert.equal(result.status, EngineDefinitionCompilationStatus.Rejected);
  if (result.status !== EngineDefinitionCompilationStatus.Rejected) return;
  assert.equal(result.diagnostics[0].code, "host.capacity.program");
  assert.match(result.diagnostics[0].evidence, /Its decision tables take \d+ KiB of \d+\.$/u);
});

test("the engine tells of each deployment the version, its overlay and its DMN files, and of one without such a label nothing", async () => {
  const host = testHost();
  const bytes = await scenarioBytes(`${directory}/bonus-later.bpmn`);
  const files = [await scenarioFile("first-table.dmn")];
  const request = await stored(host, bytes, "Process_BonusLater", files, 3);
  await deployed(request);
  const [deploymentId] = await engineDeploymentIds(host, Infinity);
  const { runId, ...version } = (await engineDeployedVersion(host, deploymentId!, Infinity))!;
  assert.equal(typeof runId, "string");
  const definition = { ref: { definitionKey: "Process_BonusLater", version: 3, sha256: request.expectedSha256 }, profile: profile.id, sourceOverlay: null };
  assert.deepEqual(version, { deploymentId, registered: { definition, decisionFiles: files.map((resource) => resource.sha256) } });
  const { program } = (await host.population.registered(deploymentId!))!;
  assert.ok("deploymentId" in await host.population.registerDeployment({ deploymentRequestId: "another client's", label: null, digest: "d", program }));
  assert.deepEqual(await engineDeploymentIds(host, Infinity), [deploymentId, deploymentId! + 1]);
  assert.deepEqual({ ...await engineDeployedVersion(host, deploymentId! + 1, Infinity), runId: "" }, { deploymentId: deploymentId! + 1, runId: "", registered: null });
  assert.equal(await engineDeployedVersion(host, deploymentId! + 2, Infinity), null, "nothing is behind that number");
  // The record of a version needs neither its label nor its Workflow.
  host.population.labelled = async () => null;
  assert.deepEqual(await engineRecordedVersion(host, definition, Infinity), { deploymentId });
  assert.equal(await engineRecordedVersion(host, { ...definition, ref: { ...definition.ref, version: 4 } }, Infinity), null);
});
